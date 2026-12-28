//! BoursoBank securities transaction notices ("avis d'opérés").
//!
//! The documents page lists one notice per order; each notice is a small PDF
//! whose text layer uses one ToUnicode-mapped font. This module extracts that
//! text without a PDF crate and turns each notice into one signed BUY/SELL
//! operation. Any unexpected shape fails closed.

use std::collections::{BTreeMap, HashMap};
use std::io::Read;
use std::sync::LazyLock;

use chrono::{Days, Months, NaiveDate};
use flate2::read::ZlibDecoder;
use regex::Regex;
use regex::bytes::Regex as BytesRegex;
use rust_decimal::Decimal;
use sha2::{Digest, Sha256};

use super::accounts_parser::{FORMAT_CHANGED, INVALID_DATA, parse_amount};
use super::html::{html_unescape, plain_text};

/// Only the last five years of notices are imported.
pub const HISTORY_YEARS: u32 = 5;
/// BoursoBank refuses a document window wider than two years; 700 days keeps a margin.
pub const HISTORY_WINDOW_DAYS: u64 = 700;

static ROW_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"(?is)<tr[^>]*class="table__line[^"]*"[^>]*>(.*?)</tr>"#).unwrap()
});
static ANY_ROW_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"(?i)<tr[^>]*class="table__line"#).unwrap());
static TABLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?i)<table\b[^>]*\bdata-documents-list\b").unwrap());
static DATE_CELL_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"(?is)<td[^>]*class="[^"]*\bdocuments__date\b[^"]*"[^>]*>(.*?)</td>"#).unwrap()
});
static NAME_CELL_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"(?is)<td[^>]*class="[^"]*\bdocuments__name\b[^"]*"[^>]*>(.*?)</td>"#).unwrap()
});
static HREF_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r#"(?is)href="([^"]+)""#).unwrap());
static NEXT_URL_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"(?is)data-documents-next-pagination-url="([^"]+)""#).unwrap());

static PDF_OBJECT_RE: LazyLock<BytesRegex> =
    LazyLock::new(|| BytesRegex::new(r"(\d+)\s+0\s+obj\b").unwrap());
static PDF_PAGE_RE: LazyLock<BytesRegex> =
    LazyLock::new(|| BytesRegex::new(r"/Type\s*/Page\b").unwrap());
static STREAM_LENGTH_RE: LazyLock<BytesRegex> =
    LazyLock::new(|| BytesRegex::new(r"/Length\s+(\d+)").unwrap());
static ISIN_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^[A-Z]{2}[A-Z0-9]{10}$").unwrap());
static EXECUTION_TIME_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^\d{2}:\d{2}:\d{2}$").unwrap());

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NoticeError {
    pub code: &'static str,
    pub message: String,
}

impl NoticeError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for NoticeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NoticeRow {
    pub date: NaiveDate,
    pub title: String,
    pub href: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct NoticeOperation {
    pub external_id: Option<String>,
    pub date: NaiveDate,
    pub description: String,
    pub amount: Decimal,
    pub kind: String,
    pub tx_type: String,
    pub isin: String,
    pub quantity: Decimal,
    pub unit_price: Decimal,
    pub fees: Decimal,
}

fn parse_list_date(raw: &str) -> Result<NaiveDate, NoticeError> {
    let text = plain_text(raw);
    let parts: Vec<&str> = text.split('/').collect();
    if parts.len() != 3
        || parts[0].len() != 2
        || parts[1].len() != 2
        || parts[2].len() != 4
        || parts
            .iter()
            .any(|part| !part.bytes().all(|b| b.is_ascii_digit()))
    {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice row carried an unreadable date",
        ));
    }
    let (Some(day), Some(month), Some(year)) = (
        parts[0].parse::<u32>().ok(),
        parts[1].parse::<u32>().ok(),
        parts[2].parse::<i32>().ok(),
    ) else {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice row carried an unreadable date",
        ));
    };
    NaiveDate::from_ymd_opt(year, month, day)
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice row carried an invalid date"))
}

/// A table-less page is an empty window only if it is the documents search itself; an error or
/// maintenance page must not read as "no document".
fn require_search_form(html: &str, form: &str) -> Result<(), NoticeError> {
    if html.contains(form) {
        Ok(())
    } else {
        Err(NoticeError::new(
            FORMAT_CHANGED,
            "Documents page was not the documents search",
        ))
    }
}

/// Parse one documents page (or a continuation fragment).
pub fn parse_notice_list(html: &str) -> Result<(Vec<NoticeRow>, Option<String>), NoticeError> {
    if !TABLE_RE.is_match(html) {
        // BoursoBank omits the table altogether when a date window holds no
        // document; an explicit range error still fails closed.
        if html.contains("intervalle de recherche est trop") {
            return Err(NoticeError::new(
                FORMAT_CHANGED,
                "Notice list date window was refused",
            ));
        }
        require_search_form(html, "FiltersTradingAccountDocumentsType")?;
        return Ok((Vec::new(), None));
    }
    if ROW_RE.find_iter(html).count() != ANY_ROW_RE.find_iter(html).count() {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice list carried an unreadable document row",
        ));
    }
    let mut rows = Vec::new();
    for row in ROW_RE.captures_iter(html) {
        let block = &row[1];
        let date_cell = DATE_CELL_RE
            .captures(block)
            .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice row omitted its date"))?;
        let name_cell = NAME_CELL_RE
            .captures(block)
            .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice row omitted its name"))?;
        let href = HREF_RE.captures(&name_cell[1]).ok_or_else(|| {
            NoticeError::new(FORMAT_CHANGED, "Notice row omitted its document link")
        })?;
        let date = parse_list_date(&date_cell[1])?;
        let title = plain_text(&name_cell[1]);
        rows.push(NoticeRow {
            date,
            title: title.chars().take(255).collect(),
            href: html_unescape(&href[1]),
        });
    }
    let next_url = NEXT_URL_RE.captures(html).and_then(|cap| {
        let value = html_unescape(&cap[1]).trim().to_owned();
        (!value.is_empty()).then_some(value)
    });
    Ok((rows, next_url))
}

/// The oldest day payments are looked for: a floor chosen by hand, tied to no contract.
pub const LIFE_HISTORY_START: NaiveDate = match NaiveDate::from_ymd_opt(2010, 1, 1) {
    Some(day) => day,
    None => unreachable!(),
};

pub fn history_windows(today: NaiveDate) -> Vec<(NaiveDate, NaiveDate)> {
    history_windows_since(today, None)
}

pub fn history_windows_since(
    today: NaiveDate,
    since: Option<NaiveDate>,
) -> Vec<(NaiveDate, NaiveDate)> {
    let Some(floor) = today.checked_sub_months(Months::new(HISTORY_YEARS * 12)) else {
        return Vec::new();
    };
    history_windows_from(today, since, floor)
}

pub fn life_history_windows_since(
    today: NaiveDate,
    since: Option<NaiveDate>,
) -> Vec<(NaiveDate, NaiveDate)> {
    history_windows_from(today, since, LIFE_HISTORY_START)
}

fn history_windows_from(
    today: NaiveDate,
    since: Option<NaiveDate>,
    floor: NaiveDate,
) -> Vec<(NaiveDate, NaiveDate)> {
    let start = since.map_or(floor, |since| since.max(floor));
    if start > today {
        return Vec::new();
    }
    let mut start = start;
    let mut windows = Vec::new();
    let step = Days::new(HISTORY_WINDOW_DAYS - 1);
    while start <= today {
        let Some(candidate) = start.checked_add_days(step) else {
            windows.push((start, today));
            break;
        };
        let end = candidate.min(today);
        windows.push((start, end));
        let Some(next) = end.succ_opt() else {
            break;
        };
        start = next;
    }
    windows
}

fn is_notice_link_shape(url: &url::Url) -> bool {
    if url.username() != ""
        || url.password().is_some()
        || url.path() != "/services/api/files/transaction-notice-document.phtml"
        || url.fragment().is_some()
    {
        return false;
    }
    let mut has_id = false;
    let mut has_ao = false;
    for (key, value) in url.query_pairs() {
        if key == "id" && !value.is_empty() {
            has_id = true;
        }
        if key == "type" && value == "AO" {
            has_ao = true;
        }
    }
    has_id && has_ao
}

/// Whether `href` is a notice download link on the configured test origin (same as the base URL)
/// or on BoursoBank's own HTTPS hosts.
pub fn is_notice_document_link_on(href: &str, base_url: &str) -> bool {
    let Ok(url) = url::Url::parse(href) else {
        return false;
    };
    let same_origin = url::Url::parse(base_url).ok().is_some_and(|base| {
        url.scheme() == base.scheme()
            && url.host_str() == base.host_str()
            && url.port_or_known_default() == base.port_or_known_default()
    });
    let allowlisted = url.scheme() == "https"
        && url.port().is_none_or(|port| port == 443)
        && matches!(
            url.host_str(),
            Some("clients.boursobank.com" | "api.boursobank.com")
        );
    (same_origin || allowlisted) && is_notice_link_shape(&url)
}

pub fn is_notice_document_link(href: &str) -> bool {
    let Ok(url) = url::Url::parse(href) else {
        return false;
    };
    url.scheme() == "https"
        && url.port().is_none_or(|port| port == 443)
        && matches!(
            url.host_str(),
            Some("clients.boursobank.com" | "api.boursobank.com")
        )
        && is_notice_link_shape(&url)
}

// ─── PDF text extraction ────────────────────────────────────────────────────

type PdfObject = (Vec<u8>, Option<Vec<u8>>);

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

fn pdf_objects(raw: &[u8]) -> BTreeMap<usize, PdfObject> {
    let mut objects = BTreeMap::new();
    let mut cursor = 0usize;
    while let Some(caps) = PDF_OBJECT_RE.captures_at(raw, cursor) {
        let Some(whole) = caps.get(0) else {
            break;
        };
        let Ok(number) = std::str::from_utf8(&caps[1]).unwrap_or("").parse::<usize>() else {
            break;
        };
        let body_start = whole.end();
        let rest = &raw[body_start..];
        let stream_rel = find_subslice(rest, b"stream").filter(|at| {
            rest.get(at + 6)
                .is_some_and(|byte| matches!(*byte, b'\r' | b'\n'))
        });
        let endobj_rel = find_subslice(rest, b"endobj");
        if let Some(stream_at) = stream_rel
            && endobj_rel.is_none_or(|end| stream_at < end)
        {
            let dictionary = rest[..stream_at].to_vec();
            let mut data_start = stream_at + b"stream".len();
            if raw.get(body_start + data_start..body_start + data_start + 2) == Some(b"\r\n") {
                data_start += 2;
            } else if raw
                .get(body_start + data_start)
                .is_some_and(|byte| matches!(*byte, b'\n' | b'\r'))
            {
                data_start += 1;
            }
            let absolute_start = body_start + data_start;
            let declared = STREAM_LENGTH_RE.captures(&dictionary).and_then(|cap| {
                std::str::from_utf8(&cap[1])
                    .ok()
                    .and_then(|value| value.parse::<usize>().ok())
            });
            let (payload, search_from) = match declared {
                Some(length) => {
                    let end = absolute_start
                        .checked_add(length)
                        .filter(|end| *end <= raw.len());
                    let Some(end) = end else {
                        break;
                    };
                    (raw[absolute_start..end].to_vec(), end)
                }
                None => (Vec::new(), absolute_start),
            };
            let Some(endstream_rel) = find_subslice(&raw[search_from..], b"endstream") else {
                break;
            };
            let absolute_end = search_from + endstream_rel;
            let payload = if declared.is_some() {
                payload
            } else {
                trim_trailing_crlf(&raw[absolute_start..absolute_end]).to_vec()
            };
            objects.insert(number, (dictionary, Some(payload)));
            cursor = absolute_end + b"endstream".len();
        } else {
            let absolute_end = endobj_rel.map_or(raw.len(), |at| body_start + at);
            objects.insert(number, (rest[..absolute_end - body_start].to_vec(), None));
            cursor = if endobj_rel.is_some() {
                absolute_end + b"endobj".len()
            } else {
                raw.len()
            };
        }
    }
    objects
}

fn trim_trailing_crlf(mut bytes: &[u8]) -> &[u8] {
    while bytes
        .last()
        .is_some_and(|byte| matches!(*byte, b'\r' | b'\n'))
    {
        bytes = &bytes[..bytes.len() - 1];
    }
    bytes
}

fn decode_stream(dictionary: &[u8], payload: Option<&[u8]>) -> Result<Vec<u8>, NoticeError> {
    let Some(payload) = payload else {
        return Ok(Vec::new());
    };
    if find_subslice(dictionary, b"/FlateDecode").is_none() {
        return Ok(payload.to_vec());
    }
    let mut decoder = ZlibDecoder::new(payload);
    let mut output = Vec::new();
    decoder
        .read_to_end(&mut output)
        .map_err(|_| NoticeError::new(FORMAT_CHANGED, "Notice PDF stream could not be decoded"))?;
    Ok(output)
}

fn utf16_value(hex_value: &str) -> String {
    let padded = if hex_value.len().is_multiple_of(2) {
        hex_value.to_owned()
    } else {
        format!("0{hex_value}")
    };
    let mut bytes = Vec::new();
    for pair in padded.as_bytes().chunks(2) {
        let Ok(text) = std::str::from_utf8(pair) else {
            continue;
        };
        if let Ok(byte) = u8::from_str_radix(text, 16) {
            bytes.push(byte);
        }
    }
    let units: Vec<u16> = bytes
        .chunks(2)
        .map(|chunk| {
            if chunk.len() == 2 {
                u16::from_be_bytes([chunk[0], chunk[1]])
            } else {
                u16::from(chunk[0])
            }
        })
        .collect();
    String::from_utf16_lossy(&units)
}

#[derive(Debug, Clone)]
struct Cmap {
    code_bytes: usize,
    map: HashMap<u32, String>,
}

fn parse_cmap(data: &[u8]) -> Cmap {
    let text = String::from_utf8_lossy(data);
    let mut map = HashMap::new();
    let mut code_digits = 0usize;
    static BFCHAR_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?s)beginbfchar(.*?)endbfchar").unwrap());
    static PAIR_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>").unwrap());
    for block in BFCHAR_RE.captures_iter(&text) {
        for pair in PAIR_RE.captures_iter(&block[1]) {
            code_digits = code_digits.max(pair[1].len());
            if let Ok(source) = u32::from_str_radix(&pair[1], 16) {
                map.insert(source, utf16_value(&pair[2]));
            }
        }
    }
    static BFRANGE_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?s)beginbfrange(.*?)endbfrange").unwrap());
    static RANGE_RE: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?s)<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(?:\[(.*?)\]|<([0-9A-Fa-f]+)>)")
            .unwrap()
    });
    static ARRAY_VALUE_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"<([0-9A-Fa-f]+)>").unwrap());
    for block in BFRANGE_RE.captures_iter(&text) {
        for range in RANGE_RE.captures_iter(&block[1]) {
            code_digits = code_digits.max(range[1].len());
            let (Ok(start), Ok(end)) = (
                u32::from_str_radix(&range[1], 16),
                u32::from_str_radix(&range[2], 16),
            ) else {
                continue;
            };
            if let Some(values) = range.get(3) {
                for (index, value) in ARRAY_VALUE_RE.captures_iter(values.as_str()).enumerate() {
                    let code = start.saturating_add(index as u32);
                    if code <= end {
                        map.insert(code, utf16_value(&value[1]));
                    }
                }
            } else if let Some(base) = range.get(4)
                && let Ok(base) = u32::from_str_radix(base.as_str(), 16)
            {
                for offset in 0..=end.saturating_sub(start) {
                    map.insert(
                        start + offset,
                        char::from_u32(base + offset)
                            .unwrap_or('\u{FFFD}')
                            .to_string(),
                    );
                }
            }
        }
    }
    let code_bytes = code_digits.max(1).div_ceil(2).clamp(1, 4);
    Cmap { code_bytes, map }
}

fn balanced_dict_at(text: &str, start: usize) -> Option<&str> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut index = start;
    while index + 1 < bytes.len() {
        if bytes[index] == b'<' && bytes[index + 1] == b'<' {
            depth += 1;
            index += 2;
        } else if bytes[index] == b'>' && bytes[index + 1] == b'>' {
            depth = depth.saturating_sub(1);
            index += 2;
            if depth == 0 {
                return Some(&text[start..index]);
            }
        } else {
            index += 1;
        }
    }
    None
}

fn font_cmaps(page_text: &str, objects: &BTreeMap<usize, PdfObject>) -> HashMap<String, Cmap> {
    static FONT_START_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"/Font\s*<<").unwrap());
    static RESOURCES_REF_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"/Resources\s+(\d+)\s+0\s+R").unwrap());
    static FONT_PAIR_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"/([A-Za-z0-9]+)\s+(\d+)\s+0\s+R").unwrap());
    static TO_UNICODE_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"/ToUnicode\s+(\d+)\s+0\s+R").unwrap());

    let mut font_dict_text: Option<String> = None;
    if let Some(marker) = FONT_START_RE.find(page_text) {
        font_dict_text = balanced_dict_at(page_text, marker.end() - 2).map(str::to_owned);
    } else if let Some(resources) = RESOURCES_REF_RE.captures(page_text)
        && let Ok(id) = resources[1].parse::<usize>()
        && let Some((body, _)) = objects.get(&id)
    {
        let resources_text = String::from_utf8_lossy(body);
        if let Some(marker) = FONT_START_RE.find(&resources_text) {
            font_dict_text = balanced_dict_at(&resources_text, marker.end() - 2).map(str::to_owned);
        }
    }
    let Some(font_dict_text) = font_dict_text else {
        return HashMap::new();
    };
    let mut cmaps = HashMap::new();
    for pair in FONT_PAIR_RE.captures_iter(&font_dict_text) {
        let name = pair[1].to_owned();
        let Ok(font_id) = pair[2].parse::<usize>() else {
            continue;
        };
        let Some((font_body, _)) = objects.get(&font_id) else {
            continue;
        };
        let font_text = String::from_utf8_lossy(font_body);
        let Some(to_unicode) = TO_UNICODE_RE.captures(&font_text) else {
            continue;
        };
        let Ok(cmap_id) = to_unicode[1].parse::<usize>() else {
            continue;
        };
        let Some((cmap_dict, cmap_stream)) = objects.get(&cmap_id) else {
            continue;
        };
        if let Ok(decoded) = decode_stream(cmap_dict, cmap_stream.as_deref()) {
            cmaps.insert(name, parse_cmap(&decoded));
        }
    }
    cmaps
}

fn is_pdf_number(raw: &str) -> bool {
    !raw.is_empty()
        && raw.bytes().enumerate().all(|(i, byte)| {
            byte.is_ascii_digit() || byte == b'.' || (i == 0 && matches!(byte, b'+' | b'-'))
        })
}

fn read_literal_string(data: &[u8], start: usize) -> (Vec<u8>, usize) {
    let mut index = start + 1;
    let mut depth = 1usize;
    let mut output = Vec::new();
    while index < data.len() && depth > 0 {
        let byte = data[index];
        if byte == b'\\' {
            index += 1;
            if index >= data.len() {
                break;
            }
            let escaped = data[index];
            match escaped {
                b'n' => {
                    output.push(10);
                    index += 1;
                }
                b'r' => {
                    output.push(13);
                    index += 1;
                }
                b't' => {
                    output.push(9);
                    index += 1;
                }
                b'b' => {
                    output.push(8);
                    index += 1;
                }
                b'f' => {
                    output.push(12);
                    index += 1;
                }
                b'(' => {
                    output.push(b'(');
                    index += 1;
                }
                b')' => {
                    output.push(b')');
                    index += 1;
                }
                b'\\' => {
                    output.push(b'\\');
                    index += 1;
                }
                b'0'..=b'7' => {
                    let mut value = 0u32;
                    for _ in 0..3 {
                        let Some(&next) = data.get(index) else {
                            break;
                        };
                        if !(b'0'..=b'7').contains(&next) {
                            break;
                        }
                        value = value * 8 + u32::from(next - b'0');
                        index += 1;
                    }
                    output.push((value & 0xFF) as u8);
                }
                b'\n' | b'\r' => {
                    if escaped == b'\r' && data.get(index + 1) == Some(&b'\n') {
                        index += 1;
                    }
                    index += 1;
                }
                other => {
                    output.push(other);
                    index += 1;
                }
            }
        } else if byte == b'(' {
            depth += 1;
            output.push(byte);
            index += 1;
        } else if byte == b')' {
            depth -= 1;
            index += 1;
            if depth > 0 {
                output.push(byte);
            }
        } else {
            output.push(byte);
            index += 1;
        }
    }
    (output, index)
}

enum PdfToken {
    Str(Vec<u8>),
    Name(String),
    Other(String),
}

#[derive(Clone)]
enum StackItem {
    Str(Vec<u8>),
    Name(String),
    Other,
}

fn decode_cid(cmap: &Cmap, raw: &[u8]) -> String {
    let mut text = String::new();
    for chunk in raw.chunks(cmap.code_bytes.max(1)) {
        if chunk.len() < cmap.code_bytes {
            break;
        }
        let mut code = 0u32;
        for byte in chunk {
            code = (code << 8) | u32::from(*byte);
        }
        text.push_str(
            cmap.map
                .get(&code)
                .map(String::as_str)
                .unwrap_or("\u{FFFD}"),
        );
    }
    text
}

fn content_lines(content: &[u8], cmaps: &HashMap<String, Cmap>) -> Vec<String> {
    let mut tokens: Vec<PdfToken> = Vec::new();
    let mut index = 0usize;
    while index < content.len() {
        let byte = content[index];
        if byte.is_ascii_whitespace() {
            index += 1;
            continue;
        }
        if byte == b'%' {
            while index < content.len() && !matches!(content[index], b'\n' | b'\r') {
                index += 1;
            }
            continue;
        }
        if byte == b'(' {
            let (value, next) = read_literal_string(content, index);
            tokens.push(PdfToken::Str(value));
            index = next;
            continue;
        }
        if byte == b'/' {
            let mut end = index + 1;
            while end < content.len()
                && !content[end].is_ascii_whitespace()
                && !b"()<>[]{}/%".contains(&content[end])
            {
                end += 1;
            }
            tokens.push(PdfToken::Name(
                String::from_utf8_lossy(&content[index + 1..end]).into_owned(),
            ));
            index = end;
            continue;
        }
        if byte == b'<' {
            if content.get(index + 1) == Some(&b'<') {
                index += 2;
                continue;
            }
            let Some(end_rel) = find_subslice(&content[index + 1..], b">") else {
                break;
            };
            let end = index + 1 + end_rel;
            let hex: String = String::from_utf8_lossy(&content[index + 1..end])
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect();
            let mut hex = hex;
            if hex.len() % 2 == 1 {
                hex.push('0');
            }
            let mut decoded = Vec::new();
            let bytes = hex.as_bytes();
            for pair in bytes.chunks(2) {
                if let Ok(value) = u8::from_str_radix(std::str::from_utf8(pair).unwrap_or(""), 16) {
                    decoded.push(value);
                }
            }
            tokens.push(PdfToken::Str(decoded));
            index = end + 1;
            continue;
        }
        if byte == b'>' && content.get(index + 1) == Some(&b'>') {
            index += 2;
            continue;
        }
        if byte == b'[' || byte == b']' {
            index += 1;
            continue;
        }
        let mut end = index;
        while end < content.len()
            && !content[end].is_ascii_whitespace()
            && !b"()<>[]{}/%".contains(&content[end])
        {
            end += 1;
        }
        let token = String::from_utf8_lossy(&content[index..end]).into_owned();
        tokens.push(PdfToken::Other(token));
        index = end;
    }

    let mut lines: Vec<String> = Vec::new();
    let mut current: Vec<String> = Vec::new();
    let mut stack: Vec<StackItem> = Vec::new();
    let mut font: Option<String> = None;

    let flush = |lines: &mut Vec<String>, current: &mut Vec<String>| {
        lines.push(current.join(""));
        current.clear();
    };

    for token in tokens {
        match token {
            PdfToken::Str(value) => stack.push(StackItem::Str(value)),
            PdfToken::Name(value) => stack.push(StackItem::Name(value)),
            PdfToken::Other(word) => {
                if is_pdf_number(&word) {
                    stack.push(StackItem::Other);
                    continue;
                }
                match word.as_str() {
                    "Tf" => {
                        if stack.len() >= 2
                            && let StackItem::Name(name) = &stack[stack.len() - 2]
                        {
                            font = Some(name.clone());
                        }
                        stack.clear();
                    }
                    "Td" | "TD" | "Tm" | "T*" => {
                        flush(&mut lines, &mut current);
                        stack.clear();
                    }
                    "Tj" => {
                        if let Some(StackItem::Str(raw)) = stack.last()
                            && let Some(cmap) = font.as_deref().and_then(|name| cmaps.get(name))
                        {
                            current.push(decode_cid(cmap, raw));
                        }
                        stack.clear();
                    }
                    "TJ" => {
                        for item in &stack {
                            if let StackItem::Str(raw) = item
                                && let Some(cmap) = font.as_deref().and_then(|name| cmaps.get(name))
                            {
                                current.push(decode_cid(cmap, raw));
                            }
                        }
                        stack.clear();
                    }
                    "ET" => {
                        flush(&mut lines, &mut current);
                        stack.clear();
                    }
                    _ => stack.clear(),
                }
            }
        }
    }
    if !current.is_empty() {
        flush(&mut lines, &mut current);
    }
    lines
}

pub fn extract_pdf_lines(raw: &[u8]) -> Result<Vec<String>, NoticeError> {
    if !raw.starts_with(b"%PDF-") {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice document was not a PDF",
        ));
    }
    let objects = pdf_objects(raw);
    if objects.is_empty() {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice PDF carried no objects",
        ));
    }
    static CONTENTS_SINGLE_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"/Contents\s+(\d+)\s+0\s+R").unwrap());
    static CONTENTS_ARRAY_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"(?s)/Contents\s*\[(.*?)\]").unwrap());
    static REF_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"(\d+)\s+0\s+R").unwrap());

    let mut lines = Vec::new();
    let pages: Vec<&[u8]> = objects
        .values()
        .filter_map(|(body, _)| PDF_PAGE_RE.is_match(body).then_some(body.as_slice()))
        .collect();
    if pages.is_empty() {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice PDF carried no page",
        ));
    }
    for page_body in pages {
        let page_text = String::from_utf8_lossy(page_body);
        let cmaps = font_cmaps(&page_text, &objects);
        let mut content_ids: Vec<usize> = Vec::new();
        if let Some(single) = CONTENTS_SINGLE_RE.captures(&page_text)
            && let Ok(id) = single[1].parse::<usize>()
        {
            content_ids.push(id);
        } else if let Some(array) = CONTENTS_ARRAY_RE.captures(&page_text) {
            content_ids.extend(
                REF_RE
                    .captures_iter(&array[1])
                    .filter_map(|cap| cap[1].parse::<usize>().ok()),
            );
        }
        if content_ids.is_empty() {
            return Err(NoticeError::new(
                FORMAT_CHANGED,
                "Notice PDF page carried no content",
            ));
        }
        let mut content = Vec::new();
        for id in content_ids {
            if let Some((dictionary, payload)) = objects.get(&id) {
                if !content.is_empty() {
                    content.push(b'\n');
                }
                content.extend(decode_stream(dictionary, payload.as_deref())?);
            }
        }
        lines.extend(content_lines(&content, &cmaps));
    }
    Ok(lines)
}

// ─── One notice ─────────────────────────────────────────────────────────────

fn token_text(line: &str) -> String {
    line.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn line_after_value(lines: &[String], index: usize) -> String {
    if let Some((_, after)) = lines[index].split_once(':') {
        let remainder = after.trim();
        if !remainder.is_empty() {
            return remainder.to_owned();
        }
    }
    lines
        .iter()
        .skip(index + 1)
        .map(|line| token_text(line))
        .find(|line| !line.is_empty())
        .unwrap_or_default()
}

fn label_money(lines: &[String], prefixes: &[&str]) -> Option<Decimal> {
    for (index, line) in lines.iter().enumerate() {
        for prefix in prefixes {
            if !line.starts_with(prefix) {
                continue;
            }
            let remainder = line[prefix.len()..].trim_matches([' ', ':']);
            if !remainder.is_empty()
                && remainder.to_uppercase().contains("EUR")
                && let Ok(value) = parse_money(remainder, false)
            {
                return Some(value);
            }
            for candidate in lines.iter().skip(index + 1).take(4) {
                if candidate.is_empty() {
                    continue;
                }
                if candidate.to_uppercase().contains("EUR")
                    && let Ok(value) = parse_money(candidate, false)
                {
                    return Some(value);
                }
            }
            return None;
        }
    }
    None
}

fn parse_money(raw: &str, allow_blank: bool) -> Result<Decimal, NoticeError> {
    let cleaned = token_text(raw).to_uppercase();
    let cleaned = cleaned.trim();
    let cleaned = cleaned.strip_prefix("EUR").unwrap_or(cleaned);
    let cleaned = cleaned.strip_suffix("EUR").unwrap_or(cleaned).trim();
    if cleaned.is_empty() {
        if allow_blank {
            return Ok(Decimal::ZERO);
        }
        return Err(NoticeError::new(INVALID_DATA, "Notice carried no amount"));
    }
    parse_amount(cleaned)
        .ok_or_else(|| NoticeError::new(INVALID_DATA, "Notice carried an unreadable amount"))
}

fn parse_notice_date(raw: &str) -> Result<NaiveDate, NoticeError> {
    let text = token_text(raw);
    let parts: Vec<&str> = text.split('/').collect();
    if parts.len() != 3
        || parts[0].len() != 2
        || parts[1].len() != 2
        || parts[2].len() != 4
        || parts
            .iter()
            .any(|part| !part.bytes().all(|b| b.is_ascii_digit()))
    {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice carried no execution date",
        ));
    }
    let (Some(day), Some(month), Some(year)) = (
        parts[0].parse::<u32>().ok(),
        parts[1].parse::<u32>().ok(),
        parts[2].parse::<i32>().ok(),
    ) else {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice carried an invalid execution date",
        ));
    };
    NaiveDate::from_ymd_opt(year, month, day)
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice carried an invalid execution date"))
}

pub fn parse_notice_lines(raw_lines: &[String]) -> Result<NoticeOperation, NoticeError> {
    let lines: Vec<String> = raw_lines.iter().map(|line| token_text(line)).collect();
    fn compant_action(line: &str) -> Option<&'static str> {
        for (prefix, action) in [("ACHAT ", "BUY"), ("VENTE ", "SELL")] {
            if let Some(rest) = line.strip_prefix(prefix) {
                let rest = rest.trim();
                if rest == "COMPTANT" || rest == "COMPTANT ETR" || rest == "COMPTANT ETRANGER" {
                    return Some(action);
                }
            }
        }
        None
    }
    let nature_index = lines
        .iter()
        .position(|line| compant_action(line).is_some())
        .ok_or_else(|| {
            NoticeError::new(FORMAT_CHANGED, "Notice carried an unsupported operation")
        })?;
    let nature = lines[nature_index].clone();
    let tx_type = compant_action(&nature).expect("the nature line was selected by compant_action");

    let header_index = lines
        .iter()
        .position(|line| line.starts_with("Date et heure"))
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice omitted its execution table"))?;
    let date_index = (header_index + 1..lines.len())
        .find(|&index| {
            let text = &lines[index];
            let parts: Vec<&str> = text.split('/').collect();
            parts.len() == 3
                && parts[0].len() == 2
                && parts[1].len() == 2
                && parts[2].len() == 4
                && parts
                    .iter()
                    .all(|part| part.bytes().all(|b| b.is_ascii_digit()))
        })
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice omitted its execution date"))?;
    let trade_date = parse_notice_date(&lines[date_index])?;
    let time_index = (date_index + 1..(date_index + 3).min(lines.len()))
        .find(|&index| EXECUTION_TIME_RE.is_match(&lines[index]))
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice omitted its execution time"))?;
    let values: Vec<(usize, &String)> = lines
        .iter()
        .enumerate()
        .filter(|(index, line)| !line.is_empty() && *index > time_index)
        .collect();
    let Some((_quantity_index, quantity_raw)) = values.first() else {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice omitted its quantity",
        ));
    };
    let quantity = parse_amount(&quantity_raw.replace(' ', ""))
        .ok_or_else(|| NoticeError::new(INVALID_DATA, "Notice carried an invalid quantity"))?;
    if quantity <= Decimal::ZERO {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice carried an invalid quantity",
        ));
    }
    let Some((_, label)) = values.get(1) else {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Notice omitted its instrument label",
        ));
    };
    let description: String = label.chars().take(255).collect();

    let isin_index = lines
        .iter()
        .position(|line| line.starts_with("Code ISIN"))
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice omitted its ISIN"))?;
    let isin = line_after_value(&lines, isin_index).trim().to_uppercase();
    if !ISIN_RE.is_match(&isin) {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice carried an invalid ISIN",
        ));
    }

    let price_index = lines
        .iter()
        .position(|line| line.starts_with("Cours exécuté"))
        .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice omitted its executed price"))?;
    let price_raw = line_after_value(&lines, price_index);
    if !price_raw.to_uppercase().contains("EUR") {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice executed price was not in EUR",
        ));
    }
    let unit_price = parse_money(&price_raw, false)?;
    if unit_price <= Decimal::ZERO {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice carried a non-positive executed price",
        ));
    }

    let footer_index = lines
        .iter()
        .position(|line| line.starts_with("Montant brut"));
    let mut parsed_amounts: Option<(Decimal, Decimal, Decimal)> = None;
    if let Some(footer_index) = footer_index
        && footer_index + 7 < lines.len()
    {
        let headers = &lines[footer_index..footer_index + 4];
        if headers[0].starts_with("Montant brut")
            && headers[1].starts_with("Commission")
            && headers[2].starts_with("Frais")
            && headers[3].starts_with("Montant net")
        {
            let value_lines = &lines[footer_index + 4..footer_index + 8];
            if value_lines
                .iter()
                .all(|value| value.is_empty() || value.to_uppercase().contains("EUR"))
            {
                let gross = parse_money(&value_lines[0], false)?;
                let commission = parse_money(&value_lines[1], true)?;
                let frais = parse_money(&value_lines[2], true)?;
                let net = parse_money(&value_lines[3], false)?;
                parsed_amounts = Some((gross, commission + frais, net));
            }
        }
    }
    let (gross, fees, net) = match parsed_amounts {
        Some(values) => values,
        None => {
            // Foreign orders ("ACHAT COMPTANT ETR") carry no gross column, only
            // a fee total and the net amount; gross is quantity x executed price.
            let gross = quantity * unit_price;
            let fees = label_money(
                &lines,
                &["Montant total des frais", "Total des frais", "Frais divers"],
            )
            .ok_or_else(|| NoticeError::new(FORMAT_CHANGED, "Notice omitted its amount table"))?;
            let net = label_money(&lines, &["Montant net"]).ok_or_else(|| {
                NoticeError::new(FORMAT_CHANGED, "Notice omitted its amount table")
            })?;
            (gross, fees, net)
        }
    };
    if gross <= Decimal::ZERO || net <= Decimal::ZERO || fees < Decimal::ZERO {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice carried invalid amounts",
        ));
    }
    let tolerance = (quantity * Decimal::new(5, 4) + Decimal::new(1, 2)).max(Decimal::new(5, 2));
    if (quantity * unit_price - gross).abs() > tolerance {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice gross amount did not match quantity and price",
        ));
    }
    let expected_net = if tx_type == "BUY" {
        gross + fees
    } else {
        gross - fees
    };
    if (expected_net - net).abs() > Decimal::new(5, 2) {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Notice net amount did not match its fees",
        ));
    }
    let amount = if tx_type == "BUY" { -net } else { net };
    Ok(NoticeOperation {
        external_id: None,
        date: trade_date,
        description,
        amount,
        kind: nature,
        tx_type: tx_type.to_owned(),
        isin,
        quantity,
        unit_price,
        fees,
    })
}

pub fn parse_transaction_notice(raw: &[u8]) -> Result<NoticeOperation, NoticeError> {
    parse_notice_lines(&extract_pdf_lines(raw)?)
}

// ─── Stable identifiers ─────────────────────────────────────────────────────

fn material(notice: &NoticeOperation) -> String {
    [
        notice.date.to_string(),
        notice.tx_type.clone(),
        notice.isin.clone(),
        notice.quantity.to_string(),
        notice.unit_price.to_string(),
        notice.fees.to_string(),
        notice.amount.to_string(),
        notice.kind.clone(),
        notice.description.clone(),
    ]
    .join("|")
}

pub fn fingerprint_notices(mut notices: Vec<NoticeOperation>) -> Vec<NoticeOperation> {
    notices.sort_by_key(|notice| (material(notice), notice.date));
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for notice in &mut notices {
        let key = material(notice);
        let occurrence = seen.entry(key.clone()).or_insert(0);
        let mut hasher = Sha256::new();
        hasher.update(format!("{key}|{occurrence}").as_bytes());
        let digest = hasher.finalize();
        notice.external_id = Some(format!("nb_{}", hex::encode(&digest[..16])));
        *occurrence += 1;
    }
    notices
}

// ─── Life-insurance amendment documents ─────────────────────────────────────

pub const LIFE_DOCUMENTS_PATH: &str = "/documents/assurance-vie/";
pub const LIFE_DOCUMENT_TYPES: [&str; 2] = ["amendments_life_insurance", "payments_life_insurance"];
const LIFE_LINK_PATH: &str = "/services/api/files/lifeinsurance-document-amendment.phtml";

#[derive(Debug, Clone, PartialEq)]
pub struct LifeOperation {
    pub external_id: Option<String>,
    pub date: NaiveDate,
    pub description: String,
    pub amount: Decimal,
    pub kind: String,
}

fn is_life_link_shape(url: &url::Url) -> bool {
    if url.username() != ""
        || url.password().is_some()
        || url.path() != LIFE_LINK_PATH
        || url.fragment().is_some()
    {
        return false;
    }
    url.query_pairs()
        .any(|(key, value)| key == "operationId" && !value.is_empty())
}

fn is_bourso_file_url(url: &url::Url, base_url: &str) -> bool {
    let same_origin = url::Url::parse(base_url).ok().is_some_and(|base| {
        url.scheme() == base.scheme()
            && url.host_str() == base.host_str()
            && url.port_or_known_default() == base.port_or_known_default()
    });
    let allowlisted = url.scheme() == "https"
        && url.port().is_none_or(|port| port == 443)
        && matches!(
            url.host_str(),
            Some("clients.boursobank.com" | "api.boursobank.com")
        );
    same_origin || allowlisted
}

pub fn is_life_amendment_link_on(href: &str, base_url: &str) -> bool {
    url::Url::parse(href)
        .is_ok_and(|url| is_bourso_file_url(&url, base_url) && is_life_link_shape(&url))
}

pub fn parse_life_document_list(
    html: &str,
) -> Result<(Vec<NoticeRow>, Option<String>), NoticeError> {
    static LIFE_LINK_RE: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
            r#"(?is)href="([^"]*lifeinsurance-document(?:-amendment\.phtml|\.phtml\?docType=status_life_insurance)[^"]*)""#,
        )
        .unwrap()
    });
    static TITLE_ATTR_RE: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r#"(?is)<a[^>]*title="([^"]+)""#).unwrap());
    if !TABLE_RE.is_match(html) {
        if html.contains("intervalle de recherche est trop") {
            return Err(NoticeError::new(
                FORMAT_CHANGED,
                "Life-insurance date window was refused",
            ));
        }
        require_search_form(html, "FiltersLifeInsuranceType")?;
        return Ok((Vec::new(), None));
    }
    if ROW_RE.find_iter(html).count() != ANY_ROW_RE.find_iter(html).count() {
        return Err(NoticeError::new(
            FORMAT_CHANGED,
            "Life-insurance list carried an unreadable row",
        ));
    }
    let mut rows = Vec::new();
    for row in ROW_RE.captures_iter(html) {
        let block = &row[1];
        let Some(link) = LIFE_LINK_RE.captures(block) else {
            continue;
        };
        let date_cell = DATE_CELL_RE.captures(block).ok_or_else(|| {
            NoticeError::new(FORMAT_CHANGED, "Life-insurance row omitted its date")
        })?;
        let mut title = TITLE_ATTR_RE
            .captures(block)
            .map(|cap| plain_text(&cap[1]))
            .unwrap_or_default();
        if title.ends_with("(nouvelle fenêtre)") {
            title.truncate(title.len() - "(nouvelle fenêtre)".len());
            title = title.trim().to_owned();
        }
        rows.push(NoticeRow {
            date: parse_list_date(&date_cell[1])?,
            title: title.chars().take(255).collect(),
            href: html_unescape(&link[1]),
        });
    }
    let next_url = NEXT_URL_RE.captures(html).and_then(|cap| {
        let value = html_unescape(&cap[1]).trim().to_owned();
        (!value.is_empty()).then_some(value)
    });
    Ok((rows, next_url))
}

pub(super) fn life_french_month(raw: &str) -> Option<u32> {
    Some(match raw.to_lowercase().as_str() {
        "janvier" => 1,
        "février" | "fevrier" => 2,
        "mars" => 3,
        "avril" => 4,
        "mai" => 5,
        "juin" => 6,
        "juillet" => 7,
        "août" | "aout" => 8,
        "septembre" => 9,
        "octobre" => 10,
        "novembre" => 11,
        "décembre" | "decembre" => 12,
        _ => return None,
    })
}

fn parse_life_date(text: &str) -> Result<NaiveDate, NoticeError> {
    for prefix in ["Date d'effet", "en date du", r"\ble"] {
        let escaped = regex::escape(prefix);
        let word = Regex::new(&format!(
            r"(?i){escaped}\s*:?\s*(\d{{1,2}})\s+([A-Za-zéû]+)\s+(\d{{4}})"
        ))
        .expect("life date regex");
        if let Some(cap) = word.captures(text)
            && let (Ok(day), Some(month), Ok(year)) = (
                cap[1].parse::<u32>(),
                life_french_month(&cap[2]),
                cap[3].parse::<i32>(),
            )
            && let Some(date) = NaiveDate::from_ymd_opt(year, month, day)
        {
            return Ok(date);
        }
        let numeric = Regex::new(&format!(
            r"(?i){escaped}\s*:?\s*(\d{{2}})/(\d{{2}})/(\d{{4}})"
        ))
        .expect("life numeric date regex");
        if let Some(cap) = numeric.captures(text)
            && let (Ok(day), Ok(month), Ok(year)) = (
                cap[1].parse::<u32>(),
                cap[2].parse::<u32>(),
                cap[3].parse::<i32>(),
            )
            && let Some(date) = NaiveDate::from_ymd_opt(year, month, day)
        {
            return Ok(date);
        }
    }
    Err(NoticeError::new(
        FORMAT_CHANGED,
        "Life-insurance document carried no operation date",
    ))
}

pub fn parse_life_document_lines(
    raw_lines: &[String],
) -> Result<Option<LifeOperation>, NoticeError> {
    let raw: String = raw_lines.concat();
    let text = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let upper = text.to_uppercase();
    if !upper.contains("VERSEMENT") {
        // Arbitrages, dividend distributions and other non-payment amendments
        // do not move external money; they are not part of the ledger import.
        return Ok(None);
    }
    let date = parse_life_date(&text)?;
    // The net invested amount wins over the gross one, as in the Python sidecar.
    static AMOUNT_RES: LazyLock<[Regex; 2]> = LazyLock::new(|| {
        ["net investi", "brut versé"].map(|label| {
            Regex::new(&format!(
                r"(?i)Montant {label}\s*:\s*([\d\s\u{{00a0}}\u{{202f}}.,]+)\s*Euros"
            ))
            .expect("life amount regex")
        })
    });
    let Some(amount_match) = AMOUNT_RES.iter().find_map(|re| re.captures(&text)) else {
        // Profile reallocations and other non-payment amendments can mention
        // "versement" in their generic text without carrying a paid amount.
        return Ok(None);
    };
    let amount = parse_amount(&amount_match[1]).ok_or_else(|| {
        NoticeError::new(
            INVALID_DATA,
            "Life-insurance document carried an invalid amount",
        )
    })?;
    if amount <= Decimal::ZERO {
        return Err(NoticeError::new(
            INVALID_DATA,
            "Life-insurance document carried an invalid amount",
        ));
    }
    Ok(Some(LifeOperation {
        external_id: None,
        date,
        description: "Versement assurance vie".to_owned(),
        amount,
        kind: "VERSEMENT".to_owned(),
    }))
}

pub fn parse_life_document(raw: &[u8]) -> Result<Option<LifeOperation>, NoticeError> {
    parse_life_document_lines(&extract_pdf_lines(raw)?)
}

pub fn fingerprint_life_operations(mut operations: Vec<LifeOperation>) -> Vec<LifeOperation> {
    let material = |operation: &LifeOperation| {
        [
            operation.date.to_string(),
            operation.amount.to_string(),
            operation.kind.clone(),
            operation.description.clone(),
        ]
        .join("|")
    };
    operations.sort_by_key(|operation| (material(operation), operation.date));
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for operation in &mut operations {
        let key = material(operation);
        let occurrence = seen.entry(key.clone()).or_insert(0);
        let mut hasher = Sha256::new();
        hasher.update(format!("{key}|{occurrence}").as_bytes());
        let digest = hasher.finalize();
        operation.external_id = Some(format!("av_{}", hex::encode(&digest[..16])));
        *occurrence += 1;
    }
    operations
}

#[cfg(test)]
mod tests {

    use super::*;

    #[test]
    fn cmap_reads_bfrange_arrays_codespaces_and_bfchar_entries() {
        let cmap = parse_cmap(
            b"1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n\
              1 beginbfchar\n<0003> <0052>\nendbfchar\n\
              2 beginbfrange\n<0001> <0002> [<0041> <00E9>]\n<0010> <0011> <0061>\nendbfrange\n",
        );
        assert_eq!(cmap.code_bytes, 2);
        assert_eq!(cmap.map.get(&1).map(String::as_str), Some("A"));
        assert_eq!(cmap.map.get(&2).map(String::as_str), Some("é"));
        assert_eq!(cmap.map.get(&3).map(String::as_str), Some("R"));
        assert_eq!(cmap.map.get(&0x10).map(String::as_str), Some("a"));
        assert_eq!(cmap.map.get(&0x11).map(String::as_str), Some("b"));
    }

    #[test]
    fn history_windows_cover_the_last_five_years_and_stay_under_two_years() {
        let today = NaiveDate::from_ymd_opt(2026, 12, 27).unwrap();
        let windows = history_windows(today);
        assert_eq!(
            windows.first().unwrap().0,
            NaiveDate::from_ymd_opt(2021, 12, 27).unwrap()
        );
        assert_eq!(windows.last().unwrap().1, today);
        for (start, end) in &windows {
            assert!(end.signed_duration_since(*start).num_days() < 700);
        }
        for pair in windows.windows(2) {
            assert_eq!(pair[1].0.signed_duration_since(pair[0].1).num_days(), 1);
        }
    }
}
