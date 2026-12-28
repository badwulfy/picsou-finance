//! Annual assurance-vie situation statements.
//!
//! Their PDFs are laid out unlike the notices and amendments: ASCII85 over Flate streams,
//! simple WinAnsi fonts with no ToUnicode map, and every text fragment placed absolutely.
//! Rows are rebuilt from those positions.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Read;
use std::sync::LazyLock;

use chrono::{Datelike, NaiveDate};
use flate2::read::ZlibDecoder;
use regex::Regex;
use regex::bytes::Regex as BytesRegex;
use rust_decimal::Decimal;

use super::accounts_parser::{FORMAT_CHANGED, parse_amount};
use super::html::html_unescape;
use super::transaction_notices::{NoticeError, life_french_month, life_history_windows_since};

pub const LIFE_STATEMENT_TYPE: &str = "status_life_insurance";
const LINK_PATH: &str = "/services/api/files/lifeinsurance-document.phtml";
pub const RECENT_WINDOWS: usize = 4;
const MAX_STREAM_BYTES: u64 = 4_000_000;

static TITLE_DATE_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?i)situation au\s+(\d{1,2})(?:er)?\s+(\p{L}+)\s+(\d{4})")
        .expect("statement title regex")
});
static STREAM_RE: LazyLock<BytesRegex> = LazyLock::new(|| {
    BytesRegex::new(r"(?s-u)\d+\s+0\s+obj\b(.*?)(?:endobj|stream\r?\n(.*?)\r?\n?endstream)")
        .expect("statement stream regex")
});
static FRAGMENT_RE: LazyLock<BytesRegex> = LazyLock::new(|| {
    BytesRegex::new(r"(?s-u)(-?[0-9.]+)\s+(-?[0-9.]+)\s+(?:Td|Tm)\s|\(((?:\\.|[^\\()])*)\)\s*Tj")
        .expect("statement fragment regex")
});
static VALUE_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?i)EPARGNE ATTEINTE DE VOTRE CONTRAT AU\s*(\d{2})/(\d{2})/(\d{4})")
        .expect("statement value regex")
});
static PREMIUM_LABELS: LazyLock<[Regex; 2]> = LazyLock::new(|| {
    [
        r"Cumul des primes versées jusqu.au\b",
        r"Cumul des primes versées à compter du\b",
    ]
    .map(|start| {
        Regex::new(&format!(
            r"(?i){start}.*non remboursées au\s+\d{{1,2}}\s+décembre\s+(\d{{4}})"
        ))
        .expect("statement premium regex")
    })
});

/// What a contract was worth on the statement's day and, when printed, the premiums still in it.
#[derive(Debug, Clone, PartialEq)]
pub struct LifeStatement {
    pub date: NaiveDate,
    pub balance: Decimal,
    pub invested: Option<Decimal>,
}

fn changed(message: &str) -> NoticeError {
    NoticeError::new(FORMAT_CHANGED, message)
}

/// A situation statement, not the "as of today" one the same path also serves.
pub fn is_life_statement_link_on(href: &str, base_url: &str) -> bool {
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
    (same_origin || allowlisted)
        && url.username().is_empty()
        && url.password().is_none()
        && url.fragment().is_none()
        && url.path() == LINK_PATH
        && url
            .query_pairs()
            .filter(|(key, _)| key == "docType")
            .map(|(_, value)| value)
            .eq([LIFE_STATEMENT_TYPE])
}

/// The day a statement describes. It is in the title; the row's date is its publication.
pub fn life_statement_date(title: &str) -> Option<NaiveDate> {
    let title = html_unescape(title);
    let cap = TITLE_DATE_RE.captures(&title)?;
    NaiveDate::from_ymd_opt(
        cap[3].parse().ok()?,
        life_french_month(&cap[2])?,
        cap[1].parse().ok()?,
    )
}

/// Newest first, back to 2010. Past the [`RECENT_WINDOWS`] newest, the caller stops at the first
/// window that holds no statement.
pub fn life_statement_windows(today: NaiveDate) -> Vec<(NaiveDate, NaiveDate)> {
    let mut windows = life_history_windows_since(today, None);
    windows.reverse();
    windows
}

fn ascii85(data: &[u8]) -> Option<Vec<u8>> {
    let data = data.trim_ascii();
    let data = data.strip_suffix(b"~>").unwrap_or(data);
    let mut out = Vec::with_capacity(data.len() / 5 * 4 + 4);
    let (mut value, mut count) = (0u64, 0usize);
    for &byte in data {
        match byte {
            b'z' if count == 0 => out.extend_from_slice(&[0; 4]),
            b'!'..=b'u' => {
                value = value * 85 + u64::from(byte - b'!');
                count += 1;
                if count == 5 {
                    out.extend_from_slice(&u32::try_from(value).ok()?.to_be_bytes());
                    (value, count) = (0, 0);
                }
            }
            0 | b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c => {}
            _ => return None,
        }
    }
    if count == 1 {
        return None;
    }
    if count > 1 {
        for _ in count..5 {
            value = value * 85 + 84;
        }
        out.extend_from_slice(&u32::try_from(value).ok()?.to_be_bytes()[..count - 1]);
    }
    Some(out)
}

/// A PDF literal's bytes, read as the WinAnsi encoding of the statement fonts.
fn literal(raw: &[u8]) -> String {
    let mut bytes = Vec::with_capacity(raw.len());
    let mut input = raw.iter().copied().peekable();
    while let Some(byte) = input.next() {
        if byte != b'\\' {
            bytes.push(byte);
            continue;
        }
        let Some(next) = input.next() else { break };
        if !(b'0'..=b'7').contains(&next) {
            bytes.push(next);
            continue;
        }
        let mut code = u32::from(next - b'0');
        for _ in 0..2 {
            let Some(digit) = input.next_if(|d| (b'0'..=b'7').contains(d)) else {
                break;
            };
            code = code * 8 + u32::from(digit - b'0');
        }
        bytes.push((code & 0xff) as u8);
    }
    bytes
        .into_iter()
        .map(|byte| match byte {
            0x80 => '€',
            0x92 => '’',
            other => char::from(other),
        })
        .collect()
}

type Row = Vec<String>;

/// Per text stream, its rows from top to bottom, each left to right.
fn page_rows(raw: &[u8]) -> Result<Vec<Vec<Row>>, NoticeError> {
    let mut pages = Vec::new();
    for object in STREAM_RE.captures_iter(raw) {
        let dictionary = &object[1];
        let has = |name: &[u8]| dictionary.windows(name.len()).any(|w| w == name);
        let Some(payload) = object.get(2) else {
            continue;
        };
        if !has(b"ASCII85Decode") || has(b"DCTDecode") {
            continue;
        }
        let undecodable = || changed("Statement stream could not be decoded");
        let packed = ascii85(payload.as_bytes()).ok_or_else(undecodable)?;
        let mut content = Vec::new();
        ZlibDecoder::new(packed.as_slice())
            .take(MAX_STREAM_BYTES)
            .read_to_end(&mut content)
            .map_err(|_| undecodable())?;
        let mut rows: BTreeMap<Decimal, Vec<(Decimal, String)>> = BTreeMap::new();
        let mut position: Option<(Decimal, Decimal)> = None;
        for token in FRAGMENT_RE.captures_iter(&content) {
            if let Some(text) = token.get(3) {
                let text = literal(text.as_bytes())
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ");
                if let Some((x, y)) = position
                    && !text.is_empty()
                {
                    rows.entry(y.round()).or_default().push((x, text));
                }
            } else {
                let number = |index: usize| {
                    std::str::from_utf8(&token[index])
                        .ok()
                        .and_then(|value| value.parse::<Decimal>().ok())
                };
                position = number(1).zip(number(2));
            }
        }
        if !rows.is_empty() {
            pages.push(
                rows.into_values()
                    .rev()
                    .map(|mut row| {
                        row.sort_by_key(|(x, _)| *x);
                        row.into_iter().map(|(_, text)| text).collect()
                    })
                    .collect(),
            );
        }
    }
    Ok(pages)
}

fn row_amount(row: &[String]) -> Option<Decimal> {
    row.iter()
        .filter_map(|text| text.strip_suffix('€'))
        .filter_map(|text| parse_amount(text.trim()))
        .find(|value| !value.is_sign_negative())
}

pub fn parse_life_statement(raw: &[u8]) -> Result<LifeStatement, NoticeError> {
    if !raw.starts_with(b"%PDF-") {
        return Err(changed("Statement was not a PDF"));
    }
    let mut values: HashSet<(NaiveDate, Decimal)> = HashSet::new();
    // (slot, year the block is stated for) -> amount.
    let mut premiums: HashMap<(usize, i32), Option<Decimal>> = HashMap::new();
    for rows in page_rows(raw)? {
        for (index, row) in rows.iter().enumerate() {
            let line = row.join(" ");
            if let Some(cap) = VALUE_RE.captures(&line) {
                let amount = row_amount(row)
                    .ok_or_else(|| changed("Statement value row carried no amount"))?;
                let day = NaiveDate::parse_from_str(
                    &format!("{}-{}-{}", &cap[3], &cap[2], &cap[1]),
                    "%Y-%m-%d",
                )
                .map_err(|_| changed("Statement date was invalid"))?;
                values.insert((day, amount));
            }
            for (slot, pattern) in PREMIUM_LABELS.iter().enumerate() {
                // The amount sits on the row under its label.
                if let Some(stated) = pattern.captures(&line)
                    && let Some(below) = rows.get(index + 1)
                    && let Ok(year) = stated[1].parse()
                {
                    premiums
                        .entry((slot, year))
                        .or_insert_with(|| row_amount(below));
                }
            }
        }
    }
    let mut values = values.into_iter();
    let (Some((date, balance)), None) = (values.next(), values.next()) else {
        return Err(changed("Statement carried no single contract value"));
    };
    // A statement prints the premiums twice: as of the year before, for that year's tax rate,
    // and as of its own day, for the tax return. Only the latter counts.
    let of_year = |slot| premiums.get(&(slot, date.year())).copied().flatten();
    let invested = of_year(0)
        .zip(of_year(1))
        .and_then(|(before, after)| before.checked_add(after));
    Ok(LifeStatement {
        date,
        balance,
        invested,
    })
}
