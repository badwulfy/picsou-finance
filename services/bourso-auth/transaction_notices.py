"""BoursoBank securities transaction notices ("avis d'opérés").

The documents page lists one notice per order in HTML; each notice is a PDF with
a small text layer (a single ToUnicode-mapped font) carrying the executed
operation. This module parses that list and the PDFs without a PDF dependency,
and turns each notice into one signed BUY/SELL operation for the account's
ledger. Anything that does not match the expected shape raises: a partial
history must never be presented as complete.
"""

from __future__ import annotations

import calendar
import hashlib
import html as html_module
import re
import zlib
from datetime import date, timedelta
from decimal import Decimal
from typing import Any
from urllib.parse import urlsplit

from accounts_parser import FORMAT_CHANGED, INVALID_DATA, AccountsFormatError, parse_amount

HISTORY_YEARS = 5
# The oldest day payments are looked for: a floor chosen by hand, tied to no contract.
LIFE_HISTORY_START = date(2010, 1, 1)
# BoursoBank rejects a document-search window wider than two years. 700 days
# keeps a margin under that limit, leap years included.
HISTORY_WINDOW_DAYS = 700

_ROW_RE = re.compile(r'<tr[^>]*class="table__line[^"]*"[^>]*>(.*?)</tr>', re.DOTALL | re.IGNORECASE)
_TD_RE = re.compile(r'<td[^>]*class="([^"]*)"[^>]*>(.*?)</td>', re.DOTALL | re.IGNORECASE)
_TAG_RE = re.compile(r"<[^>]+>")
_DATE_CELL_RE = re.compile(
    r'<td[^>]*class="[^"]*\bdocuments__date\b[^"]*"[^>]*>(.*?)</td>',
    re.DOTALL | re.IGNORECASE,
)
_NAME_CELL_RE = re.compile(
    r'<td[^>]*class="[^"]*\bdocuments__name\b[^"]*"[^>]*>(.*?)</td>',
    re.DOTALL | re.IGNORECASE,
)
_HREF_RE = re.compile(r'href="([^"]+)"', re.IGNORECASE)
_NEXT_URL_RE = re.compile(
    r'data-documents-next-pagination-url="([^"]+)"', re.IGNORECASE
)
_DOCUMENTS_TABLE_RE = re.compile(r"<table\b[^>]*\bdata-documents-list\b", re.IGNORECASE)
_ANY_ROW_RE = re.compile(r'<tr[^>]*class="table__line', re.IGNORECASE)

_FRENCH_DATE_RE = re.compile(r"^(?P<day>\d{2})/(?P<month>\d{2})/(?P<year>\d{4})$")
_EXECUTION_DATE_RE = re.compile(r"^\d{2}/\d{2}/\d{4}$")
_EXECUTION_TIME_RE = re.compile(r"^\d{2}:\d{2}:\d{2}$")
_ISIN_RE = re.compile(r"^[A-Z]{2}[A-Z0-9]{10}$")
_NATURE_RE = re.compile(r"^(ACHAT|VENTE)\s+COMPTANT(?:\s+ETR(?:ANGER)?)?$")


# ─── Documents list ─────────────────────────────────────────────────────────


def _strip(value: str) -> str:
    return " ".join(html_module.unescape(_TAG_RE.sub(" ", value)).split())


def _parse_list_date(raw: str) -> date:
    text = _strip(raw)
    match = _FRENCH_DATE_RE.match(text)
    if not match:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice row carried an unreadable date")
    try:
        return date(int(match.group("year")), int(match.group("month")), int(match.group("day")))
    except ValueError as exc:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice row carried an invalid date") from exc


def _require_search_form(html: str, form: str) -> None:
    """A table-less page is an empty window only if it is the documents search
    itself; an error or maintenance page must not read as "no document"."""
    if form not in html:
        raise AccountsFormatError(FORMAT_CHANGED, "Documents page was not the documents search")


def parse_notice_list(html: str) -> tuple[list[dict[str, str]], str | None]:
    """Parse one documents page (or a continuation fragment).

    Every data row must carry a notice link and a date; a row that looks like a
    document but does not parse refuses the whole page rather than silently
    dropping a notice.
    """
    if not _DOCUMENTS_TABLE_RE.search(html):
        # BoursoBank omits the table altogether when a date window holds no
        # document; an explicit range error still fails closed.
        if "intervalle de recherche est trop" in html.casefold():
            raise AccountsFormatError(FORMAT_CHANGED, "Notice list date window was refused")
        _require_search_form(html, "FiltersTradingAccountDocumentsType")
        return [], None

    rows: list[dict[str, str]] = []
    row_blocks = _ROW_RE.findall(html)
    if len(row_blocks) != len(_ANY_ROW_RE.findall(html)):
        raise AccountsFormatError(FORMAT_CHANGED, "Notice list carried an unreadable document row")

    for block in row_blocks:
        date_cell = _DATE_CELL_RE.search(block)
        name_cell = _NAME_CELL_RE.search(block)
        if not date_cell or not name_cell:
            raise AccountsFormatError(FORMAT_CHANGED, "Notice row omitted its date or name")
        href_match = _HREF_RE.search(name_cell.group(1))
        if not href_match:
            raise AccountsFormatError(FORMAT_CHANGED, "Notice row omitted its document link")
        rows.append(
            {
                "date": _parse_list_date(date_cell.group(1)).isoformat(),
                "title": _strip(name_cell.group(1))[:255],
                "href": html_module.unescape(href_match.group(1)),
            }
        )

    next_match = _NEXT_URL_RE.search(html)
    next_url = html_module.unescape(next_match.group(1)).strip() if next_match else None
    return rows, next_url or None


def _years_ago(day: date, years: int) -> date:
    year = day.year - years
    last_day = calendar.monthrange(year, day.month)[1]
    return date(year, day.month, min(day.day, last_day))


def _history_windows(
    today: date, since: date | None, floor: date
) -> list[tuple[date, date]]:
    start = max(floor, since) if since is not None else floor
    if start > today:
        return []
    windows: list[tuple[date, date]] = []
    step = timedelta(days=HISTORY_WINDOW_DAYS - 1)
    while start <= today:
        end = min(start + step, today)
        windows.append((start, end))
        start = end + timedelta(days=1)
    return windows


def history_windows(today: date, since: date | None = None) -> list[tuple[date, date]]:
    """Non-overlapping windows covering the last five years, or from `since`."""
    return _history_windows(today, since, _years_ago(today, HISTORY_YEARS))


def life_history_windows(today: date, since: date | None = None) -> list[tuple[date, date]]:
    """Life-insurance history reaches back to 2010."""
    return _history_windows(today, since, LIFE_HISTORY_START)


def is_notice_document_link(href: str) -> bool:
    """Only BoursoBank's transaction-notice download path, on its own hosts."""
    target = urlsplit(href)
    if (
        target.scheme != "https"
        or target.hostname not in {"clients.boursobank.com", "api.boursobank.com"}
        or target.username is not None
        or target.password is not None
        or target.port not in (None, 443)
        or target.path != "/services/api/files/transaction-notice-document.phtml"
        or target.fragment
    ):
        return False
    return bool(re.search(r"(?:[?&])id=[^&]+", target.query)) and "type=AO" in target.query.split("&")


# ─── PDF text extraction ────────────────────────────────────────────────────


def _pdf_objects(raw: bytes) -> dict[int, tuple[bytes, bytes | None]]:
    objects: dict[int, tuple[bytes, bytes | None]] = {}
    cursor = 0
    header = re.compile(rb"(\d+)\s+0\s+obj\b")
    while cursor < len(raw):
        match = header.search(raw, cursor)
        if not match:
            break
        number = int(match.group(1))
        body_start = match.end()
        stream_at = raw.find(b"stream", body_start)
        endobj_at = raw.find(b"endobj", body_start)
        if stream_at != -1 and (endobj_at == -1 or stream_at < endobj_at):
            dictionary = raw[body_start:stream_at]
            data_start = stream_at + len(b"stream")
            if raw[data_start : data_start + 2] == b"\r\n":
                data_start += 2
            elif raw[data_start : data_start + 1] in (b"\n", b"\r"):
                data_start += 1
            declared = re.search(rb"/Length\s+(\d+)", dictionary)
            if declared:
                length = int(declared.group(1))
                payload = raw[data_start : data_start + length]
                after = data_start + length
            else:
                after = data_start
                payload = b""
            endstream_at = raw.find(b"endstream", after)
            if endstream_at == -1:
                break
            if not declared:
                payload = raw[data_start:endstream_at].rstrip(b"\r\n")
            objects[number] = (dictionary, payload)
            cursor = endstream_at + len(b"endstream")
        else:
            body = raw[body_start : endobj_at if endobj_at != -1 else len(raw)]
            objects[number] = (body, None)
            cursor = endobj_at + len(b"endobj") if endobj_at != -1 else len(raw)
    return objects


def _decode_stream(dictionary: bytes, payload: bytes | None) -> bytes:
    if payload is None:
        return b""
    if b"/FlateDecode" in dictionary:
        try:
            return zlib.decompress(payload)
        except zlib.error:
            try:
                return zlib.decompress(payload.rstrip(b"\r\n"))
            except zlib.error as exc:
                raise AccountsFormatError(FORMAT_CHANGED, "Notice PDF stream could not be decoded") from exc
    return payload


def _utf16_value(hex_value: str) -> str:
    try:
        data = bytes.fromhex(hex_value if len(hex_value) % 2 == 0 else "0" + hex_value)
        return data.decode("utf-16-be")
    except (ValueError, UnicodeDecodeError):
        return "\ufffd"


def _parse_cmap(data: bytes) -> tuple[int, dict[int, str]]:
    text = data.decode("latin1")
    mapping: dict[int, str] = {}
    code_digits = 0
    for block in re.findall(r"beginbfchar(.*?)endbfchar", text, re.DOTALL):
        for source, target in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", block):
            code_digits = max(code_digits, len(source))
            mapping[int(source, 16)] = _utf16_value(target)
    for block in re.findall(r"beginbfrange(.*?)endbfrange", text, re.DOTALL):
        for match in re.finditer(
            r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(?:\[(.*?)\]|<([0-9A-Fa-f]+)>)",
            block,
            re.DOTALL,
        ):
            code_digits = max(code_digits, len(match.group(1)))
            start, end = int(match.group(1), 16), int(match.group(2), 16)
            if match.group(3) is not None:
                for index, value in enumerate(re.findall(r"<([0-9A-Fa-f]+)>", match.group(3))):
                    if start + index <= end:
                        mapping[start + index] = _utf16_value(value)
            else:
                base = int(match.group(4), 16)
                for offset in range(end - start + 1):
                    mapping[start + offset] = chr(base + offset)
    code_bytes = max(1, (code_digits + 1) // 2)
    return code_bytes, mapping


def _balanced_dict_at(text: str, start: int) -> str | None:
    depth = 0
    index = start
    while index < len(text) - 1:
        if text.startswith("<<", index):
            depth += 1
            index += 2
        elif text.startswith(">>", index):
            depth -= 1
            index += 2
            if depth == 0:
                return text[start:index]
        else:
            index += 1
    return None


def _font_cmaps(page_text: str, objects: dict[int, tuple[bytes, bytes | None]]) -> dict[str, tuple[int, dict[int, str]]]:
    font_dict_text: str | None = None
    font_marker = re.search(r"/Font\s*<<", page_text)
    if font_marker:
        font_dict_text = _balanced_dict_at(page_text, font_marker.end() - 2)
    else:
        resources_ref = re.search(r"/Resources\s+(\d+)\s+0\s+R", page_text)
        if resources_ref:
            resources = objects.get(int(resources_ref.group(1)))
            if resources is not None:
                resources_text = resources[0].decode("latin1")
                marker = re.search(r"/Font\s*<<", resources_text)
                if marker:
                    font_dict_text = _balanced_dict_at(resources_text, marker.end() - 2)
    if not font_dict_text:
        return {}
    cmaps: dict[str, tuple[int, dict[int, str]]] = {}
    for name, object_ref in re.findall(r"/([A-Za-z0-9]+)\s+(\d+)\s+0\s+R", font_dict_text):
        font = objects.get(int(object_ref))
        if font is None:
            continue
        to_unicode = re.search(r"/ToUnicode\s+(\d+)\s+0\s+R", font[0].decode("latin1"))
        if not to_unicode:
            continue
        cmap_object = objects.get(int(to_unicode.group(1)))
        if cmap_object is None:
            continue
        cmaps[name] = _parse_cmap(_decode_stream(cmap_object[0], cmap_object[1]))
    return cmaps


def _read_literal_string(data: bytes, start: int) -> tuple[bytes, int]:
    index = start + 1
    depth = 1
    output = bytearray()
    escapes = {
        ord("n"): 10,
        ord("r"): 13,
        ord("t"): 9,
        ord("b"): 8,
        ord("f"): 12,
        ord("("): 40,
        ord(")"): 41,
        ord("\\"): 92,
    }
    while index < len(data) and depth:
        byte = data[index]
        if byte == ord("\\"):
            index += 1
            if index >= len(data):
                break
            escaped = data[index]
            if escaped in escapes:
                output.append(escapes[escaped])
                index += 1
            elif 48 <= escaped <= 55:
                octal = bytearray([escaped])
                index += 1
                for _ in range(2):
                    if index < len(data) and 48 <= data[index] <= 55:
                        octal.append(data[index])
                        index += 1
                    else:
                        break
                output.append(int(octal, 8) & 0xFF)
            elif escaped in (10, 13):
                if escaped == 13 and index + 1 < len(data) and data[index + 1] == 10:
                    index += 1
                index += 1
            else:
                output.append(escaped)
                index += 1
        elif byte == ord("("):
            depth += 1
            output.append(byte)
            index += 1
        elif byte == ord(")"):
            depth -= 1
            index += 1
            if depth:
                output.append(byte)
        else:
            output.append(byte)
            index += 1
    return bytes(output), index


def _content_lines(content: bytes, cmaps: dict[str, tuple[int, dict[int, str]]]) -> list[str]:
    tokens: list[tuple[str, Any]] = []
    index = 0
    length = len(content)
    while index < length:
        byte = content[index]
        if chr(byte).isspace():
            index += 1
            continue
        if byte == ord("%"):
            while index < length and content[index] not in (10, 13):
                index += 1
            continue
        if byte == ord("("):
            value, index = _read_literal_string(content, index)
            tokens.append(("str", value))
            continue
        if byte == ord("/"):
            end = index + 1
            while end < length and not chr(content[end]).isspace() and content[end] not in b"()<>[]{}/%":
                end += 1
            tokens.append(("name", content[index + 1 : end].decode("latin1")))
            index = end
            continue
        if byte == ord("<"):
            if content[index : index + 2] == b"<<":
                index += 2
                continue
            end = content.find(b">", index + 1)
            if end == -1:
                break
            hex_text = re.sub(rb"\s+", b"", content[index + 1 : end]).decode("latin1")
            if len(hex_text) % 2:
                hex_text += "0"
            try:
                tokens.append(("str", bytes.fromhex(hex_text)))
            except ValueError:
                tokens.append(("str", b""))
            index = end + 1
            continue
        if byte == ord(">") and content[index : index + 2] == b">>":
            index += 2
            continue
        if byte in b"[]":
            tokens.append(("punct", chr(byte)))
            index += 1
            continue
        end = index
        while end < length and not chr(content[end]).isspace() and content[end] not in b"()<>[]{}/%":
            end += 1
        token = content[index:end].decode("latin1")
        tokens.append(("num" if re.fullmatch(r"-?\d+(?:\.\d+)?", token) else "op", token))
        index = end

    lines: list[str] = []
    current: list[str] = []
    stack: list[tuple[str, Any]] = []
    font: str | None = None

    def flush() -> None:
        nonlocal current
        lines.append("".join(current))
        current = []

    def decode_string(raw: bytes) -> str:
        cmap_entry = cmaps.get(font) if font else None
        if not cmap_entry:
            return ""
        code_bytes, cmap = cmap_entry
        text = []
        for position in range(0, len(raw) - code_bytes + 1, code_bytes):
            code = int.from_bytes(raw[position : position + code_bytes], "big")
            text.append(cmap.get(code, "\ufffd"))
        return "".join(text)

    for kind, value in tokens:
        if kind in ("num", "name", "str", "punct"):
            stack.append((kind, value))
            continue
        if kind != "op":
            continue
        if value == "Tf":
            if len(stack) >= 2 and stack[-2][0] == "name":
                font = stack[-2][1]
            stack.clear()
        elif value in ("Td", "TD", "Tm", "T*"):
            flush()
            stack.clear()
        elif value == "Tj":
            if stack and stack[-1][0] == "str":
                current.append(decode_string(stack[-1][1]))
            stack.clear()
        elif value == "TJ":
            for item_kind, item_value in stack:
                if item_kind == "str":
                    current.append(decode_string(item_value))
            stack.clear()
        elif value == "ET":
            flush()
            stack.clear()
        else:
            stack.clear()
    if current:
        flush()
    return lines


def extract_pdf_lines(raw: bytes) -> list[str]:
    """Decoded text chunks in reading order, including blank column cells."""
    if not raw.startswith(b"%PDF-"):
        raise AccountsFormatError(FORMAT_CHANGED, "Notice document was not a PDF")
    objects = _pdf_objects(raw)
    if not objects:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice PDF carried no objects")
    lines: list[str] = []
    page_objects = [
        (number, body)
        for number, (body, _payload) in objects.items()
        if re.search(rb"/Type\s*/Page\b(?!s)", body)
    ]
    if not page_objects:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice PDF carried no page")
    for _number, page_body in page_objects:
        page_text = page_body.decode("latin1")
        cmaps = _font_cmaps(page_text, objects)
        content_ids: list[int] = []
        single = re.search(r"/Contents\s+(\d+)\s+0\s+R", page_text)
        if single:
            content_ids.append(int(single.group(1)))
        else:
            array = re.search(r"/Contents\s*\[(.*?)\]", page_text, re.DOTALL)
            if array:
                content_ids.extend(int(ref) for ref in re.findall(r"(\d+)\s+0\s+R", array.group(1)))
        if not content_ids:
            raise AccountsFormatError(FORMAT_CHANGED, "Notice PDF page carried no content")
        content = b"\n".join(
            _decode_stream(*objects[ref]) for ref in content_ids if ref in objects
        )
        lines.extend(_content_lines(content, cmaps))
    return lines


# ─── One notice ─────────────────────────────────────────────────────────────


def _token_text(line: str) -> str:
    return " ".join(line.split())


def _line_after_value(lines: list[str], index: int) -> str:
    """The value following a labelled row, either on the same line or the next one."""
    remainder = lines[index].split(":", 1)[1].strip() if ":" in lines[index] else ""
    if remainder:
        return remainder
    for candidate in lines[index + 1 :]:
        cleaned = _token_text(candidate)
        if cleaned:
            return cleaned
    return ""


def _label_money(lines: list[str], prefixes: tuple[str, ...]) -> Decimal | None:
    for index, line in enumerate(lines):
        for prefix in prefixes:
            if not line.startswith(prefix):
                continue
            remainder = line[len(prefix) :].strip(" :")
            if remainder and "EUR" in remainder.upper():
                try:
                    return _money(remainder)
                except AccountsFormatError:
                    pass
            for candidate in lines[index + 1 : index + 5]:
                if not candidate:
                    continue
                if "EUR" in candidate.upper():
                    try:
                        return _money(candidate)
                    except AccountsFormatError:
                        pass
            return None
    return None


def _money(raw: str, *, allow_blank: bool = False) -> Decimal:
    cleaned = _token_text(raw).upper().removeprefix("EUR").removesuffix("EUR").strip()
    if not cleaned:
        if allow_blank:
            return Decimal("0")
        raise AccountsFormatError(INVALID_DATA, "Notice carried no amount")
    value = parse_amount(cleaned)
    if value is None:
        raise AccountsFormatError(INVALID_DATA, "Notice carried an unreadable amount")
    return value


def _parse_notice_date(raw: str) -> date:
    match = _EXECUTION_DATE_RE.match(_token_text(raw))
    if not match:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice carried no execution date")
    day, month, year = (int(part) for part in raw.strip().split("/"))
    try:
        return date(year, month, day)
    except ValueError as exc:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice carried an invalid execution date") from exc


def parse_notice_lines(raw_lines: list[str]) -> dict[str, Any]:
    lines = [_token_text(line) for line in raw_lines]

    nature_index = next(
        (index for index, line in enumerate(lines) if _NATURE_RE.match(line)),
        None,
    )
    if nature_index is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice carried an unsupported operation")
    nature = lines[nature_index]
    side = _NATURE_RE.match(nature)
    if side is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice carried an unsupported operation")
    action = side.group(1)
    tx_type = "BUY" if action == "ACHAT" else "SELL"

    header_index = next(
        (index for index, line in enumerate(lines) if line.startswith("Date et heure")),
        None,
    )
    if header_index is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its execution table")
    date_index = next(
        (
            index
            for index in range(header_index + 1, len(lines))
            if _EXECUTION_DATE_RE.match(lines[index])
        ),
        None,
    )
    if date_index is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its execution date")
    trade_date = _parse_notice_date(lines[date_index])

    time_index = next(
        (
            index
            for index in range(date_index + 1, min(date_index + 3, len(lines)))
            if _EXECUTION_TIME_RE.match(lines[index])
        ),
        None,
    )
    if time_index is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its execution time")
    values: list[tuple[int, str]] = [
        (index, line) for index, line in enumerate(lines) if line and index > time_index
    ]
    if not values:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its quantity")
    quantity_index, quantity_raw = values[0]
    quantity = parse_amount(quantity_raw.replace(" ", ""))
    if quantity is None or quantity <= 0:
        raise AccountsFormatError(INVALID_DATA, "Notice carried an invalid quantity")
    if len(values) < 2:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its instrument label")
    label = values[1][1]
    if len(label) > 255:
        label = label[:255]

    isin_index = next(
        (index for index, line in enumerate(lines) if line.startswith("Code ISIN")),
        None,
    )
    if isin_index is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its ISIN")
    isin = _line_after_value(lines, isin_index).strip().upper()
    if not _ISIN_RE.fullmatch(isin):
        raise AccountsFormatError(INVALID_DATA, "Notice carried an invalid ISIN")

    price_index = next(
        (index for index, line in enumerate(lines) if line.startswith("Cours exécuté")),
        None,
    )
    if price_index is None:
        raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its executed price")
    price_raw = _line_after_value(lines, price_index)
    if "EUR" not in price_raw.upper():
        raise AccountsFormatError(INVALID_DATA, "Notice executed price was not in EUR")
    unit_price = _money(price_raw)
    if unit_price <= 0:
        raise AccountsFormatError(INVALID_DATA, "Notice carried a non-positive executed price")

    footer_index = next(
        (index for index, line in enumerate(lines) if line.startswith("Montant brut")),
        None,
    )
    gross: Decimal | None = None
    fees: Decimal | None = None
    net: Decimal | None = None
    if footer_index is not None and footer_index + 7 < len(lines):
        headers = [lines[footer_index + offset] for offset in range(4)]
        if (
            headers[0].startswith("Montant brut")
            and headers[1].startswith("Commission")
            and headers[2].startswith("Frais")
            and headers[3].startswith("Montant net")
        ):
            value_lines = lines[footer_index + 4 : footer_index + 8]
            if all("EUR" in value or not value for value in value_lines):
                gross = _money(value_lines[0])
                commission = _money(value_lines[1], allow_blank=True)
                frais = _money(value_lines[2], allow_blank=True)
                net = _money(value_lines[3])
                fees = commission + frais
    if gross is None or fees is None or net is None:
        # Foreign-order notices ("ACHAT COMPTANT ETR") use a different amount
        # block: no gross column, only fees and the net amount. Gross is then
        # quantity x executed price, checked against the notice's fee total.
        gross = quantity * unit_price
        fees = _label_money(
            lines,
            ("Montant total des frais", "Total des frais", "Frais divers"),
        )
        net = _label_money(lines, ("Montant net",))
        if fees is None or net is None:
            raise AccountsFormatError(FORMAT_CHANGED, "Notice omitted its amount table")
    if gross <= 0 or net <= 0 or fees < 0:
        raise AccountsFormatError(INVALID_DATA, "Notice carried invalid amounts")
    tolerance = max(Decimal("0.05"), quantity * Decimal("0.0005") + Decimal("0.01"))
    if abs(quantity * unit_price - gross) > tolerance:
        raise AccountsFormatError(INVALID_DATA, "Notice gross amount did not match quantity and price")
    expected_net = gross + fees if tx_type == "BUY" else gross - fees
    if abs(expected_net - net) > Decimal("0.05"):
        raise AccountsFormatError(INVALID_DATA, "Notice net amount did not match its fees")
    amount = -net if tx_type == "BUY" else net
    return {
        "date": trade_date.isoformat(),
        "description": label,
        "amount": amount,
        "kind": nature,
        "txType": tx_type,
        "isin": isin,
        "quantity": quantity,
        "unitPrice": unit_price,
        "fees": fees,
        "currency": "EUR",
    }


def parse_transaction_notice(raw: bytes) -> dict[str, Any]:
    return parse_notice_lines(extract_pdf_lines(raw))


# ─── Stable identifiers ─────────────────────────────────────────────────────


def _material(notice: dict[str, Any]) -> str:
    fields = (
        "date", "txType", "isin", "quantity", "unitPrice", "fees", "amount", "kind", "description"
    )
    return "|".join("" if notice.get(field) is None else str(notice[field]) for field in fields)


def fingerprint_notices(notices: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Give notices deterministic ids, independent of download order or URL tokens.

    Identical notices on the same day are distinguished by their occurrence
    count, so two real identical trades remain two rows.
    """
    ordered = sorted(notices, key=lambda item: (_material(item), item.get("date", "")))
    seen: dict[str, int] = {}
    identified: list[dict[str, Any]] = []
    for notice in ordered:
        material = _material(notice)
        occurrence = seen.get(material, 0)
        seen[material] = occurrence + 1
        digest = hashlib.sha256(f"{material}|{occurrence}".encode()).hexdigest()[:32]
        identified.append({**notice, "externalId": f"nb_{digest}"})
    return identified


# ─── Life-insurance amendment documents ─────────────────────────────────────

LIFE_DOCUMENTS_PATH = "/documents/assurance-vie/"
LIFE_DOCUMENT_TYPES = (
    "amendments_life_insurance",
    "payments_life_insurance",
)
_LIFE_LINK_PATH = "/services/api/files/lifeinsurance-document-amendment.phtml"
_LIFE_FRENCH_MONTHS = {
    "janvier": 1, "février": 2, "fevrier": 2, "mars": 3, "avril": 4,
    "mai": 5, "juin": 6, "juillet": 7, "août": 8, "aout": 8,
    "septembre": 9, "octobre": 10, "novembre": 11, "décembre": 12, "decembre": 12,
}


def is_life_amendment_link(href: str) -> bool:
    target = urlsplit(href)
    if (
        target.scheme != "https"
        or target.hostname not in {"clients.boursobank.com", "api.boursobank.com"}
        or target.username is not None
        or target.password is not None
        or target.port not in (None, 443)
        or target.path != _LIFE_LINK_PATH
        or target.fragment
    ):
        return False
    return bool(re.search(r"(?:^|[?&])operationId=[^&]+", target.query))


def parse_life_document_list(html: str) -> tuple[list[dict[str, str]], str | None]:
    if not _DOCUMENTS_TABLE_RE.search(html):
        if "intervalle de recherche est trop" in html.casefold():
            raise AccountsFormatError(FORMAT_CHANGED, "Life-insurance date window was refused")
        _require_search_form(html, "FiltersLifeInsuranceType")
        return [], None
    rows: list[dict[str, str]] = []
    row_blocks = _ROW_RE.findall(html)
    if len(row_blocks) != len(_ANY_ROW_RE.findall(html)):
        raise AccountsFormatError(FORMAT_CHANGED, "Life-insurance list carried an unreadable row")
    for block in row_blocks:
        href_match = re.search(
            r'href="([^"]*lifeinsurance-document(?:-amendment\.phtml|\.phtml\?docType=status_life_insurance)[^"]*)"',
            block,
            re.IGNORECASE,
        )
        if not href_match:
            continue
        date_cell = _DATE_CELL_RE.search(block)
        if not date_cell:
            raise AccountsFormatError(FORMAT_CHANGED, "Life-insurance row omitted its date")
        title_match = re.search(r'<a[^>]*title="([^"]+)"', block, re.IGNORECASE | re.DOTALL)
        title = _strip(title_match.group(1)) if title_match else ""
        if title.endswith("(nouvelle fenêtre)"):
            title = title[: -len("(nouvelle fenêtre)")].strip()
        rows.append(
            {
                "date": _parse_list_date(date_cell.group(1)).isoformat(),
                "title": title[:255],
                "href": html_module.unescape(href_match.group(1)),
            }
        )
    next_match = _NEXT_URL_RE.search(html)
    next_url = html_module.unescape(next_match.group(1)).strip() if next_match else None
    return rows, next_url or None


def _parse_life_date(text: str) -> date:
    for prefix in (r"Date d'effet", r"en date du", r"\ble"):
        match = re.search(
            rf"{prefix}\s*:?\s*(\d{{1,2}})\s+([A-Za-zéû]+)\s+(\d{{4}})",
            text,
            re.IGNORECASE,
        )
        if match:
            month = _LIFE_FRENCH_MONTHS.get(match.group(2).casefold())
            if month:
                try:
                    return date(int(match.group(3)), month, int(match.group(1)))
                except ValueError:
                    pass
        numeric = re.search(
            rf"{prefix}\s*:?\s*(\d{{2}})/(\d{{2}})/(\d{{4}})",
            text,
            re.IGNORECASE,
        )
        if numeric:
            day, month, year = (int(part) for part in numeric.groups())
            try:
                return date(year, month, day)
            except ValueError:
                pass
    raise AccountsFormatError(FORMAT_CHANGED, "Life-insurance document carried no operation date")


def parse_life_document_lines(raw_lines: list[str]) -> dict[str, Any] | None:
    text = " ".join("".join(raw_lines).split())
    upper = text.upper()
    if "VERSEMENT" not in upper:
        # Arbitrages, dividend distributions and other non-payment amendments
        # do not move external money; they are not part of the ledger import.
        return None
    trade_date = _parse_life_date(text)
    amount_match = re.search(
        r"Montant net investi\s*:\s*([\d\s\u00a0\u202f.,]+)\s*Euros",
        text,
        re.IGNORECASE,
    ) or re.search(
        r"Montant brut versé\s*:\s*([\d\s\u00a0\u202f.,]+)\s*Euros",
        text,
        re.IGNORECASE,
    )
    if not amount_match:
        # Profile reallocations and other non-payment amendments can mention
        # "versement" in their generic text without carrying a paid amount.
        return None
    amount = parse_amount(amount_match.group(1))
    if amount is None or amount <= 0:
        raise AccountsFormatError(INVALID_DATA, "Life-insurance document carried an invalid amount")
    return {
        "date": trade_date.isoformat(),
        "description": "Versement assurance vie",
        "amount": amount,
        "kind": "VERSEMENT",
        "txType": "DEPOSIT",
        "currency": "EUR",
    }


def parse_life_document(raw: bytes) -> dict[str, Any] | None:
    return parse_life_document_lines(extract_pdf_lines(raw))


def fingerprint_life_operations(operations: list[dict[str, Any]]) -> list[dict[str, Any]]:
    def material(item: dict[str, Any]) -> str:
        return "|".join(
            "" if item.get(field) is None else str(item[field])
            for field in ("date", "amount", "kind", "description")
        )

    ordered = sorted(operations, key=lambda item: (material(item), item.get("date", "")))
    seen: dict[str, int] = {}
    identified: list[dict[str, Any]] = []
    for operation in ordered:
        key = material(operation)
        occurrence = seen.get(key, 0)
        seen[key] = occurrence + 1
        digest = hashlib.sha256(f"{key}|{occurrence}".encode()).hexdigest()[:32]
        identified.append({**operation, "externalId": f"av_{digest}"})
    return identified
