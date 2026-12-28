"""Annual assurance-vie situation statements.

Their PDFs are laid out unlike the notices and amendments: ASCII85 over Flate
streams, simple WinAnsi fonts with no ToUnicode map, and every text fragment
placed absolutely. Rows are rebuilt from those positions.
"""

from __future__ import annotations

import base64
import html as html_module
import re
import zlib
from datetime import date
from decimal import Decimal
from typing import Any
from urllib.parse import parse_qs, urlsplit

from accounts_parser import FORMAT_CHANGED, AccountsFormatError, parse_amount
from transaction_notices import (
    _LIFE_FRENCH_MONTHS,
    life_history_windows,
)

LIFE_STATEMENT_TYPE = "status_life_insurance"
# The newest windows are all asked, even without a statement.
RECENT_WINDOWS = 4
_LINK_PATH = "/services/api/files/lifeinsurance-document.phtml"
_MAX_STREAM_BYTES = 4_000_000

_TITLE_DATE_RE = re.compile(r"situation au\s+(\d{1,2})(?:er)?\s+([^\W\d_]+)\s+(\d{4})", re.IGNORECASE)
_STREAM_RE = re.compile(
    rb"\d+\s+0\s+obj\b((?:(?!endobj).)*?)stream\r?\n(.*?)\r?\n?endstream", re.DOTALL
)
_FRAGMENT_RE = re.compile(
    rb"(-?[\d.]+)\s+(-?[\d.]+)\s+(?:Td|Tm)\s|\(((?:\\.|[^\\()])*)\)\s*Tj", re.DOTALL
)
_VALUE_RE = re.compile(r"EPARGNE ATTEINTE DE VOTRE CONTRAT AU\s*(\d{2})/(\d{2})/(\d{4})", re.IGNORECASE)
_PREMIUM_LABELS = (
    re.compile(r"Cumul des primes versées jusqu.au\b.*non remboursées au\s+\d{1,2}\s+décembre\s+(\d{4})", re.IGNORECASE),
    re.compile(r"Cumul des primes versées à compter du\b.*non remboursées au\s+\d{1,2}\s+décembre\s+(\d{4})", re.IGNORECASE),
)


def is_life_statement_link(href: str) -> bool:
    """A situation statement, not the "as of today" one the same path also serves."""
    target = urlsplit(href)
    return (
        target.scheme == "https"
        and target.hostname in {"clients.boursobank.com", "api.boursobank.com"}
        and target.username is None
        and target.password is None
        and target.port in (None, 443)
        and target.path == _LINK_PATH
        and not target.fragment
        and parse_qs(target.query).get("docType") == [LIFE_STATEMENT_TYPE]
    )


def life_statement_date(title: str) -> date | None:
    """The day a statement describes. It is in the title; the row's date is its publication."""
    match = _TITLE_DATE_RE.search(html_module.unescape(title))
    if not match:
        return None
    month = _LIFE_FRENCH_MONTHS.get(match.group(2).casefold())
    if not month:
        return None
    try:
        return date(int(match.group(3)), month, int(match.group(1)))
    except ValueError:
        return None


def life_statement_windows(today: date) -> list[tuple[date, date]]:
    """Newest first, back to 2010. Past the [`RECENT_WINDOWS`] newest, the caller
    stops at the first window that holds no statement."""
    return list(reversed(life_history_windows(today)))


def _literal(raw: bytes) -> str:
    raw = re.sub(rb"\\([0-7]{1,3})", lambda m: bytes([int(m.group(1), 8) & 0xFF]), raw)
    return re.sub(rb"\\(.)", rb"\1", raw, flags=re.DOTALL).decode("cp1252", "replace")


def _page_rows(raw: bytes) -> list[list[list[str]]]:
    """Per text stream, its rows from top to bottom, each left to right."""
    pages = []
    for match in _STREAM_RE.finditer(raw):
        dictionary, payload = match.group(1), match.group(2)
        if b"ASCII85Decode" not in dictionary or b"DCTDecode" in dictionary:
            continue
        try:
            payload = payload.strip().removesuffix(b"~>")
            packed = base64.a85decode(payload, ignorechars=b" \t\r\n\x0b\x0c\x00")
            content = zlib.decompressobj().decompress(packed, _MAX_STREAM_BYTES)
        except (ValueError, zlib.error) as exc:
            raise AccountsFormatError(FORMAT_CHANGED, "Statement stream could not be decoded") from exc
        rows: dict[int, list[tuple[float, str]]] = {}
        position: tuple[float, float] | None = None
        for token in _FRAGMENT_RE.finditer(content):
            if token.group(3) is None:
                position = (float(token.group(1)), float(token.group(2)))
            elif position is not None:
                text = " ".join(_literal(token.group(3)).split())
                if text:
                    rows.setdefault(round(position[1]), []).append((position[0], text))
        if rows:
            pages.append([[text for _x, text in sorted(rows[y])] for y in sorted(rows, reverse=True)])
    return pages


def _amount(row: list[str]) -> Decimal | None:
    for text in row:
        if text.endswith("€"):
            value = parse_amount(text.removesuffix("€").strip())
            if value is not None and value >= 0:
                return value
    return None


def parse_life_statement(raw: bytes) -> dict[str, Any]:
    """The contract's value on the statement's day and, when printed, the premiums still in it."""
    if not raw.startswith(b"%PDF-"):
        raise AccountsFormatError(FORMAT_CHANGED, "Statement was not a PDF")
    values: set[tuple[date, Decimal]] = set()
    # (slot, year the block is stated for) -> amount.
    premiums: dict[tuple[int, int], Decimal | None] = {}
    for rows in _page_rows(raw):
        for index, row in enumerate(rows):
            line = " ".join(row)
            label = _VALUE_RE.search(line)
            if label:
                amount = _amount(row)
                day, month, year = (int(part) for part in label.groups())
                if amount is None:
                    raise AccountsFormatError(FORMAT_CHANGED, "Statement value row carried no amount")
                try:
                    values.add((date(year, month, day), amount))
                except ValueError as exc:
                    raise AccountsFormatError(FORMAT_CHANGED, "Statement date was invalid") from exc
            for slot, pattern in enumerate(_PREMIUM_LABELS):
                # The amount sits on the row under its label.
                stated = pattern.search(line)
                if stated and index + 1 < len(rows):
                    premiums.setdefault((slot, int(stated.group(1))), _amount(rows[index + 1]))
    if len(values) != 1:
        raise AccountsFormatError(FORMAT_CHANGED, "Statement carried no single contract value")
    ((day, balance),) = values
    point: dict[str, Any] = {"date": day.isoformat(), "balanceEur": balance}
    # A statement prints the premiums twice: as of the year before, for that year's
    # tax rate, and as of its own day, for the tax return. Only the latter counts.
    before, after = premiums.get((0, day.year)), premiums.get((1, day.year))
    if before is not None and after is not None:
        point["investedEur"] = before + after
    return point
