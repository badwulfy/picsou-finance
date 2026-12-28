"""Synthetic situation statements: layout only, every figure and date made up."""

import base64
import unittest
import zlib
from datetime import date
from decimal import Decimal

import httpx

import main
from accounts_parser import AccountsFormatError
from life_statements import (
    is_life_statement_link,
    life_statement_date,
    parse_life_statement,
)

_LINK = "https://api.boursobank.com/services/api/files/lifeinsurance-document.phtml"


def statement_pdf(rows):
    content = b"".join(
        b"BT %d %d Td (%s) Tj ET\n" % (x, y, text.encode("cp1252"))
        for y, label, amount in rows
        for x, text in ((30, label), (400, amount))
    )
    packed = base64.a85encode(zlib.compress(content)) + b"~>"
    return (
        b"%PDF-1.3\n1 0 obj\n<< /Filter [ /ASCII85Decode /FlateDecode ] >>\nstream\n"
        + packed
        + b"\nendstream\nendobj\n"
    )


def yearly_statement(year, value="900,00 €", premiums=True):
    def label(start, of):
        return f"{start} 1 septembre 2000 et non remboursées au 31 décembre {of} :"

    rows = [(700, f"EPARGNE ATTEINTE DE VOTRE CONTRAT AU 31/12/{year}", value)]
    if premiums:
        rows += [
            # The year before's block comes first and must not be taken.
            (600, label("Cumul des primes versées jusqu'au", year - 1), ""),
            (590, "", "0,00 €"),
            (580, label("Cumul des primes versées à compter du", year - 1), ""),
            (570, "", "100,00 €"),
            (400, label("Cumul des primes versées jusqu'au", year), ""),
            (390, "", "0,00 €"),
            (380, label("Cumul des primes versées à compter du", year), ""),
            (370, "", "700,00 €"),
        ]
    return statement_pdf(rows)


def statement_list(year):
    return (
        '<table data-documents-list><tbody><tr class="table__line ">'
        f'<td><a title="Situation au 31 décembre {year} - 1 (nouvelle fenêtre)" '
        f'href="{_LINK}?docType=status_life_insurance&amp;mailId={year}">x</a></td>'
        f'<td class="documents__date">20/02/{year + 1}</td></tr></tbody></table>'
    )


class StatementParserTest(unittest.TestCase):
    def test_the_value_and_the_premiums_of_the_statement_day_are_read(self):
        self.assertEqual(
            parse_life_statement(yearly_statement(2024)),
            {"date": "2024-12-31", "balanceEur": Decimal("900.00"), "investedEur": Decimal("700.00")},
        )

    def test_a_statement_without_premiums_has_a_value_only(self):
        self.assertEqual(
            parse_life_statement(yearly_statement(2024, premiums=False)),
            {"date": "2024-12-31", "balanceEur": Decimal("900.00")},
        )

    def test_a_statement_without_one_value_is_refused(self):
        for raw in (
            b"%PDF-1.3 nothing",
            statement_pdf([(700, "EPARGNE ATTEINTE DE VOTRE CONTRAT AU 31/12/2024", "")]),
            b"<html></html>",
        ):
            with self.assertRaises(AccountsFormatError):
                parse_life_statement(raw)

    def test_the_situation_day_comes_from_the_title(self):
        self.assertEqual(life_statement_date("Situation au 31 décembre 2024 - 1"), date(2024, 12, 31))
        self.assertIsNone(life_statement_date("Relevé de situation en date d'aujourd'hui"))

    def test_only_a_statement_on_boursobank_is_followed(self):
        self.assertTrue(is_life_statement_link(f"{_LINK}?docType=status_life_insurance&mailId=1"))
        self.assertFalse(is_life_statement_link(f"{_LINK}?docType=EtatSituationActuel"))
        self.assertFalse(
            is_life_statement_link("https://example.test/x?docType=status_life_insurance")
        )


class StatementWalkTest(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        main._STATEMENT_CACHE.clear()
        main._STATEMENT_WALKS.clear()

    async def test_older_windows_are_walked_back_until_one_holds_no_statement(self):
        asked, downloads = [], []
        published = {"02/06/2023": 2024, "01/09/2017": 2023}

        def handler(request):
            if request.url.path.endswith(".phtml"):
                downloads.append(request.url.params["mailId"])
                if request.url.params["mailId"] == "2023":
                    return httpx.Response(200, content=b"%PDF-1.3 unreadable")
                return httpx.Response(200, content=yearly_statement(2024))
            start = request.url.params["FiltersLifeInsuranceType[fromDate]"]
            asked.append(start)
            html = statement_list(published[start]) if start in published else "<form name='FiltersLifeInsuranceType['></form>"
            return httpx.Response(200, text=html)

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            for day in (15, 16):
                entry = {}
                await main._read_life_statements(client, entry, "a1", today=date(2026, 10, day))
                self.assertEqual([p["date"] for p in entry["balanceHistory"]], ["2024-12-31"])
            # A walk done less than a month ago is answered without asking the bank.
            self.assertEqual(len(asked), 6)
            await main._read_life_statements(client, {}, "a1", today=date(2026, 11, 20))
        # Empty recent windows do not end the walk; the first empty older one does.
        self.assertEqual(len(asked), 12)
        self.assertEqual(
            asked[:6],
            ["02/05/2025", "02/06/2023", "02/07/2021", "02/08/2019", "01/09/2017", "02/10/2015"],
        )
        # A statement read once is not downloaded again; an unreadable one is retried.
        self.assertEqual(downloads.count("2024"), 1)
        self.assertEqual(downloads.count("2023"), 2)


if __name__ == "__main__":
    unittest.main()
