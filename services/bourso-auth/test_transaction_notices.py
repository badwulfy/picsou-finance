"""Synthetic tests for the BoursoBank transaction-notice parser and fetcher."""

from datetime import date, timedelta
from decimal import Decimal
import unittest
from unittest import TestCase

import httpx

from fixtures import (
    EMPTY_DOCUMENTS_HTML,
    NOTICE_HREF,
    NOTICE_ISIN,
    NOTICE_LINES,
    NOTICE_PDF,
    documents_page,
    notice_pdf,
)
from main import (
    _NOTICE_CACHE,
    _fetch_security_notices,
    _notice_continuation_key,
    _notice_documents_url,
)
from transaction_notices import (
    HISTORY_WINDOW_DAYS,
    fingerprint_life_operations,
    fingerprint_notices,
    history_windows,
    life_history_windows,
    is_life_amendment_link,
    is_notice_document_link,
    parse_life_document_lines,
    parse_life_document_list,
    parse_notice_list,
    parse_notice_lines,
    parse_transaction_notice,
)


def _notice_lines(**overrides):
    lines = list(NOTICE_LINES)
    fields = {
        "nature": 2,
        "label": 12,
        "isin": 20,
        "price": 22,
        "gross": 29,
        "commission": 30,
        "fees": 31,
        "net": 32,
    }
    for name, index in fields.items():
        if name in overrides:
            lines[index] = overrides[name]
    return lines

class ParseNoticeTest(TestCase):
    def test_an_executed_purchase_becomes_a_signed_buy(self):
        notice = parse_transaction_notice(NOTICE_PDF)
        self.assertEqual(notice["date"], "2026-03-10")
        self.assertEqual(notice["txType"], "BUY")
        self.assertEqual(notice["kind"], "ACHAT COMPTANT")
        self.assertEqual(notice["description"], "FONDS EXEMPLE UCITS ETF")
        self.assertEqual(notice["isin"], NOTICE_ISIN)
        self.assertEqual(notice["quantity"], Decimal("10"))
        self.assertEqual(notice["unitPrice"], Decimal("12.000"))
        self.assertEqual(notice["fees"], Decimal("0.00"))
        self.assertEqual(notice["amount"], Decimal("-120.00"))
        self.assertEqual(notice["currency"], "EUR")

    def test_an_etr_purchase_is_still_a_buy(self):
        notice = parse_notice_lines(_notice_lines(nature="ACHAT COMPTANT ETR"))
        self.assertEqual(notice["txType"], "BUY")
        self.assertEqual(notice["kind"], "ACHAT COMPTANT ETR")

    def test_an_etr_notice_with_the_alternate_amount_block_is_accepted(self):
        lines = _notice_lines(nature="ACHAT COMPTANT ETR")
        lines = lines[:25] + [
            "Frais divers",
            "0,00 EUR",
            "Montant total des frais",
            "0,00 EUR",
            "Montant net au débit de votre compte",
            "120,00 EUR",
        ]
        notice = parse_notice_lines(lines)
        self.assertEqual(notice["txType"], "BUY")
        self.assertEqual(notice["amount"], Decimal("-120.00"))
        self.assertEqual(notice["fees"], Decimal("0.00"))

    def test_a_sale_credits_the_net_amount_after_fees(self):
        lines = _notice_lines(
            nature="VENTE COMPTANT",
            gross="120,00 EUR",
            commission="1,00 EUR",
            fees="1,50 EUR",
            net="117,50 EUR",
        )
        lines[lines.index("Montant net au débit de votre compte")] = (
            "Montant net au crédit de votre compte"
        )
        notice = parse_notice_lines(lines)
        self.assertEqual(notice["txType"], "SELL")
        self.assertEqual(notice["fees"], Decimal("2.50"))
        self.assertEqual(notice["amount"], Decimal("117.50"))

    def test_a_notice_with_an_unknown_operation_or_bad_amounts_is_refused(self):
        with self.assertRaisesRegex(Exception, "unsupported operation"):
            parse_notice_lines(_notice_lines(nature="SOUSCRIPTION"))
        with self.assertRaisesRegex(Exception, "gross amount"):
            parse_notice_lines(_notice_lines(gross="999,00 EUR"))
        with self.assertRaisesRegex(Exception, "net amount"):
            parse_notice_lines(_notice_lines(net="119,00 EUR"))
        with self.assertRaisesRegex(Exception, "invalid ISIN"):
            parse_notice_lines(_notice_lines(isin="NOT-AN-ISIN"))

    def test_a_non_pdf_or_a_non_notice_pdf_is_refused(self):
        with self.assertRaisesRegex(Exception, "not a PDF"):
            parse_transaction_notice(b"<html>not a pdf</html>")
        with self.assertRaisesRegex(Exception, "unsupported operation"):
            parse_notice_lines(["some", "other", "document"])

    def test_the_same_notice_keeps_its_identifier_in_any_download_order(self):
        first = parse_transaction_notice(NOTICE_PDF)
        second = parse_transaction_notice(
            notice_pdf(_notice_lines(label="AUTRE FONDS EXEMPLE", isin="FR0000000001", net="120,00 EUR"))
        )
        self.assertEqual(
            [item["externalId"] for item in fingerprint_notices([first, second])],
            [item["externalId"] for item in fingerprint_notices([second, first])],
        )
        ids = [item["externalId"] for item in fingerprint_notices([first, second])]
        self.assertEqual(len(set(ids)), 2)
        self.assertTrue(all(identifier.startswith("nb_") for identifier in ids))

    def test_two_identical_notices_stay_two_rows(self):
        notice = parse_transaction_notice(NOTICE_PDF)
        items = fingerprint_notices([notice, notice])
        self.assertEqual(len({item["externalId"] for item in items}), 2)


class NoticeListTest(TestCase):
    def test_reads_notice_rows_and_the_next_pagination_url(self):
        next_url = (
            "https://clients.boursobank.com/feature-redirect"
            "?featureId=customer.documents_list_more&params%5BcontinuationKey%5D=next-key"
        )
        html = documents_page(
            [("Avis d'opérés (FONDS EXEMPLE - FR0000000000)", "10/03/2026", NOTICE_HREF)],
            next_url=next_url,
        )
        rows, next_value = parse_notice_list(html)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["date"], "2026-03-10")
        self.assertEqual(rows[0]["href"], NOTICE_HREF)
        self.assertEqual(next_value, next_url)
        self.assertEqual(_notice_continuation_key(next_url), "next-key")

    def test_an_empty_table_is_a_complete_empty_page(self):
        self.assertEqual(parse_notice_list(EMPTY_DOCUMENTS_HTML), ([], None))

    def test_a_row_without_its_link_is_refused_and_only_the_search_page_is_empty(self):
        with self.assertRaisesRegex(Exception, "omitted its document link"):
            parse_notice_list(
                '<table data-documents-list><tbody><tr class="table__line ">'
                '<td class="documents__name">Avis d\'opérés</td>'
                '<td class="documents__date">10/03/2026</td></tr></tbody></table>'
            )
        search = '<form><input name="FiltersTradingAccountDocumentsType[fromDate]"></form>'
        self.assertEqual(parse_notice_list(search), ([], None))
        with self.assertRaisesRegex(Exception, "not the documents search"):
            parse_notice_list("<html>temporary error</html>")
        with self.assertRaisesRegex(Exception, "date window was refused"):
            parse_notice_list("<html>Votre intervalle de recherche est trop étendu.</html>")

    def test_history_windows_cover_the_last_five_years_without_overlap(self):
        today = date(2026, 12, 27)
        windows = history_windows(today)
        self.assertEqual(windows[0][0], date(2021, 12, 27))
        self.assertEqual(windows[-1][1], today)
        for previous, current in zip(windows, windows[1:]):
            self.assertEqual(current[0] - previous[1], timedelta(days=1))
        for start, end in windows:
            self.assertLess((end - start).days + 1, 2 * 365)
            self.assertLessEqual((end - start).days + 1, HISTORY_WINDOW_DAYS)
        url = _notice_documents_url("a" * 32, date(2026, 1, 1), date(2026, 12, 27))
        self.assertIn("FAM_AO", url)
        self.assertIn("FAM_PEA", url)
        self.assertIn("accountsKeys", url)

    def test_a_life_payment_identifier_matches_the_native_sidecar(self):
        operation = parse_life_document_lines(
            [
                "Versement libre",
                " Date d'effet: 15 mars 2019",
                " Montant brut versé: 1 010,00 Euros",
                " Montant net investi: 1 000,00 Euros",
            ]
        )
        self.assertEqual(operation["amount"], Decimal("1000.00"))
        self.assertEqual(fingerprint_life_operations([operation])[0]["externalId"], "av_e39e4d4b122fcd22a2ce0e70812e04ed")

    def test_a_payment_dated_in_words_after_le_is_read(self):
        operation = parse_life_document_lines(
            ["Versement libre le 15 mars 2019", " Montant net investi: 1 000,00 Euros"]
        )
        self.assertEqual(operation["date"], "2019-03-15")

    def test_life_insurance_history_reaches_back_to_2010(self):
        windows = life_history_windows(date(2026, 12, 28))
        self.assertEqual(windows[0][0], date(2010, 1, 1))
        self.assertEqual(windows[-1][1], date(2026, 12, 28))

    def test_only_the_notice_document_path_on_boursobank_hosts_is_accepted(self):
        self.assertTrue(is_notice_document_link(NOTICE_HREF))
        for bad in (
            NOTICE_HREF.replace("https://", "http://"),
            NOTICE_HREF.replace("api.boursobank.com", "evil.example"),
            NOTICE_HREF.replace("transaction-notice-document.phtml", "other.phtml"),
            NOTICE_HREF.replace("type=AO", "type=PDF"),
            NOTICE_HREF + "#fragment",
        ):
            self.assertFalse(is_notice_document_link(bad), bad)


class FetchNoticesTest(unittest.IsolatedAsyncioTestCase):
    async def test_fetches_every_window_and_follows_the_pagination_redirect(self):
        requests = []
        empty = httpx.Response(200, text=EMPTY_DOCUMENTS_HTML)
        next_url = (
            "https://clients.boursobank.com/feature-redirect"
            "?featureId=customer.documents_list_more&params%5BcontinuationKey%5D=page-2"
        )
        first_page = httpx.Response(
            200,
            text=documents_page(
                [("Avis d'opérés (FONDS EXEMPLE - FR0000000000)", "10/03/2026", NOTICE_HREF)],
                next_url=next_url,
            ),
        )

        def handler(request):
            requests.append(request)
            if request.url.path == "/documents/bourse/":
                if request.url.params.get("FiltersTradingAccountDocumentsType[fromDate]") == history_windows(date(2026, 12, 27))[0][0].strftime("%d/%m/%Y"):
                    return first_page
                return empty
            if request.url.path == "/feature-redirect":
                return httpx.Response(
                    302, headers={"Location": "/documents/documents-suite/page-2"}
                )
            if request.url.path == "/documents/documents-suite/page-2":
                return httpx.Response(200, text=documents_page(
                    [("Avis d'opérés (AUTRE FONDS - FR0000000001)", "11/03/2026", NOTICE_HREF)]
                ))
            if request.url.path == "/services/api/files/transaction-notice-document.phtml":
                return httpx.Response(
                    200, content=NOTICE_PDF, headers={"content-type": "application/pdf"}
                )
            raise AssertionError(f"unexpected request: {request.url}")

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            notices = await _fetch_security_notices(client, "b" * 32, today=date(2026, 12, 27))

        self.assertEqual(len(notices), 2)
        self.assertTrue(all(item["txType"] == "BUY" for item in notices))
        # One request per window, none outside the 700-day bound.
        window_requests = [r for r in requests if r.url.path == "/documents/bourse/"]
        self.assertEqual(len(window_requests), len(history_windows(date(2026, 12, 27))))
        for request in window_requests:
            self.assertIn("FiltersTradingAccountDocumentsType[fromDate]", request.url.params)
        self.assertEqual(
            len([r for r in requests if r.url.path.endswith("transaction-notice-document.phtml")]),
            2,
        )

    async def test_an_unreadable_notice_document_fails_the_whole_history(self):
        def handler(request):
            if request.url.path == "/documents/bourse/":
                if request.url.params.get("FiltersTradingAccountDocumentsType[fromDate]") == history_windows(date(2026, 12, 27))[0][0].strftime("%d/%m/%Y"):
                    return httpx.Response(
                        200,
                        text=documents_page(
                            [("Avis d'opérés (FONDS EXEMPLE)", "10/03/2026", NOTICE_HREF)]
                        ),
                    )
                return httpx.Response(200, text=EMPTY_DOCUMENTS_HTML)
            if request.url.path == "/services/api/files/transaction-notice-document.phtml":
                return httpx.Response(200, content=b"<html>not a pdf</html>")
            raise AssertionError(f"unexpected request: {request.url}")

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            with self.assertRaisesRegex(Exception, "not a PDF"):
                await _fetch_security_notices(client, "b" * 32, today=date(2026, 12, 27))

    async def test_a_foreign_notice_link_is_refused_before_any_download(self):
        requests = []

        def handler(request):
            requests.append(request)
            if request.url.path == "/documents/bourse/":
                if request.url.params.get("FiltersTradingAccountDocumentsType[fromDate]") == history_windows(date(2026, 12, 27))[0][0].strftime("%d/%m/%Y"):
                    return httpx.Response(
                        200,
                        text=documents_page(
                            [("Avis d'opérés", "10/03/2026", "https://evil.example/notice.pdf")]
                        ),
                    )
                return httpx.Response(200, text=EMPTY_DOCUMENTS_HTML)
            raise AssertionError(f"unexpected request: {request.url}")

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            with self.assertRaisesRegex(Exception, "documents origin"):
                await _fetch_security_notices(client, "b" * 32, today=date(2026, 12, 27))
        self.assertFalse(any(r.url.host == "evil.example" for r in requests))


class NoticeCacheTest(unittest.IsolatedAsyncioTestCase):
    async def test_an_unchanged_notice_list_downloads_no_pdf_again(self):
        _NOTICE_CACHE.clear()
        today = date(2026, 12, 27)
        first_from = history_windows(today)[0][0].strftime("%d/%m/%Y")
        recent_from = (today - timedelta(days=699)).strftime("%d/%m/%Y")
        pdf_requests = []
        list_requests = []

        def handler(request):
            if request.url.path == "/documents/bourse/":
                list_requests.append(request)
                if request.url.params.get("FiltersTradingAccountDocumentsType[fromDate]") in {
                    first_from,
                    recent_from,
                }:
                    return httpx.Response(
                        200,
                        text=documents_page(
                            [("Avis d'opérés (FONDS EXEMPLE)", "10/03/2026", NOTICE_HREF)]
                        ),
                    )
                return httpx.Response(200, text=EMPTY_DOCUMENTS_HTML)
            if request.url.path == "/services/api/files/transaction-notice-document.phtml":
                pdf_requests.append(request)
                return httpx.Response(200, content=NOTICE_PDF)
            raise AssertionError(f"unexpected request: {request.url}")

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            first = await _fetch_security_notices(client, "c" * 32, today=today)
            first_list_count = len(list_requests)
            second = await _fetch_security_notices(
                client, "c" * 32, today=today, since=date(2026, 3, 3)
            )

        self.assertEqual(len(first), 1)
        self.assertEqual(first, second)
        self.assertEqual(len(pdf_requests), 1)
        self.assertEqual(first_list_count, len(history_windows(today)))
        self.assertEqual(len(list_requests) - first_list_count, 1)

    async def test_a_new_notice_downloads_only_the_new_document(self):
        _NOTICE_CACHE.clear()
        today = date(2026, 12, 27)
        first_from = history_windows(today)[0][0].strftime("%d/%m/%Y")
        recent_from = (date(2026, 3, 10) - timedelta(days=7)).strftime("%d/%m/%Y")
        pdf_requests = []
        rows = [("Avis d'opérés (FONDS EXEMPLE)", "10/03/2026", NOTICE_HREF)]

        def handler(request):
            if request.url.path == "/documents/bourse/":
                if request.url.params.get("FiltersTradingAccountDocumentsType[fromDate]") in {
                    first_from,
                    recent_from,
                }:
                    return httpx.Response(200, text=documents_page(rows))
                return httpx.Response(200, text=EMPTY_DOCUMENTS_HTML)
            if request.url.path == "/services/api/files/transaction-notice-document.phtml":
                pdf_requests.append(request)
                return httpx.Response(200, content=NOTICE_PDF)
            raise AssertionError(f"unexpected request: {request.url}")

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            await _fetch_security_notices(client, "d" * 32, today=today)
            rows.append(("Avis d'opérés (AUTRE FONDS)", "11/03/2026", NOTICE_HREF))
            notices = await _fetch_security_notices(client, "d" * 32, today=today)

        self.assertEqual(len(notices), 2)
        self.assertEqual(len(pdf_requests), 2)


class LifeInsuranceDocumentTest(TestCase):
    def test_a_payment_amendment_becomes_a_deposit(self):
        lines = [
            "O B J E T : Versement complémentaire",
            "Date d'effet: 15 mars 2019",
            "Montant brut versé: 1 000,00 Euros",
            "Montant net investi: 1 000,00 Euros",
        ]
        operation = parse_life_document_lines(lines)
        self.assertIsNotNone(operation)
        self.assertEqual(operation["date"], "2019-03-15")
        self.assertEqual(operation["amount"], Decimal("1000.00"))
        self.assertEqual(operation["txType"], "DEPOSIT")
        self.assertTrue(
            fingerprint_life_operations([operation])[0]["externalId"].startswith("av_")
        )

    def test_an_arbitrage_is_ignored(self):
        self.assertIsNone(
            parse_life_document_lines(
                ["O B J E T : Arbitrage", "Arbitrage d'un montant de 2 000,00 Euros"]
            )
        )

    def test_a_non_payment_life_document_is_skipped(self):
        self.assertIsNone(parse_life_document_lines(["O B J E T : Distribution de dividendes"]))

    def test_life_document_list_keeps_only_amendment_links(self):
        html = """<table data-documents-list><tbody>
        <tr class="table__line "><td><a title="Versement Libre (nouvelle fenêtre)"
        href="https://api.boursobank.com/services/api/files/lifeinsurance-document-amendment.phtml?operationId=1&amp;contractId=2">Versement Libre</a></td>
        <td class="documents__date">20/03/2019</td></tr>
        <tr class="table__line "><td><a title="Relevé" href="https://api.boursobank.com/services/api/files/lifeinsurance-document.phtml?docType=status">Relevé</a></td>
        <td class="documents__date">20/03/2019</td></tr>
        </tbody></table>"""
        rows, next_url = parse_life_document_list(html)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["title"], "Versement Libre")
        self.assertIsNone(next_url)
        self.assertTrue(is_life_amendment_link(rows[0]["href"]))
        self.assertFalse(is_life_amendment_link("https://evil.example/x"))
