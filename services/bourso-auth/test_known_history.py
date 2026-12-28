"""A sync asks BoursoBank only for what the backend does not hold yet."""

import unittest
from datetime import date
from unittest import mock

import httpx

import main

_TODAY = date(2026, 10, 15)
_LINK = "https://api.boursobank.com/services/api/files/transaction-notice-document.phtml?type=AO&amp;id="


def notice_list(*days):
    rows = "".join(
        f'<tr class="table__line "><td class="documents__name"><a href="{_LINK}{day}">Avis {day}</a></td>'
        f'<td class="documents__date">{day[8:]}/{day[5:7]}/{day[:4]}</td></tr>'
        for day in days
    )
    return f"<table data-documents-list><tbody>{rows}</tbody></table>"


class KnownHistoryTest(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        main._NOTICE_CACHE.clear()
        main._EMPTY_LIFE_WALKS.clear()

    async def test_only_notices_newer_than_the_stored_ones_are_downloaded(self):
        starts, downloads = [], []

        def handler(request):
            if request.url.path.endswith(".phtml"):
                downloads.append(request.url.params["id"])
                return httpx.Response(200, content=b"%PDF-1.3")
            starts.append(request.url.params["FiltersTradingAccountDocumentsType[fromDate]"])
            return httpx.Response(200, text=notice_list("2026-10-01", "2025-01-10"))

        notice = {"date": "2026-10-01", "description": "x", "amount": 1, "txType": "BUY"}
        with mock.patch.object(main, "parse_transaction_notice", return_value=notice):
            async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
                await main._fetch_security_notices(
                    client, "a1", today=_TODAY, since=date(2026, 9, 1)
                )
        self.assertEqual(downloads, ["2026-10-01"])
        # One window, as wide as those of a full read.
        self.assertEqual(starts, ["15/11/2024"])

    async def test_a_contract_without_payments_is_not_walked_back_again(self):
        asked = []

        def handler(request):
            asked.append(request.url.params["FiltersLifeInsuranceType[fromDate]"])
            return httpx.Response(200, text="<table data-documents-list></table>")

        async with httpx.AsyncClient(transport=httpx.MockTransport(handler)) as client:
            await main._fetch_life_operations(client, "a1", today=_TODAY)
            first = len(asked)
            await main._fetch_life_operations(client, "a1", today=_TODAY)
        self.assertGreater(first, 1)
        self.assertEqual(len(asked), first + 1)

    async def test_a_known_iban_is_not_read_again_and_movements_start_at_the_known_day(self):
        iban = mock.AsyncMock()
        operations = mock.AsyncMock(return_value=([], False))
        with mock.patch.object(main, "_fetch_iban", iban), mock.patch.object(
            main, "_fetch_operations", operations
        ):
            entry = {"type": "LIVRET_A", "iban": None}
            known = main.KnownAccount(transactionsSince=date(2026, 10, 1), hasIban=True)
            await main._read_history(None, entry, "/x", today=_TODAY, known=known)
        iban.assert_not_awaited()
        self.assertEqual(operations.await_args.kwargs["days"], 14)


if __name__ == "__main__":
    unittest.main()
