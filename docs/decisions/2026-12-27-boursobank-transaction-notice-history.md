# ADR: BoursoBank securities history from transaction notices

> Date: 2026-12-27
> Status: 🟡 Proposed — implemented with synthetic fixtures, live run pending

## Context

BoursoBank's PEA and compte-titres already sync balances and positions, but not
their transaction history: PSD2 does not cover securities accounts, the
`/mouvements` page only exists for cash accounts, and the older ADR
[2026-08-11 — BoursoBank via a browserless sidecar](./2026-08-11-boursobank-httpx-sidecar.md)
left securities transactions out of scope. The broker's documents page
`/documents/bourse/` lists one PDF **avis d'opérés** (or **avis d'opération
PEA**) per executed order, and the customer website can browse them by account
and date window.

Reconstructing the five-year history requires reading every notice without
truncating at a page cap, without guessing an operation the notice does not
state, and without replacing a correct stored ledger when one document cannot
be read.

## Decision

1. The BoursoBank sidecar — both the Python service and its native Rust port —
   queries `/documents/bourse/` per PEA/compte-titres account in non-overlapping
   700-day windows over the last five years (BoursoBank rejects searches wider
   than two years), filtering `documentsTypes[]` to `FAM_PEA` and `FAM_AO`.
2. Pagination follows only the expected `feature-redirect` →
   `/documents/documents-suite/<key>` flow on the same BoursoBank origin. A
   repeated continuation key, more than 160 pages or more than 500 notices is
   `TRANSACTIONS_INCOMPLETE`, never a silently truncated history.
3. Each notice PDF is parsed in the sidecar without a PDF dependency: the
   ToUnicode CMap of its text font decodes the CID text, and the parser requires
   the expected execution table and amount footer. It accepts only executed
   `ACHAT COMPTANT` / `VENTE COMPTANT` operations and validates quantity ×
   executed price against gross, gross ± fees against net, and the ISIN shape.
   Anything unexpected fails the account's notice history; balances and
   holdings still sync.
4. A notice becomes one signed securities transaction (`BUY` negative net,
   `SELL` positive net) with ISIN, quantity, executed price, fees, instrument
   label and operation label. Its identifier is a SHA-256 of the parsed fields
   plus an occurrence counter, never the rotating download URL token.
5. The backend validates the securities fields and amount sign, resolves the
   ISIN to the same ticker as the positions, reconciles the complete five-year history by
   identifier (or content for older rows) while preserving manual categories,
   and leaves stored history untouched on an empty response or a
   `transactionWarning`. Daily prices are backfilled before commit and the
   existing after-commit sweep replays the ledger into past snapshots.
6. The sidecar caches parsed notices in memory per account and list row
   (`date|title`), bounded to 64 accounts. After the first full five-year scan,
   it only re-reads from seven days before the latest cached notice to today,
   so an unchanged history costs one list request and no PDF download; a
   process restart scans and downloads once. No document content, account
   identifier or token is logged or stored. Tests use generated synthetic PDFs
   and HTML only.

## Alternatives considered

### Extend the `/mouvements` page to securities accounts
- **Rejected**: the page does not exist for a PEA or compte-titres; the
  documents list is the only source BoursoBank exposes for orders.

### Add a PDF crate or external extraction service
- **Rejected**: the notice layout is a small, deterministic text layer with one
  ToUnicode font. A small parser in each sidecar keeps the image and
  dependency surface unchanged and lets the fail-closed checks live next to the
  fields they validate.

### Import a partial history when one notice fails to parse
- **Rejected**: a partial trade ledger would offset every earlier reconstructed
  day and is worse than keeping the last complete window. The Sync tab
  receives a fixed warning and the balances/holdings still refresh.

### Trust the notice download identifier as the transaction identifier
- **Rejected**: the token in `transaction-notice-document.phtml?id=...` changes
  on every documents page response. A content fingerprint is stable across
  syncs.

## Consequences

- PEA and compte-titres accounts get their full available operation history,
  realized P&L and reconstructed balance history from the same notices.
- A BoursoBank layout change fails closed with `TRANSACTIONS_UNAVAILABLE` until
  the parser is updated; the live sale layout and any other operation kinds are
  not yet verified against a real account.
- Full notice reads download every PDF on each sync. They share the existing
  accounts history deadline, so an unusually large history can report
  `TRANSACTIONS_UNAVAILABLE` for that sync rather than lose balances.
- This ADR amends point 6 of the 2026-08-11 BoursoBank ADR for securities
  transaction notices only; loans remain out of scope.
