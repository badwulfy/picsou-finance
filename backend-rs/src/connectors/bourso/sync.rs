//! BoursoSyncService and BoursoAdapter: the sidecar calls, the stored credentials that let an
//! expired session log in again, the strict validation of a snapshot (all or nothing) and its
//! write over the member's accounts.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, LazyLock};
use std::time::Duration;

use crate::db::DbHandle;
use async_trait::async_trait;
use chrono::{DateTime, Days, Months, NaiveDate, TimeDelta, Utc};
use regex::Regex;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::AppState;
use crate::connectors::sidecar::pending::{Pending, PendingLogins};
use crate::connectors::sidecar::removals::SignIn;
use crate::connectors::sidecar::session;
use crate::connectors::sidecar::template::error;
use crate::connectors::sidecar::{
    AuthInitResponse, JobError, JobResult, SessionStatusResponse, SidecarClient, SidecarInitiate,
    SidecarSession, SidecarSessionState, SidecarSyncStatus, SyncError, SyncJob, SyncStrategy,
    SyncTemplate,
};
use crate::error::{AppError, AppResult};
use crate::ledger::accounts::{self, NewAccount};
use crate::ledger::categorize::{self, CategorizationContext};
use crate::ledger::model::{
    Account, AccountType, HoldingDraft, NewTransaction, Transaction, TransactionType,
};
use crate::ledger::prices::PriceNeeds;
use crate::ledger::providers::BOURSO as PROVIDER;
use crate::ledger::sidecar::{SidecarBank, SidecarErrorCode, SidecarTransaction, SourceSyncResult};
use crate::ledger::snapshots::NewSnapshot;
use crate::ledger::sync_values::{
    clean, error_code, limit, lines_close, money_close, sum_complete, weighted_average,
};
use crate::ledger::transactions::{self, StoredByContent};
use crate::ledger::valuation::{self, SnapshotContext};
use crate::ledger::{holdings, members, sidecar_import, snapshots};

const BANK: SidecarBank = SidecarBank::Bourso;
const EXTERNAL_ID_PREFIX: &str = "bourso_";
const PROVIDER_FAMILY: [&str; 3] = [PROVIDER, "Boursorama", "Boursorama Banque"];
const MAX_TICKER_LENGTH: usize = 30;
const AUTH_TIMEOUT: Duration = Duration::from_secs(45);
/// An app push waits on a human unlocking their phone; the sidecar caps that wait at 120 s.
const VALIDATION_TIMEOUT: Duration = Duration::from_secs(150);
/// One home fetch, one dashboard fetch, one trading call per securities account, then the
/// histories and their documents, which the sidecar cuts off after 150 s.
const ACCOUNTS_TIMEOUT: Duration = Duration::from_secs(180);
const MAX_SKIPPED: usize = 100;
/// How long the credentials typed at /initiate wait for the app push to be approved.
const PENDING_TTL: TimeDelta = TimeDelta::seconds(600);

/// Loans are out of scope.
const SUPPORTED_TYPES: [AccountType; 12] = [
    AccountType::Checking,
    AccountType::Savings,
    AccountType::Lep,
    AccountType::LivretA,
    AccountType::Ldds,
    AccountType::LivretJeune,
    AccountType::Pel,
    AccountType::Cel,
    AccountType::Pea,
    AccountType::CompteTitres,
    AccountType::AssuranceVie,
    AccountType::Per,
];

static ISIN: LazyLock<Regex> =
    LazyLock::new(|| Regex::new("^[A-Z]{2}[A-Z0-9]{10}$").expect("regex"));
static CURRENCY: LazyLock<Regex> = LazyLock::new(|| Regex::new("^[A-Z]{3}$").expect("regex"));
static IBAN_SHAPE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new("^[A-Z]{2}[0-9]{2}[A-Z0-9]{11,30}$").expect("regex"));

/// Logins waiting for their app push, scoped to the running application instance.
fn pending(state: &AppState) -> Arc<PendingLogins> {
    state
        .connectors
        .jobs
        .local::<PendingLogins>("bourso-logins")
}

/// The scheduled sweep of logins abandoned before their app push completes.
pub fn evict_expired_pending_logins(state: &AppState) -> usize {
    pending(state).evict_expired(state.clock.now())
}

/// One open position. currentPrice is in quoteCurrency; the other amounts are EUR.
#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Position {
    isin: Option<String>,
    symbol: Option<String>,
    label: Option<String>,
    quantity: Option<Decimal>,
    buying_price_eur: Option<Decimal>,
    current_price: Option<Decimal>,
    quote_currency: Option<String>,
    current_value_eur: Option<Decimal>,
    pnl_eur: Option<Decimal>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct AccountData {
    external_id: Option<String>,
    name: Option<String>,
    #[serde(rename = "type")]
    account_type: Option<AccountType>,
    balance_eur: Option<Decimal>,
    /// Securities accounts and life contracts only; a livret has no cash leg.
    cash_balance: Option<Decimal>,
    positions: Option<Vec<Option<Position>>>,
    #[serde(default)]
    snapshot_complete: bool,
    iban: Option<String>,
    transactions: Option<Vec<BoursoTransaction>>,
    /// Set when the sidecar could not read a history completely; the backend then leaves the
    /// stored ledger alone instead of replacing it with a partial one.
    transaction_warning: Option<String>,
    /// Line-valued accounts only: the rows the sidecar reconciled, euro-fund rows included.
    valuation_line_count: Option<i32>,
    /// Life contracts only: past days read from their situation statements.
    #[serde(default)]
    balance_history: Option<Vec<BalancePoint>>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct BalancePoint {
    date: Option<NaiveDate>,
    balance_eur: Option<Decimal>,
    /// Premiums still in the contract that day, when the statement prints them.
    invested_eur: Option<Decimal>,
}

/// One sidecar transaction, cash or securities. The securities-only fields are absent on cash
/// movements; the transaction-notice history fills them for a PEA or a securities account.
#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct BoursoTransaction {
    external_id: Option<String>,
    date: Option<NaiveDate>,
    description: Option<String>,
    amount: Option<Decimal>,
    counterparty: Option<String>,
    kind: Option<String>,
    currency: Option<String>,
    tx_type: Option<String>,
    isin: Option<String>,
    quantity: Option<Decimal>,
    unit_price: Option<Decimal>,
    fees: Option<Decimal>,
}

impl BoursoTransaction {
    fn into_sidecar(self) -> SidecarTransaction {
        SidecarTransaction {
            external_id: self.external_id,
            date: self.date,
            description: self.description,
            amount: self.amount,
            counterparty: self.counterparty,
            kind: self.kind,
            currency: self.currency,
        }
    }
}

/// The sidecar's /accounts answer. A sidecar older than #632 sends the bare account list.
#[derive(Deserialize)]
#[serde(untagged)]
enum AccountsAnswer {
    Listed {
        accounts: Vec<Option<AccountData>>,
        skipped: Option<Vec<Option<SkippedData>>>,
    },
    Legacy(Vec<Option<AccountData>>),
}

#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SkippedData {
    kind: Option<String>,
    reason: Option<String>,
    external_id: Option<String>,
}

#[derive(Default)]
struct Fetched {
    accounts: Vec<Option<AccountData>>,
    skipped: Vec<Option<SkippedData>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum SkippedKind {
    PerUnreadable,
    /// Any other investment account whose own page could not be read.
    AccountUnreadable,
    ThirdParty,
}

impl SkippedKind {
    /// One of the member's own accounts, which keeps its last synced values.
    fn is_unreadable(self) -> bool {
        matches!(self, Self::PerUnreadable | Self::AccountUnreadable)
    }
}

/// An account the dashboard lists that the last sync neither imported nor refreshed, as stored
/// on the session. Only an unreadable account carries its external id.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SkippedAccount {
    kind: SkippedKind,
    reason: String,
    external_id: Option<String>,
}

pub struct Snapshot {
    accounts: Vec<PreparedAccount>,
    skipped: Vec<SkippedAccount>,
}

pub struct PreparedAccount {
    history: Vec<(NaiveDate, Decimal, Decimal)>,
    /// The day the sidecar was asked to read the transactions from; None is a full read.
    read_since: Option<NaiveDate>,
    external_id: String,
    name: String,
    account_type: AccountType,
    balance_eur: Decimal,
    cash_balance: Option<Decimal>,
    /// None for a cash account: the snapshot derives it as for every balance-only connector.
    invested_amount_eur: Option<Decimal>,
    positions: Vec<PreparedPosition>,
    iban: Option<String>,
    transactions: Vec<SidecarTransaction>,
    securities_transactions: Vec<PreparedSecuritiesTransaction>,
}

#[derive(Debug, Clone)]
struct PreparedSecuritiesTransaction {
    external_id: String,
    date: NaiveDate,
    description: String,
    amount: Decimal,
    kind: Option<String>,
    tx_type: TransactionType,
    ticker: String,
    isin: String,
    quantity: Decimal,
    unit_price: Decimal,
    fees: Decimal,
}

#[derive(Debug, Clone)]
struct PreparedPosition {
    ticker: String,
    isin: Option<String>,
    name: String,
    quantity: Decimal,
    average_buy_in_eur: Option<Decimal>,
    current_price: Option<Decimal>,
    quote_currency: Option<String>,
    current_value_eur: Decimal,
    pnl_eur: Option<Decimal>,
}

/// A movement or document dated this long before the latest stored one is read again.
const OVERLAP_DAYS: u64 = 14;
/// A savings book whose stored movements reach this far back has had its five years imported.
const BACKFILLED_AFTER_DAYS: u64 = 400;

/// What is already stored of one account, so the sidecar asks BoursoBank for the rest only.
#[derive(Debug, Clone, Default, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KnownAccount {
    #[serde(skip_serializing_if = "Option::is_none")]
    transactions_since: Option<NaiveDate>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    has_iban: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    has_balance_history: bool,
}

/// By external id, for the member's accounts this connector wrote. An account or a history
/// left out is read in full.
async fn known_history(
    state: &AppState,
    member_id: i64,
) -> sqlx::Result<BTreeMap<String, KnownAccount>> {
    let mut known = BTreeMap::new();
    let today = state.clock.today();
    for account in accounts::find_all_by_member_and_provider(&state.db, member_id, PROVIDER).await?
    {
        let Some(external_id) = account.external_account_id.clone() else {
            continue;
        };
        // Only this connector's own rows say what it has read.
        let days: Vec<NaiveDate> =
            transactions::find_synced_by_account(&state.db, account.id, None)
                .await?
                .into_iter()
                .filter(|row| {
                    let starts = |id: &Option<String>, prefix: &str| {
                        id.as_deref().is_some_and(|id| id.starts_with(prefix))
                    };
                    match account.account_type {
                        AccountType::Pea | AccountType::CompteTitres => {
                            starts(&row.external_id, "nb_")
                        }
                        AccountType::AssuranceVie => {
                            starts(&row.external_id, "av_")
                                || starts(&row.external_transaction_id, "bourso:av_")
                        }
                        _ => starts(&row.external_transaction_id, "bourso:"),
                    }
                })
                .map(|row| row.date)
                .collect();
        // A savings book synced before the five-year import only holds a few months.
        let backfilled = match account.account_type {
            AccountType::Savings
            | AccountType::Lep
            | AccountType::LivretA
            | AccountType::Ldds
            | AccountType::LivretJeune
            | AccountType::Pel
            | AccountType::Cel => days.iter().min().is_some_and(|first| {
                today
                    .checked_sub_days(Days::new(BACKFILLED_AFTER_DAYS))
                    .is_some_and(|limit| *first <= limit)
            }),
            _ => true,
        };
        let transactions_since = days
            .iter()
            .max()
            .filter(|_| backfilled)
            .and_then(|last| last.checked_sub_days(Days::new(OVERLAP_DAYS)));
        // A contract's statements are read until a day before its first sync is stored.
        let has_balance_history = account.account_type == AccountType::AssuranceVie
            && snapshots::find_latest_on_or_before(
                &state.db,
                account.id,
                account.created_at.date_naive().pred_opt().unwrap_or(today),
                None,
            )
            .await?
            .is_some();
        known.insert(
            external_id,
            KnownAccount {
                transactions_since,
                has_iban: account.iban.is_some_and(|iban| !iban.trim().is_empty()),
                has_balance_history,
            },
        );
    }
    Ok(known)
}

fn client(state: &AppState) -> SidecarClient {
    SidecarClient::new(state, BANK, SidecarErrorCode::AuthAttemptExpired)
}

fn template() -> SyncTemplate<Strategy> {
    SyncTemplate::new(BANK, Strategy, false)
}

pub struct Strategy;

#[async_trait]
impl SyncStrategy for Strategy {
    type Prepared = Snapshot;

    async fn fetch(&self, state: &AppState, job: &SyncJob) -> JobResult<Snapshot> {
        let known = known_history(state, job.member_id).await?;
        let fetched = match job
            .read_snapshot(state, || fetch_accounts(state, &job.plain_state, &known))
            .await
        {
            Ok(fetched) => fetched,
            Err(JobError::Sync(e)) if code_of(&e) == SidecarErrorCode::SessionExpired => {
                reauthenticate_and_fetch(state, job, &known).await?
            }
            Err(e) => return Err(e),
        };
        let snapshot = prepare_accounts(state, fetched, &known).await?;
        if snapshot
            .accounts
            .iter()
            .any(|account| !account.securities_transactions.is_empty())
        {
            backfill_prices(state, &snapshot, job.member_id).await;
        }
        Ok(snapshot)
    }

    async fn commit(
        &self,
        state: &AppState,
        conn: &mut DbHandle<'_>,
        session: &mut SidecarSession,
        job: &SyncJob,
        prepared: &Snapshot,
        synced_at: DateTime<Utc>,
    ) -> JobResult<()> {
        if members::find_by_id(&mut *conn, job.member_id)
            .await?
            .is_none()
        {
            return Err(AppError::NotFound("Family member not found".to_owned()).into());
        }
        let knowledge_base = state.ledger.knowledge_base_on(&mut *conn).await?;
        let ctx = categorize::load_context_on(
            &mut *conn,
            knowledge_base,
            job.member_id,
            state.clock.now(),
        )
        .await?;
        for data in &prepared.accounts {
            upsert_account(state, conn, data, job.member_id, synced_at, &ctx).await?;
        }
        session.skipped_accounts = (!prepared.skipped.is_empty())
            .then(|| serde_json::to_string(&prepared.skipped).expect("skipped accounts serialize"));
        Ok(())
    }

    fn price_needs(&self, prepared: &Snapshot) -> PriceNeeds {
        let mut needs = PriceNeeds::default();
        for account in &prepared.accounts {
            needs.account(account.account_type, "EUR", None, [""; 0]);
            for p in &account.positions {
                needs.line(account.account_type, &p.ticker, p.isin.as_deref());
            }
            for transaction in &account.securities_transactions {
                needs.line(
                    account.account_type,
                    &transaction.ticker,
                    Some(&transaction.isin),
                );
            }
        }
        needs
    }

    fn describe(&self, prepared: &Snapshot) -> String {
        format!(
            "accounts={} skipped={}",
            prepared.accounts.len(),
            prepared.skipped.len()
        )
    }

    async fn on_failure(
        &self,
        _conn: &mut DbHandle<'_>,
        session: &mut SidecarSession,
        code: SidecarErrorCode,
    ) -> JobResult<()> {
        if code == SidecarErrorCode::InvalidCredentials {
            session.encrypted_credentials = None;
        }
        Ok(())
    }
}

fn code_of(error: &SyncError) -> SidecarErrorCode {
    error_code(error.code(), BANK, SidecarErrorCode::UpstreamUnavailable)
}

async fn sidecar_initiate(
    state: &AppState,
    customer_id: &str,
    password: &str,
) -> Result<SidecarInitiate, SyncError> {
    client(state)
        .post(
            "/initiate",
            &json!({ "customerId": customer_id, "password": password }),
            AUTH_TIMEOUT,
            "Could not initiate BoursoBank authentication",
            Some(SidecarErrorCode::InvalidCredentials),
        )
        .await
}

async fn fetch_accounts(
    state: &AppState,
    session_state: &str,
    known: &BTreeMap<String, KnownAccount>,
) -> Result<Fetched, SyncError> {
    let mut body = json!({ "sessionState": session_state });
    if !known.is_empty() {
        body["known"] = json!(known);
    }
    let client = client(state);
    let message = "Could not fetch BoursoBank accounts";
    let response = client
        .post_raw("/accounts", &body, ACCOUNTS_TIMEOUT)
        .await
        .map_err(|e| client.map_call_error(message, e))?;
    if !response.is_success() {
        return Err(client.map_status(message, &response, None));
    }
    Ok(match client.decode::<AccountsAnswer>(message, &response)? {
        Some(AccountsAnswer::Listed { accounts, skipped }) => Fetched {
            accounts,
            skipped: skipped.unwrap_or_default(),
        },
        Some(AccountsAnswer::Legacy(accounts)) => Fetched {
            accounts,
            skipped: Vec::new(),
        },
        None => Fetched::default(),
    })
}

pub async fn initiate_auth(
    state: &AppState,
    customer_id: &str,
    password: &str,
    member_id: i64,
) -> AppResult<AuthInitResponse> {
    let sign_in = template().sign_in(state, member_id);
    let result = sidecar_initiate(state, customer_id, password).await?;
    if !result.mfa_required {
        let session_state = result
            .session_state
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| {
                error(
                    SidecarErrorCode::InvalidData,
                    "BoursoBank did not return a session",
                )
            })?;
        store_session_and_queue(
            state,
            session_state,
            member_id,
            sign_in,
            Some((customer_id, password)),
        )
        .await?;
    } else if let Some(process_id) = &result.process_id {
        template().wait_for_code(state, member_id, Some(process_id), sign_in);
        let now = state.clock.now();
        let logins = pending(state);
        logins.evict_expired(now);
        logins.put(
            process_id.clone(),
            Pending {
                login: customer_id.to_owned(),
                password: password.to_owned(),
                site: None,
                expires_at: now + PENDING_TTL,
                member_id,
                generation: 0,
            },
        );
    }
    Ok(AuthInitResponse {
        process_id: result.process_id,
        mfa_required: result.mfa_required,
        mfa_type: result.mfa_type,
    })
}

pub async fn complete_auth(
    state: &AppState,
    process_id: &str,
    member_id: i64,
) -> AppResult<SessionStatusResponse> {
    let sign_in = template().resume_sign_in(state, member_id, process_id);
    // The sidecar forbids unknown fields but declares "code", so it carries an explicit null.
    let response: SidecarSessionState = client(state)
        .post(
            "/complete",
            &json!({ "processId": process_id, "code": null }),
            VALIDATION_TIMEOUT,
            "Could not complete BoursoBank authentication",
            Some(SidecarErrorCode::AppValidationTimeout),
        )
        .await?;
    let logins = pending(state);
    let credentials = logins.get(process_id);
    logins.remove(process_id);
    if credentials
        .as_ref()
        .is_some_and(|c| c.member_id != member_id)
    {
        return Err(error(
            SidecarErrorCode::AuthAttemptExpired,
            "BoursoBank authentication attempt expired",
        )
        .into());
    }
    let plain_state = response
        .session_state
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            error(
                SidecarErrorCode::InvalidData,
                "BoursoBank did not return a session",
            )
        })?;
    let now = state.clock.now();
    let valid = credentials.filter(|c| c.expires_at > now);
    store_session_and_queue(
        state,
        plain_state,
        member_id,
        sign_in,
        valid
            .as_ref()
            .map(|c| (c.login.as_str(), c.password.as_str())),
    )
    .await
}

pub async fn queue_sync(state: &AppState, member_id: i64) -> AppResult<SessionStatusResponse> {
    Ok(SessionStatusResponse::of(
        &template().queue(state, member_id, false).await?,
    ))
}

async fn store_session_and_queue(
    state: &AppState,
    plain_state: String,
    member_id: i64,
    sign_in: SignIn,
    credentials: Option<(&str, &str)>,
) -> AppResult<SessionStatusResponse> {
    let encrypted = credentials
        .map(|(customer_id, password)| {
            state
                .crypto
                .encrypt(&serialize_credentials(customer_id, password))
        })
        .transpose()?;
    let session = template()
        .replace_and_queue(state, member_id, sign_in, plain_state, false, |session| {
            session.encrypted_credentials = encrypted;
            Ok(())
        })
        .await?;
    Ok(SessionStatusResponse::of(&session))
}

/// One skipped account as the Sync tab shows it: an unreadable one is named from the member's own
/// account, never by its BoursoBank id.
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SkippedView {
    pub kind: SkippedKind,
    pub reason: String,
    pub account_name: Option<String>,
    pub last_synced_at: Option<DateTime<Utc>>,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct StatusResponse {
    #[serde(flatten)]
    pub session: SessionStatusResponse,
    pub skipped: Vec<SkippedView>,
}

/// The status with what the last successful sync skipped.
pub async fn get_status_with_skipped(
    state: &AppState,
    member_id: i64,
) -> AppResult<StatusResponse> {
    let Some(session) = template().find(state, member_id).await? else {
        return Ok(StatusResponse {
            session: SessionStatusResponse::inactive(),
            skipped: Vec::new(),
        });
    };
    let stored: Vec<SkippedAccount> = session
        .skipped_accounts
        .as_deref()
        .and_then(|json| serde_json::from_str(json).ok())
        .unwrap_or_default();
    let mut skipped = Vec::with_capacity(stored.len());
    for entry in stored {
        let account = match entry.external_id.as_deref() {
            Some(id) => accounts::find_by_external_id_and_member(&state.db, id, member_id).await?,
            None => None,
        };
        skipped.push(SkippedView {
            kind: entry.kind,
            reason: entry.reason,
            account_name: account.as_ref().map(|a| a.name.clone()),
            last_synced_at: account.and_then(|a| a.last_synced_at),
        });
    }
    Ok(StatusResponse {
        session: SessionStatusResponse::of(&session),
        skipped,
    })
}

/// Whether a stored session was there to delete. A pending login is dropped too but does not
/// count: it never became a connection.
pub async fn clear_session(state: &AppState, member_id: i64) -> AppResult<bool> {
    let removed = template().clear(state, member_id).await?;
    let logins = pending(state);
    for process_id in logins.member_process_ids(member_id) {
        logins.remove(&process_id);
    }
    Ok(removed)
}

pub async fn recover_interrupted_syncs(state: &AppState) -> sqlx::Result<u64> {
    template().recover_interrupted(state).await
}

/// The daily scheduler's entry (track T8).
pub async fn resync_reporting(state: &AppState, member_id: i64) -> SourceSyncResult {
    template().resync_reporting(state, member_id).await
}

fn serialize_credentials(customer_id: &str, password: &str) -> String {
    json!({ "customerId": customer_id, "password": password }).to_string()
}

struct Credentials {
    customer_id: String,
    password: String,
}

fn parse_credentials(value: &str) -> Option<Credentials> {
    let node: serde_json::Value = serde_json::from_str(value).ok()?;
    let text = |key: &str| match node.get(key) {
        None => String::new(),
        Some(serde_json::Value::String(s)) => s.clone(),
        Some(other) => other.to_string(),
    };
    let (customer_id, password) = (text("customerId"), text("password"));
    if customer_id.trim().is_empty() || password.trim().is_empty() {
        return None;
    }
    Some(Credentials {
        customer_id,
        password,
    })
}

fn expired(message: &str) -> SyncError {
    error(SidecarErrorCode::SessionExpired, message)
}

/// The stored session expired: logs in again with the stored credentials, once, and fetches with
/// the fresh session. A login that asks for the app push cannot run unattended.
async fn reauthenticate_and_fetch(
    state: &AppState,
    job: &SyncJob,
    known: &BTreeMap<String, KnownAccount>,
) -> JobResult<Fetched> {
    let current = {
        let mut tx = state.db.begin().await?;
        let found = session::find_by_id_for_update(&mut tx, job.session_id, job.member_id).await?;
        tx.commit().await?;
        found
    };
    let Some(encrypted) = current
        .filter(|s| s.active && s.sync_status == SidecarSyncStatus::Running)
        .and_then(|s| s.encrypted_credentials)
    else {
        return Err(expired("BoursoBank session expired").into());
    };
    let credentials = state
        .crypto
        .decrypt(&encrypted)
        .ok()
        .and_then(|plain| parse_credentials(&plain))
        .ok_or_else(|| expired("BoursoBank session expired"))?;
    let result =
        match sidecar_initiate(state, &credentials.customer_id, &credentials.password).await {
            Ok(result) => result,
            Err(e) => {
                if code_of(&e) == SidecarErrorCode::InvalidCredentials {
                    clear_stored_credentials(state, job).await?;
                }
                return Err(e.into());
            }
        };
    if result.mfa_required {
        return Err(expired("BoursoBank requires interactive validation").into());
    }
    let new_state = result
        .session_state
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            error(
                SidecarErrorCode::InvalidData,
                "BoursoBank returned no session",
            )
        })?;
    template().save_renewal(state, job, &new_state).await?;
    Ok(fetch_accounts(state, &new_state, known).await?)
}

async fn clear_stored_credentials(state: &AppState, job: &SyncJob) -> Result<(), JobError> {
    let mut tx = state.db.begin().await?;
    if let Some(mut current) =
        session::find_by_id_for_update(&mut tx, job.session_id, job.member_id).await?
    {
        current.encrypted_credentials = None;
        session::save(&mut tx, &current, state.clock.now()).await?;
    }
    tx.commit().await?;
    Ok(())
}

fn invalid(message: &str) -> SyncError {
    error(SidecarErrorCode::InvalidData, message)
}

fn incomplete(message: &str) -> SyncError {
    error(SidecarErrorCode::PortfolioIncomplete, message)
}

/// An assurance vie and a PER are read from a page that rounds each support line to the cent, so
/// they reconcile within a cent per line.
fn is_line_valued(account_type: AccountType) -> bool {
    matches!(account_type, AccountType::AssuranceVie | AccountType::Per)
}

/// A missing, incomplete, duplicate or unsupported account refuses the whole sync, and an
/// investment account must reconcile with its balance so a truncated position list never
/// overwrites a correct portfolio. A snapshot whose only account is an unreadable one is
/// complete: that account keeps its values. The sidecar refuses a dashboard without an own account, so
/// only third-party ones mean a misread.
async fn prepare_accounts(
    state: &AppState,
    fetched: Fetched,
    known: &BTreeMap<String, KnownAccount>,
) -> Result<Snapshot, SyncError> {
    let skipped = prepare_skipped(fetched.skipped)?;
    if fetched.accounts.is_empty() && !skipped.iter().any(|s| s.kind.is_unreadable()) {
        return Err(incomplete("BoursoBank returned no account"));
    }
    let mut external_ids = HashSet::new();
    let mut prepared = Vec::with_capacity(fetched.accounts.len());
    for account in fetched.accounts {
        let Some(account) = account.filter(|a| a.snapshot_complete) else {
            return Err(incomplete("BoursoBank returned an incomplete snapshot"));
        };
        let external_id = stable_external_id(account.external_id.as_deref())?;
        if !external_ids.insert(external_id.clone()) {
            return Err(invalid("BoursoBank returned duplicate accounts"));
        }
        let Some(account_type) = account.account_type.filter(|t| SUPPORTED_TYPES.contains(t))
        else {
            return Err(invalid("BoursoBank returned an unsupported account type"));
        };
        let (Some(balance_eur), Some(raw_positions)) = (account.balance_eur, account.positions)
        else {
            return Err(invalid("BoursoBank returned incomplete account values"));
        };
        let holds_positions = account_type.is_investment();
        if !holds_positions && !raw_positions.is_empty() {
            return Err(invalid("BoursoBank reported positions on a cash account"));
        }
        let raw_count = raw_positions.len();
        let positions = prepare_positions(state, raw_positions).await?;
        let (cash_balance, invested_amount_eur) = if holds_positions {
            let Some(cash_balance) = account.cash_balance else {
                return Err(invalid(
                    "BoursoBank returned no cash balance for a securities account",
                ));
            };
            // Re-run the sidecar's reconciliation rather than trust it.
            let position_value: Decimal = positions.iter().map(|p| p.current_value_eur).sum();
            let expected = balance_eur - cash_balance;
            let reconciled = if is_line_valued(account_type) {
                let lines = account
                    .valuation_line_count
                    .filter(|&lines| usize::try_from(lines).is_ok_and(|l| l >= raw_count))
                    .ok_or_else(|| {
                        invalid("BoursoBank returned no valid line count for a line-valued account")
                    })?;
                lines_close(position_value, expected, lines)
            } else {
                money_close(position_value, expected)
            };
            if !reconciled {
                return Err(incomplete("BoursoBank returned an incomplete portfolio"));
            }
            let invested = invested_amount(balance_eur, cash_balance, &positions);
            (Some(cash_balance), Some(invested))
        } else {
            // A livret has one number and no cash leg; 0 would report a phantom cash balance.
            (None, None)
        };
        let is_securities = matches!(account_type, AccountType::Pea | AccountType::CompteTitres);
        let raw_transactions = account.transactions.unwrap_or_default();
        let (transactions, securities_transactions) = if is_securities {
            if let Some(warning) = account.transaction_warning.as_deref() {
                if !raw_transactions.is_empty() {
                    return Err(invalid(
                        "BoursoBank returned transactions with an incomplete history warning",
                    ));
                }
                tracing::warn!(
                    "BoursoBank securities history: stored ledger left unchanged (warning={warning})"
                );
                (Vec::new(), Vec::new())
            } else {
                let by_isin: HashMap<String, String> = positions
                    .iter()
                    .filter_map(|position| {
                        position
                            .isin
                            .clone()
                            .map(|isin| (isin, position.ticker.clone()))
                    })
                    .collect();
                let mut seen = HashSet::new();
                let mut prepared_transactions = Vec::with_capacity(raw_transactions.len());
                for raw in raw_transactions {
                    let transaction = prepare_security_transaction(state, raw, &by_isin).await?;
                    if !seen.insert(transaction.external_id.clone()) {
                        return Err(invalid(
                            "BoursoBank returned duplicate securities transaction identifiers",
                        ));
                    }
                    prepared_transactions.push(transaction);
                }
                (Vec::new(), prepared_transactions)
            }
        } else {
            (
                raw_transactions
                    .into_iter()
                    .map(BoursoTransaction::into_sidecar)
                    .collect(),
                Vec::new(),
            )
        };
        let history = prepare_history(account_type, account.balance_history.unwrap_or_default())?;
        prepared.push(PreparedAccount {
            history,
            read_since: known
                .get(&external_id)
                .and_then(|account| account.transactions_since),
            external_id,
            name: limit(account.name.as_deref(), 100, "BoursoBank account"),
            account_type,
            balance_eur,
            cash_balance,
            invested_amount_eur,
            positions,
            iban: account.iban,
            transactions,
            securities_transactions,
        });
    }
    Ok(Snapshot {
        accounts: prepared,
        skipped,
    })
}

/// A past day's (date, balance, invested amount). Without a cost the statement does not print,
/// the day shows the balance as its cost: no gain it cannot prove.
fn prepare_history(
    account_type: AccountType,
    points: Vec<BalancePoint>,
) -> Result<Vec<(NaiveDate, Decimal, Decimal)>, SyncError> {
    let refused = || invalid("BoursoBank returned an invalid balance history");
    if !points.is_empty() && account_type != AccountType::AssuranceVie {
        return Err(refused());
    }
    let mut days = HashSet::new();
    points
        .into_iter()
        .map(|point| {
            let (Some(date), Some(balance)) = (point.date, point.balance_eur) else {
                return Err(refused());
            };
            let invested = point.invested_eur.unwrap_or(balance);
            if !days.insert(date) || balance.is_sign_negative() || invested.is_sign_negative() {
                return Err(refused());
            }
            Ok((date, balance, invested))
        })
        .collect()
}

fn prepare_skipped(raw: Vec<Option<SkippedData>>) -> Result<Vec<SkippedAccount>, SyncError> {
    let refused = || invalid("BoursoBank returned an invalid skipped account list");
    if raw.len() > MAX_SKIPPED {
        return Err(refused());
    }
    raw.into_iter()
        .map(|entry| {
            let entry = entry.ok_or_else(refused)?;
            let kind = match entry.kind.as_deref() {
                Some("PER_UNREADABLE") => SkippedKind::PerUnreadable,
                Some("ACCOUNT_UNREADABLE") => SkippedKind::AccountUnreadable,
                Some("THIRD_PARTY") => SkippedKind::ThirdParty,
                _ => return Err(refused()),
            };
            let external_id = if kind.is_unreadable() {
                Some(stable_external_id(entry.external_id.as_deref())?)
            } else {
                None
            };
            Ok(SkippedAccount {
                kind,
                reason: reason_code(entry.reason.as_deref()),
                external_id,
            })
        })
        .collect()
}

/// A short upper-case code as sent, anything else "?": the reason is shown, never trusted.
fn reason_code(raw: Option<&str>) -> String {
    raw.filter(|code| {
        (1..=32).contains(&code.len()) && code.bytes().all(|b| b.is_ascii_uppercase() || b == b'_')
    })
    .unwrap_or("?")
    .to_owned()
}

async fn prepare_positions(
    state: &AppState,
    raw: Vec<Option<Position>>,
) -> Result<Vec<PreparedPosition>, SyncError> {
    let mut positions: Vec<PreparedPosition> = Vec::new();
    let mut isin_by_ticker: BTreeMap<String, String> = BTreeMap::new();
    for position in raw {
        let Some((position, quantity, current_value_eur)) = position.and_then(|p| {
            let (quantity, value) = (p.quantity?, p.current_value_eur?);
            Some((p, quantity, value))
        }) else {
            return Err(invalid("BoursoBank returned an incomplete position"));
        };
        if quantity.is_zero() {
            continue;
        }
        let currency = normalize_currency(position.quote_currency.as_deref())?;
        if position.current_price.is_some() && currency.is_none() {
            return Err(invalid("BoursoBank returned a quote without its currency"));
        }
        let isin = normalize_isin(position.isin.as_deref())?;
        let ticker = resolve_ticker(state, &position, isin.as_deref()).await?;
        let existing = positions.iter().position(|p| p.ticker == ticker);
        // Only lines carrying the same ISIN may merge: two share classes OpenFIGI gives one
        // symbol would otherwise become one holding filed under a single ISIN.
        if existing.is_some()
            && isin
                .as_ref()
                .is_none_or(|isin| isin_by_ticker.get(&ticker) != Some(isin))
        {
            return Err(invalid(
                "BoursoBank returned two instruments under one ticker",
            ));
        }
        if let Some(isin) = &isin {
            isin_by_ticker.insert(ticker.clone(), isin.clone());
        }
        let resolved = PreparedPosition {
            name: limit(position.label.as_deref(), 100, &ticker),
            ticker,
            isin: crate::ledger::model::normalize_isin(isin.as_deref()),
            quantity,
            average_buy_in_eur: position.buying_price_eur,
            current_price: position.current_price,
            quote_currency: currency,
            current_value_eur,
            pnl_eur: position.pnl_eur,
        };
        match existing {
            Some(index) => positions[index] = merge_positions(&positions[index], resolved)?,
            None => positions.push(resolved),
        }
    }
    state
        .connectors
        .seams
        .security_identities
        .record(&isin_by_ticker, state.clock.now())
        .await;
    positions.retain(|p| !p.quantity.is_zero());
    Ok(positions)
}

/// The trading board exposes BoursoBank's own symbol; a position without a resolvable ISIN keeps
/// it, and is then valued by BoursoBank rather than read as zero.
async fn resolve_ticker(
    state: &AppState,
    position: &Position,
    isin: Option<&str>,
) -> Result<String, SyncError> {
    let mut ticker = clean(position.symbol.as_deref());
    if let Some(isin) = isin {
        let resolved = state.connectors.seams.isin.resolve(isin).await;
        if !resolved.ticker.trim().is_empty() {
            ticker = Some(resolved.ticker.trim().to_owned());
        }
    }
    let too_long = |t: &Option<String>| {
        t.as_ref()
            .is_none_or(|t| t.encode_utf16().count() > MAX_TICKER_LENGTH)
    };
    if too_long(&ticker)
        && let Some(isin) = isin.filter(|i| i.len() <= MAX_TICKER_LENGTH)
    {
        ticker = Some(isin.to_owned());
    }
    match ticker {
        Some(ticker) if !too_long(&Some(ticker.clone())) => Ok(ticker),
        _ => Err(invalid(
            "BoursoBank returned an invalid instrument identifier",
        )),
    }
}

async fn prepare_security_transaction(
    state: &AppState,
    raw: BoursoTransaction,
    by_isin: &HashMap<String, String>,
) -> Result<PreparedSecuritiesTransaction, SyncError> {
    let external_id = clean(raw.external_id.as_deref())
        .filter(|id| id.encode_utf16().count() <= 100)
        .ok_or_else(|| invalid("BoursoBank returned an invalid securities transaction id"))?;
    let tx_type = match clean(raw.tx_type.as_deref()).as_deref() {
        Some("BUY") => TransactionType::Buy,
        Some("SELL") => TransactionType::Sell,
        _ => {
            return Err(invalid(
                "BoursoBank returned an unknown securities transaction type",
            ));
        }
    };
    let date = raw
        .date
        .ok_or_else(|| invalid("BoursoBank returned a securities transaction without a date"))?;
    let description = clean(raw.description.as_deref())
        .ok_or_else(|| invalid("BoursoBank returned a securities transaction without a label"))?;
    let description: String = description.chars().take(255).collect();
    let amount = raw
        .amount
        .ok_or_else(|| invalid("BoursoBank returned a securities transaction without an amount"))?;
    if (tx_type == TransactionType::Buy && amount >= Decimal::ZERO)
        || (tx_type == TransactionType::Sell && amount <= Decimal::ZERO)
    {
        return Err(invalid(
            "BoursoBank returned a securities transaction with an unexpected sign",
        ));
    }
    let isin = normalize_isin(raw.isin.as_deref())?
        .ok_or_else(|| invalid("BoursoBank returned a securities transaction without an ISIN"))?;
    let quantity = raw
        .quantity
        .filter(|quantity| *quantity > Decimal::ZERO)
        .ok_or_else(|| invalid("BoursoBank returned an invalid securities quantity"))?;
    let unit_price = raw
        .unit_price
        .filter(|price| *price > Decimal::ZERO)
        .ok_or_else(|| invalid("BoursoBank returned an invalid securities unit price"))?;
    let fees = raw
        .fees
        .filter(|fees| *fees >= Decimal::ZERO)
        .ok_or_else(|| invalid("BoursoBank returned invalid securities fees"))?;
    if let Some(currency) = clean(raw.currency.as_deref())
        && !currency.eq_ignore_ascii_case("EUR")
    {
        return Err(invalid(
            "BoursoBank returned a securities transaction in a foreign currency",
        ));
    }
    let ticker = match by_isin.get(&isin) {
        Some(ticker) => ticker.clone(),
        None => ticker_of(state, &isin).await?,
    };
    let kind = clean(raw.kind.as_deref()).map(|kind| kind.chars().take(100).collect());
    Ok(PreparedSecuritiesTransaction {
        external_id,
        date,
        description,
        amount,
        kind,
        tx_type,
        ticker,
        isin,
        quantity,
        unit_price,
        fees,
    })
}

/// The ticker a trade is filed under: the position's own ticker when the account still holds the
/// ISIN, else the ISIN resolver's answer, else the ISIN itself.
async fn ticker_of(state: &AppState, isin: &str) -> Result<String, SyncError> {
    let resolved = state.connectors.seams.isin.resolve(isin).await;
    let candidate = if resolved.ticker.trim().is_empty() {
        isin.to_owned()
    } else {
        resolved.ticker.trim().to_owned()
    };
    let ticker = if candidate.encode_utf16().count() > MAX_TICKER_LENGTH {
        isin.to_owned()
    } else {
        candidate
    };
    if ticker.is_empty() || ticker.encode_utf16().count() > MAX_TICKER_LENGTH {
        return Err(invalid(
            "BoursoBank returned an invalid instrument identifier",
        ));
    }
    Ok(ticker)
}

fn normalize_isin(raw: Option<&str>) -> Result<Option<String>, SyncError> {
    let Some(isin) = clean(raw) else {
        return Ok(None);
    };
    let isin = isin.to_uppercase();
    if !ISIN.is_match(&isin) {
        return Err(invalid("BoursoBank returned an invalid ISIN"));
    }
    Ok(Some(isin))
}

fn normalize_currency(raw: Option<&str>) -> Result<Option<String>, SyncError> {
    let Some(currency) = clean(raw) else {
        return Ok(None);
    };
    let currency = currency.to_uppercase();
    if !CURRENCY.is_match(&currency) {
        return Err(invalid("BoursoBank returned an invalid quote currency"));
    }
    Ok(Some(currency))
}

/// Not HoldingDedup.vwapMerge: that one drops the provider valuation an unpriceable holding needs.
fn merge_positions(
    left: &PreparedPosition,
    right: PreparedPosition,
) -> Result<PreparedPosition, SyncError> {
    if left.quote_currency != right.quote_currency {
        return Err(invalid("BoursoBank returned conflicting quote currencies"));
    }
    let quantity = left.quantity + right.quantity;
    Ok(PreparedPosition {
        ticker: left.ticker.clone(),
        isin: left.isin.clone().or(right.isin),
        name: right.name,
        quantity,
        average_buy_in_eur: weighted_average(
            left.average_buy_in_eur,
            left.quantity,
            right.average_buy_in_eur,
            right.quantity,
            quantity,
        ),
        current_price: weighted_average(
            left.current_price,
            left.quantity,
            right.current_price,
            right.quantity,
            quantity,
        ),
        quote_currency: left.quote_currency.clone(),
        current_value_eur: left.current_value_eur + right.current_value_eur,
        pnl_eur: sum_complete(left.pnl_eur, right.pnl_eur),
    })
}

/// Cash plus each line's cost basis; the balance itself as soon as one line has none, because a
/// partial basis next to a full valuation reports a gain the size of the missing lines.
fn invested_amount(
    balance_eur: Decimal,
    cash_balance: Decimal,
    positions: &[PreparedPosition],
) -> Decimal {
    let mut invested = cash_balance;
    for position in positions {
        let cost_basis = match (position.average_buy_in_eur, position.pnl_eur) {
            (Some(average), _) => average * position.quantity,
            (None, Some(pnl)) => position.current_value_eur - pnl,
            (None, None) => return balance_eur,
        };
        invested += cost_basis;
    }
    invested
}

/// Daily prices for every instrument the import holds or traded, so the post-commit replay has
/// something to value its days with. Each instrument is asked from its own first operation,
/// outside any transaction and never fatal.
async fn backfill_prices(state: &AppState, snapshot: &Snapshot, member_id: i64) {
    let year_ago = {
        let today = state.clock.today();
        today.checked_sub_months(Months::new(12)).unwrap_or(today)
    };
    let mut first: BTreeMap<String, NaiveDate> = BTreeMap::new();
    let mut conn = state.db.pool_handle();
    for account in &snapshot.accounts {
        let mut own: BTreeMap<String, NaiveDate> = BTreeMap::new();
        for transaction in &account.securities_transactions {
            note_first_day(&mut own, &transaction.ticker, transaction.date);
        }
        if matches!(
            account.account_type,
            AccountType::Pea | AccountType::CompteTitres
        ) {
            match stored_operations(&mut conn, &account.external_id, member_id).await {
                Ok(stored) => {
                    for (ticker, day) in stored {
                        note_first_day(&mut own, &ticker, day);
                    }
                }
                Err(e) => tracing::warn!(
                    "BoursoBank: stored operations not read for the price backfill: {e}"
                ),
            }
        }
        let opened = own.values().min().copied().unwrap_or(year_ago);
        for position in &account.positions {
            let day = own
                .get(&position.ticker.trim().to_uppercase())
                .copied()
                .unwrap_or(opened);
            note_first_day(&mut own, &position.ticker, day);
        }
        for (key, day) in own {
            note_first_day(&mut first, &key, day);
        }
    }
    match crate::accounts::price_alias::aliases_of(&mut conn, member_id).await {
        Ok(aliases) => {
            let followed: Vec<(String, NaiveDate)> = first
                .iter()
                .filter_map(|(ticker, day)| {
                    aliases.get(ticker).map(|target| (target.clone(), *day))
                })
                .collect();
            for (target, day) in followed {
                note_first_day(&mut first, &target, day);
            }
        }
        Err(e) => tracing::warn!("BoursoBank price aliases unavailable for the backfill: {e}"),
    }
    let mut by_start: BTreeMap<NaiveDate, BTreeSet<String>> = BTreeMap::new();
    for (ticker, day) in first {
        by_start.entry(day).or_default().insert(ticker);
    }
    for (from, tickers) in by_start {
        match state
            .connectors
            .seams
            .price_backfill
            .backfill(&tickers, from)
            .await
        {
            Ok(saved) => tracing::info!(
                "BoursoBank backfilled {saved} price(s) for {} instrument(s)",
                tickers.len()
            ),
            Err(e) => tracing::warn!(
                "BoursoBank price backfill failed; the reconstructed history will be shorter: {e}"
            ),
        }
    }
}

async fn stored_operations(
    conn: &mut DbHandle<'_>,
    external_id: &str,
    member_id: i64,
) -> sqlx::Result<Vec<(String, NaiveDate)>> {
    let Some(account) =
        accounts::find_by_external_id_and_member(&mut *conn, external_id, member_id).await?
    else {
        return Ok(Vec::new());
    };
    Ok(
        transactions::find_synced_by_account(&mut *conn, account.id, None)
            .await?
            .into_iter()
            .filter_map(|row| row.ticker.map(|ticker| (ticker, row.date)))
            .collect(),
    )
}

fn note_first_day(first: &mut BTreeMap<String, NaiveDate>, ticker: &str, day: NaiveDate) {
    let ticker = ticker.trim().to_uppercase();
    if ticker.is_empty() {
        return;
    }
    first
        .entry(ticker)
        .and_modify(|first| *first = (*first).min(day))
        .or_insert(day);
}

enum SecuritiesUpsert {
    Update(Box<Transaction>),
    Insert(Box<NewTransaction>),
}

fn securities_upsert(
    account: &Account,
    stored: Option<Transaction>,
    tx: &PreparedSecuritiesTransaction,
) -> SecuritiesUpsert {
    let stored_key = format!("bourso:{}", tx.external_id);
    let name = limit(Some(&tx.description), 100, &tx.ticker);
    match stored {
        None => {
            let mut row =
                NewTransaction::new(account.id, tx.date, tx.description.clone(), tx.amount);
            row.external_id = Some(tx.external_id.clone());
            row.external_transaction_id = Some(stored_key);
            row.kind = tx.kind.clone();
            row.tx_type = Some(tx.tx_type);
            row.ticker = Some(tx.ticker.clone());
            row.name = Some(name);
            row.quantity = Some(tx.quantity);
            row.price_per_unit = Some(tx.unit_price);
            row.fees = Some(tx.fees);
            row.native_currency = "EUR".to_owned();
            row.budget_neutral = true;
            SecuritiesUpsert::Insert(Box::new(row))
        }
        Some(mut row) => {
            row.external_id = Some(tx.external_id.clone());
            row.external_transaction_id = Some(stored_key);
            row.date = tx.date;
            row.description = tx.description.clone();
            row.amount = tx.amount;
            row.kind = tx.kind.clone();
            row.tx_type = Some(tx.tx_type);
            row.ticker = Some(tx.ticker.clone());
            row.name = Some(name);
            row.quantity = Some(tx.quantity);
            row.price_per_unit = Some(tx.unit_price);
            row.fees = Some(tx.fees);
            row.native_currency = "EUR".to_owned();
            row.budget_neutral = true;
            SecuritiesUpsert::Update(Box::new(row))
        }
    }
}

/// Reconciles a securities account's complete notice history: rows are matched by their stable
/// notice identifier (or by content when an older row had another identifier), updated in place
/// so a member's category survives, and rows the provider no longer reports are removed.
async fn sync_securities_transactions(
    conn: &mut DbHandle<'_>,
    account: &Account,
    rows: &[PreparedSecuritiesTransaction],
    read_since: Option<NaiveDate>,
    today: NaiveDate,
    now: DateTime<Utc>,
) -> JobResult<()> {
    if rows.is_empty() {
        return Ok(());
    }
    let from = rows
        .iter()
        .map(|transaction| transaction.date)
        .min()
        .unwrap_or(today);
    // A partial read says nothing about the days it did not ask for.
    let from = read_since.map_or(from, |since| from.max(since));
    let mut order: Vec<&str> = Vec::new();
    let mut reported: HashMap<&str, &PreparedSecuritiesTransaction> = HashMap::new();
    for tx in rows {
        let id = tx.external_id.as_str();
        if reported.insert(id, tx).is_none() {
            order.push(id);
        }
    }
    let stored = transactions::find_synced_by_account(&mut *conn, account.id, None).await?;
    let mut stored_by_id: HashMap<String, Transaction> = HashMap::new();
    let mut obsolete_rows = Vec::new();
    for row in stored {
        if let Some(id) = row.external_id.clone()
            && reported.contains_key(id.as_str())
        {
            stored_by_id.insert(id, row);
            continue;
        }
        // A row older than the window this sync covered is not gone: it only fell
        // out of the five-year notice horizon, so it is kept.
        if row.date >= from && row.date <= today {
            obsolete_rows.push(row);
        }
    }
    let mut obsolete = StoredByContent::of(obsolete_rows);
    let mut upserts = Vec::with_capacity(order.len());
    for id in order {
        let tx = reported[id];
        let stored = stored_by_id
            .remove(id)
            .or_else(|| obsolete.take(tx.date, tx.amount, &tx.description));
        upserts.push(securities_upsert(account, stored, tx));
    }
    let leftover = obsolete.left();
    let removed = leftover.len();
    for row in leftover {
        transactions::delete(&mut *conn, row.id).await?;
    }
    let mut inserted = 0usize;
    let mut updated = 0usize;
    for upsert in upserts {
        match upsert {
            SecuritiesUpsert::Update(row) => {
                let read_category = row.category_id;
                transactions::update_synced(&mut *conn, &row, read_category).await?;
                updated += 1;
            }
            SecuritiesUpsert::Insert(row) => {
                transactions::insert(&mut *conn, &row, now).await?;
                inserted += 1;
            }
        }
    }
    tracing::info!(
        "BoursoBank securities history: {inserted} inserted, {updated} updated, {removed} removed transaction(s) on account {}",
        account.id
    );
    Ok(())
}

/// An IBAN of a valid shape whose mod-97 checksum holds.
fn is_verified_iban(iban: Option<&str>) -> bool {
    let Some(iban) = iban else {
        return false;
    };
    let normalized: String = iban
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>()
        .to_uppercase();
    if !IBAN_SHAPE.is_match(&normalized) {
        return false;
    }
    let rearranged = format!("{}{}", &normalized[4..], &normalized[..4]);
    let mut remainder: u32 = 0;
    for c in rearranged.bytes() {
        remainder = if c.is_ascii_digit() {
            (remainder * 10 + u32::from(c - b'0')) % 97
        } else {
            (remainder * 100 + u32::from(c - b'A') + 10) % 97
        };
    }
    remainder == 1
}

fn color_for(account_type: AccountType) -> &'static str {
    match account_type {
        AccountType::Pea => "#10b981",
        AccountType::CompteTitres => "#3b82f6",
        AccountType::AssuranceVie | AccountType::Per => "#8b5cf6",
        AccountType::Savings
        | AccountType::Lep
        | AccountType::LivretA
        | AccountType::Ldds
        | AccountType::LivretJeune
        | AccountType::Pel
        | AccountType::Cel => "#f59e0b",
        _ => "#ec4899",
    }
}

/// The account found by external id, else (with a verified IBAN) the member's account of the
/// BoursoBank family with that IBAN, so a legacy or Enable Banking connection is taken over.
/// None when the member deleted it.
async fn find_target(
    conn: &mut DbHandle<'_>,
    data: &PreparedAccount,
    member_id: i64,
) -> sqlx::Result<Option<Option<Account>>> {
    let verified = is_verified_iban(data.iban.as_deref());
    let mut existing =
        accounts::find_by_external_id_and_member(&mut *conn, &data.external_id, member_id).await?;
    // A deleted external id is the member dropping this connector's copy, not a takeover of
    // another connection's row with the same IBAN: Enable Banking follows the same rule.
    if existing.is_none()
        && verified
        && let Some(iban) = data.iban.as_deref()
        && !accounts::exists_soft_deleted_by_external_id(&mut *conn, &data.external_id, member_id)
            .await?
    {
        existing = accounts::find_first_by_iban_member_and_providers(
            &mut *conn,
            iban,
            member_id,
            &PROVIDER_FAMILY,
        )
        .await?
        .filter(|account| !account.is_kept_by_hand());
    }
    if existing.is_some() {
        return Ok(Some(existing));
    }
    let deleted =
        accounts::exists_soft_deleted_by_external_id(&mut *conn, &data.external_id, member_id)
            .await?
            || match data.iban.as_deref().filter(|_| verified) {
                Some(iban) => {
                    accounts::exists_soft_deleted_by_iban(
                        &mut *conn,
                        iban,
                        member_id,
                        None,
                        Some(&PROVIDER_FAMILY),
                    )
                    .await?
                }
                None => false,
            };
    Ok(if deleted { None } else { Some(None) })
}

async fn upsert_account(
    state: &AppState,
    conn: &mut DbHandle<'_>,
    data: &PreparedAccount,
    member_id: i64,
    synced_at: DateTime<Utc>,
    ctx: &CategorizationContext,
) -> JobResult<()> {
    let Some(existing) = find_target(conn, data, member_id).await? else {
        tracing::info!("BoursoBank skipped a soft-deleted account (member={member_id})");
        return Ok(());
    };
    let now = state.clock.now();
    let today = state.clock.today();
    let iban = data.iban.clone().filter(|i| !i.trim().is_empty());
    let account = match existing {
        Some(account) if accounts::kept_by_hand(&account, PROVIDER) => return Ok(()),
        Some(mut account) => {
            account.name = data.name.clone();
            account.account_type = data.account_type;
            account.provider = Some(PROVIDER.to_owned());
            account.currency = "EUR".to_owned();
            account.is_manual = false;
            account.external_account_id = Some(data.external_id.clone());
            if iban.is_some() {
                account.iban = iban;
            }
            account.current_balance = data.balance_eur;
            account.cash_balance = data.cash_balance;
            account.last_synced_at = Some(synced_at);
            accounts::update(&mut *conn, &account, now).await?
        }
        None => {
            let mut draft = NewAccount::new(member_id, data.name.clone(), data.account_type);
            draft.external_account_id = Some(data.external_id.clone());
            draft.provider = Some(PROVIDER.to_owned());
            draft.is_manual = false;
            draft.color = color_for(data.account_type).to_owned();
            draft.iban = iban;
            draft.current_balance = data.balance_eur;
            draft.cash_balance = data.cash_balance;
            draft.last_synced_at = Some(synced_at);
            accounts::insert(&mut *conn, &draft, now).await?
        }
    };
    sidecar_import::import(
        &mut *conn,
        &account,
        &data.transactions,
        ctx,
        sidecar_import::SidecarProvider::Bourso,
        now,
    )
    .await?;
    sync_securities_transactions(
        &mut *conn,
        &account,
        &data.securities_transactions,
        data.read_since,
        today,
        now,
    )
    .await?;
    let drafts: Vec<HoldingDraft> = data
        .positions
        .iter()
        .map(|p| HoldingDraft {
            ticker: p.ticker.clone(),
            isin: p.isin.clone(),
            name: Some(p.name.clone()),
            quantity: p.quantity,
            average_buy_in: p.average_buy_in_eur,
            current_price: p.current_price,
            quote_currency: p.quote_currency.clone(),
            provider_value_eur: Some(p.current_value_eur),
            provider_pnl_eur: p.pnl_eur,
            last_synced_at: Some(synced_at),
            ..HoldingDraft::default()
        })
        .collect();
    holdings::replace_all(&mut *conn, account.id, &drafts, now).await?;
    match data.invested_amount_eur {
        Some(invested) => {
            snapshots::upsert(
                &mut *conn,
                account.id,
                data.balance_eur,
                invested,
                today,
                now,
            )
            .await?;
        }
        None => {
            let ctx = SnapshotContext {
                prices: &*state.ledger.prices,
                today,
                now,
            };
            valuation::upsert_snapshot(&mut *conn, &ctx, &account, data.balance_eur, today).await?;
        }
    }
    // Only added where the day has no point: a statement never replaces what is stored.
    let past: Vec<NewSnapshot> = data
        .history
        .iter()
        .filter(|(date, ..)| *date < today)
        .map(|&(date, balance, invested)| NewSnapshot::derived(account.id, date, balance, invested))
        .collect();
    let added = snapshots::insert_if_absent_batch(conn, &past, now).await?;
    if added > 0 {
        tracing::info!(
            "BoursoBank filled {added} past valuation(s) on account {}",
            account.id
        );
    }
    Ok(())
}

fn stable_external_id(raw: Option<&str>) -> Result<String, SyncError> {
    let cleaned =
        clean(raw).ok_or_else(|| invalid("BoursoBank returned an invalid account identifier"))?;
    let external_id = if cleaned.starts_with(EXTERNAL_ID_PREFIX) {
        cleaned
    } else {
        format!("{EXTERNAL_ID_PREFIX}{cleaned}")
    };
    if external_id.encode_utf16().count() > 100 {
        return Err(invalid("BoursoBank returned an invalid account identifier"));
    }
    Ok(external_id)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_iban_is_verified_by_its_checksum() {
        assert!(is_verified_iban(Some("FR76 3000 6000 0112 3456 7890 189")));
        assert!(!is_verified_iban(Some("FR7630006000011234567890188")));
        assert!(!is_verified_iban(Some("not an iban")));
        assert!(!is_verified_iban(None));
    }

    #[test]
    fn stored_credentials_round_trip_and_blank_ones_are_refused() {
        let parsed = parse_credentials(&serialize_credentials("12345678", "pass")).unwrap();
        assert_eq!(
            (parsed.customer_id.as_str(), parsed.password.as_str()),
            ("12345678", "pass")
        );
        assert!(parse_credentials(r#"{"customerId":"1","password":" "}"#).is_none());
        assert!(parse_credentials("garbage").is_none());
    }
}
