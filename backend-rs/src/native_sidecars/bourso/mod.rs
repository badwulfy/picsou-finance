//! Native Rust port of `services/bourso-auth` (BoursoBank authentication and accounts sidecar).
//!
//! Speaks BoursoBank's web front end and trading-board JSON API directly over HTTPS
//! using an isolated per-request / per-attempt `SessionCookieJar`.

pub mod accounts_parser;
pub mod cookies;
pub mod html;
pub mod life_statements;
pub mod transaction_notices;
pub mod virtual_pad;

use life_statements::{
    LIFE_STATEMENT_TYPE, LifeStatement, RECENT_WINDOWS, is_life_statement_link_on,
    life_statement_date, life_statement_windows, parse_life_statement,
};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Arc, LazyLock};
use std::time::{Duration, Instant};

use chrono::{DateTime, Days, NaiveDate, TimeDelta, Utc};
use futures::StreamExt;
use http::{Method, StatusCode};
use regex::Regex;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use tokio::sync::Mutex;
use url::Url;
use uuid::Uuid;

use self::accounts_parser::{
    AccountKind, AccountsFormatError, FORMAT_CHANGED, INCOMPLETE, MovementTransaction,
    PositionPayload, choose_personal_identity_for_origin, guard_symbol_collisions, parse_dashboard,
    parse_iban_page, parse_life_insurance, parse_operations, parse_per, parse_trading_summary,
};
use self::cookies::SessionCookieJar;
use self::html::html_unescape;
use self::transaction_notices::{
    HISTORY_WINDOW_DAYS, LIFE_DOCUMENT_TYPES, LIFE_DOCUMENTS_PATH, LifeOperation, NoticeOperation,
    fingerprint_life_operations, fingerprint_notices, history_windows_since,
    is_life_amendment_link_on, is_notice_document_link_on, life_history_windows_since,
    parse_life_document, parse_life_document_list, parse_notice_list, parse_transaction_notice,
};
use self::virtual_pad::{encode_password, extract_challenge, parse_virtual_pad};
use crate::clock::{Clock, SystemClock};
use crate::native_sidecars::common;
use crate::native_sidecars::{
    NativeCallResult, NativeError, NativeResponse, method_not_allowed, not_found,
};

pub const DEFAULT_BASE_URL: &str = "https://clients.boursobank.com";
pub const DEFAULT_COOKIE_DOMAIN: &str = ".boursobank.com";

pub const LOGIN_PATH: &str = "/connexion/";
pub const VIRTUAL_PAD_PATH: &str = "/connexion/clavier-virtuel?_hinclude=1";
pub const PASSWORD_PATH: &str = "/connexion/saisie-mot-de-passe";
pub const SECURISATION_PATH: &str = "/securisation";
pub const FRAUD_EDUCATION_PATH: &str = "/infos-profil/pedagogie-fraude";
pub const VALIDATION_PATH: &str = "/securisation/validation";
pub const ACCOUNTS_PATH: &str =
    "/dashboard/liste-comptes?rumroute=dashboard.new_accounts&_hinclude=1";
pub const IDENTITY_SELECTOR_PATH: &str = "/connexion/lister-identites";
pub const PROFILE_NOTICE_PATH: &str = "/infos-profil/";
pub const DISMISS_NOTICE_PATH: &str = "/ignorer-bloquante/";

pub const PENDING_TTL_SECONDS: u64 = 600;
pub const APP_VALIDATION_TIMEOUT_SECONDS: u64 = 120;
pub const APP_VALIDATION_POLL_SECONDS: u64 = 2;
pub const REQUEST_TIMEOUT_SECONDS: u64 = 30;
pub const MAX_MOVEMENT_PAGES: usize = 20;
/// Current accounts keep 90 days; savings accounts are backfilled over five years.
const SAVINGS_HISTORY_DAYS: i64 = 5 * 365 + 1;
pub const MAX_NOTICE_PAGES: usize = 160;
pub const MAX_NOTICES: usize = 500;
const NOTICE_DOWNLOAD_CONCURRENCY: usize = 4;
const MAX_NOTICE_CACHE_ACCOUNTS: usize = 64;
const DOCUMENTS_PATH: &str = "/documents/bourse/";
const NOTICE_DOCUMENT_TYPES: [&str; 2] = ["FAM_PEA", "FAM_AO"];
pub const ACCOUNTS_HISTORY_DEADLINE_SECONDS: u64 = 150;
pub const MAX_PENDING: usize = 16;
const MAX_REDIRECTS: usize = 10;

const USER_AGENT: &str = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 \
                          (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36";

const LOGGED_IN_MARKER: &str = r#"href="/se-deconnecter""#;
/// Where BoursoBank sends an expired session (`?expire=1`); its next hop leaves for another
/// domain. A redirect there is never followed: it means SESSION_EXPIRED (`redirects_to_logout`).
const LOGOUT_PATH: &str = "/se-deconnecter";
const BAD_CREDENTIALS_MARKERS: [&str; 3] = [
    "Identifiant ou mot de passe invalide",
    "Erreur d&#039;authentification",
    "Erreur d'authentification",
];

static BRS_MIT_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"__brs_mit=(?P<value>[^;"'\s]+)"#).unwrap());
static FORM_TOKEN_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"name="form\[_token\]"[^>]*?value="(?P<token>[^"]*)"|value="(?P<token_first>[^"]*)"[^>]*?name="form\[_token\]""#,
    )
    .unwrap()
});
static API_URL_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#""API_URL"\s*:\s*"(?P<url>[^"]+)""#).unwrap());
static USER_HASH_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#""USER_HASH"\s*:\s*"(?P<hash>[^"]+)""#).unwrap());
static STRONG_AUTH_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"data-strong-authentication-payload="(?P<payload>[^"]*)""#).unwrap()
});
static OTHER_OTP_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"brs-otp-(?P<kind>sms|email)").unwrap());
static HREF_DOUBLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"(?i)href\s*=\s*"([^"]+)""#).unwrap());
static HREF_SINGLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?i)href\s*=\s*'([^']+)'").unwrap());
static CURRENCY_CODE_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^[A-Z]{3}$").unwrap());
static SAFE_PATH_SEGMENT_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^[A-Za-z0-9_-]{1,128}$").unwrap());

/// The application's calendar day at `now`: Bourso's movement window is a civil-date range.
fn civil_today(now: DateTime<Utc>, zone: chrono_tz::Tz) -> NaiveDate {
    now.with_timezone(&zone).date_naive()
}

/// Configuration for `NativeBourso`, allowing tests to point at `wiremock` and tighten timeouts.
#[derive(Debug, Clone)]
pub struct BoursoConfig {
    pub base_url: String,
    pub bootstrap_cookie_domain: String,
    pub request_timeout: Duration,
    pub app_validation_timeout: Duration,
    pub app_validation_poll: Duration,
    pub accounts_history_deadline: Duration,
    pub pending_ttl: Duration,
    pub max_pending: usize,
    pub today_override: Option<NaiveDate>,
    /// The application's civil time zone (APP_TIMEZONE): "today" for the movement window is the
    /// app's day, not the container's (often UTC while the app runs on Europe/Paris).
    pub zone: chrono_tz::Tz,
}

impl Default for BoursoConfig {
    fn default() -> Self {
        Self {
            base_url: DEFAULT_BASE_URL.to_owned(),
            bootstrap_cookie_domain: DEFAULT_COOKIE_DOMAIN.to_owned(),
            request_timeout: Duration::from_secs(REQUEST_TIMEOUT_SECONDS),
            app_validation_timeout: Duration::from_secs(APP_VALIDATION_TIMEOUT_SECONDS),
            app_validation_poll: Duration::from_secs(APP_VALIDATION_POLL_SECONDS),
            accounts_history_deadline: Duration::from_secs(ACCOUNTS_HISTORY_DEADLINE_SECONDS),
            pending_ttl: Duration::from_secs(PENDING_TTL_SECONDS),
            max_pending: MAX_PENDING,
            today_override: None,
            zone: chrono_tz::UTC,
        }
    }
}

impl BoursoConfig {
    /// Build a test configuration pointing at a custom base URL (e.g. a `wiremock::MockServer`).
    pub fn with_base_url(base_url: impl Into<String>) -> Self {
        let base_url = base_url.into().trim_end_matches('/').to_owned();
        let bootstrap_cookie_domain = Url::parse(&base_url)
            .ok()
            .and_then(|u| u.host_str().map(str::to_owned))
            .unwrap_or_else(|| DEFAULT_COOKIE_DOMAIN.to_owned());
        Self {
            base_url,
            bootstrap_cookie_domain,
            ..Self::default()
        }
    }
}

// ─── Wire contract types ────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct InitiateResponse {
    pub process_id: Option<String>,
    pub mfa_required: bool,
    pub mfa_type: Option<String>,
    pub session_state: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SessionResponse {
    pub session_state: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AccountPayload {
    pub external_id: String,
    pub name: String,
    #[serde(rename = "type")]
    pub account_type: AccountKind,
    pub balance_eur: Decimal,
    pub cash_balance: Option<Decimal>,
    pub positions: Vec<PositionPayload>,
    pub valuation_line_count: Option<usize>,
    pub iban: Option<String>,
    pub transactions: Vec<MovementTransaction>,
    pub transaction_warning: Option<String>,
    /// Assurance vie only: past days read from the annual situation statements.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub balance_history: Vec<BalancePointPayload>,
    pub snapshot_complete: bool,
}

/// What a contract was worth on a past day, as one of its statements printed it.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct BalancePointPayload {
    pub date: NaiveDate,
    pub balance_eur: Decimal,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub invested_eur: Option<Decimal>,
}

/// What the backend already stores of an account; only the rest is read.
#[derive(Debug, Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "camelCase", default, deny_unknown_fields)]
pub struct KnownAccount {
    pub transactions_since: Option<NaiveDate>,
    pub has_iban: bool,
    pub has_balance_history: bool,
}

/// An account the dashboard lists that this sync neither imports nor refreshes: a kind and a
/// fixed code, never an amount or a label. Only an unreadable account carries its id.
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SkippedAccount {
    pub kind: &'static str,
    pub reason: &'static str,
    pub external_id: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct AccountsResponse {
    pub accounts: Vec<AccountPayload>,
    pub skipped: Vec<SkippedAccount>,
}

/// What an investment account's own page gives, whichever page it is. That page is authoritative
/// over the dashboard tile: its total is the figure its positions were reconciled against.
struct Portfolio {
    total_eur: Decimal,
    cash_eur: Decimal,
    positions: Vec<PositionPayload>,
    /// Line-valued pages (assurance vie, PER) only.
    valuation_line_count: Option<usize>,
}

impl From<accounts_parser::TradingSummary> for Portfolio {
    fn from(summary: accounts_parser::TradingSummary) -> Self {
        Self {
            total_eur: summary.total_eur,
            cash_eur: summary.cash_eur,
            positions: summary.positions,
            valuation_line_count: None,
        }
    }
}

impl From<accounts_parser::LineValuedSummary> for Portfolio {
    fn from(summary: accounts_parser::LineValuedSummary) -> Self {
        Self {
            total_eur: summary.total_eur,
            cash_eur: summary.cash_eur,
            positions: summary.positions,
            valuation_line_count: Some(summary.valuation_line_count),
        }
    }
}

impl AccountPayload {
    fn validate(&self) -> Result<(), NativeError> {
        let invalid = || NativeError::new(StatusCode::BAD_GATEWAY, "INVALID_DATA");
        if self.external_id.is_empty()
            || self.external_id.chars().count() > 100
            || self.name.is_empty()
            || self.name.chars().count() > 200
            || !self.snapshot_complete
        {
            return Err(invalid());
        }
        for pos in &self.positions {
            if pos.symbol.is_empty()
                || pos.symbol.chars().count() > 100
                || pos.label.is_empty()
                || pos.label.chars().count() > 200
            {
                return Err(invalid());
            }
            if let Some(ref isin) = pos.isin
                && isin.chars().count() > 12
            {
                return Err(invalid());
            }
            if let Some(ref cur) = pos.quote_currency
                && !CURRENCY_CODE_RE.is_match(cur)
            {
                return Err(invalid());
            }
        }
        Ok(())
    }
}

struct ParsedInitiate {
    customer_id: String,
    password: String,
}

struct ParsedComplete {
    process_id: String,
}

struct ParsedAccounts {
    known: HashMap<String, KnownAccount>,
    session_state: String,
}

fn parse_initiate_request(body: Option<Value>) -> Result<ParsedInitiate, NativeError> {
    let invalid = || NativeError::new(StatusCode::BAD_REQUEST, "INVALID_DATA");
    let obj = body
        .and_then(|v| v.as_object().cloned())
        .ok_or_else(invalid)?;
    if obj.keys().any(|k| k != "customerId" && k != "password") {
        return Err(invalid());
    }
    let customer_id = obj
        .get("customerId")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.chars().count() <= 100)
        .ok_or_else(invalid)?;
    let password = obj
        .get("password")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.chars().count() <= 100)
        .ok_or_else(invalid)?;
    Ok(ParsedInitiate {
        customer_id: customer_id.to_owned(),
        password: password.to_owned(),
    })
}

fn parse_complete_request(body: Option<Value>) -> Result<ParsedComplete, NativeError> {
    let invalid = || NativeError::new(StatusCode::BAD_REQUEST, "INVALID_DATA");
    let obj = body
        .and_then(|v| v.as_object().cloned())
        .ok_or_else(invalid)?;
    if let Some(code_val) = obj.get("code")
        && !code_val.is_null()
    {
        // Only app push is supported; a submitted OTP code is refused explicitly.
        return Err(NativeError::new(
            StatusCode::BAD_REQUEST,
            "MFA_TYPE_UNSUPPORTED",
        ));
    }
    if obj.keys().any(|k| k != "processId" && k != "code") {
        return Err(invalid());
    }
    let process_id = obj
        .get("processId")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty() && s.chars().count() <= 100)
        .ok_or_else(invalid)?;
    Ok(ParsedComplete {
        process_id: process_id.to_owned(),
    })
}

fn parse_accounts_request(body: Option<Value>) -> Result<ParsedAccounts, NativeError> {
    let invalid = || NativeError::new(StatusCode::BAD_REQUEST, "INVALID_DATA");
    let obj = body
        .and_then(|v| v.as_object().cloned())
        .ok_or_else(invalid)?;
    if obj.keys().any(|k| k != "sessionState" && k != "known") {
        return Err(invalid());
    }
    let session_state = obj
        .get("sessionState")
        .and_then(Value::as_str)
        .filter(|s| s.len() >= 2 && s.len() <= 2_000_000)
        .ok_or_else(invalid)?;
    let known = obj
        .get("known")
        .map(|known| serde_json::from_value::<HashMap<String, KnownAccount>>(known.clone()))
        .transpose()
        .map_err(|_| invalid())?
        .unwrap_or_default();
    if known.len() > 200 {
        return Err(invalid());
    }
    Ok(ParsedAccounts {
        known,
        session_state: session_state.to_owned(),
    })
}

// ─── Isolated HTTP session client ───────────────────────────────────────────

struct SessionClient {
    no_redirect: reqwest::Client,
    cookies: Arc<SessionCookieJar>,
    base_url: String,
    base_origin: Url,
}

impl SessionClient {
    fn new(config: &BoursoConfig) -> Result<Self, NativeError> {
        let base_url = config.base_url.trim_end_matches('/').to_owned();
        let base_origin = Url::parse(&base_url)
            .map_err(|_| NativeError::new(StatusCode::INTERNAL_SERVER_ERROR, "INTERNAL_ERROR"))?;
        let cookies = Arc::new(SessionCookieJar::new());
        let mut headers = http::HeaderMap::new();
        headers.insert(
            http::header::USER_AGENT,
            http::HeaderValue::from_static(USER_AGENT),
        );
        headers.insert(
            http::header::ACCEPT_LANGUAGE,
            http::HeaderValue::from_static("fr-FR,fr;q=0.9"),
        );

        let no_redirect = reqwest::Client::builder()
            .default_headers(headers)
            .cookie_provider(cookies.clone())
            .redirect(reqwest::redirect::Policy::none())
            .timeout(config.request_timeout)
            .build()
            .map_err(|_| NativeError::new(StatusCode::INTERNAL_SERVER_ERROR, "INTERNAL_ERROR"))?;

        Ok(Self {
            no_redirect,
            cookies,
            base_url,
            base_origin,
        })
    }

    fn url(&self, path_or_url: &str) -> String {
        if path_or_url.starts_with("http://") || path_or_url.starts_with("https://") {
            path_or_url.to_owned()
        } else if path_or_url.starts_with('/') {
            format!("{}{path_or_url}", self.base_url)
        } else {
            format!("{}/{path_or_url}", self.base_url)
        }
    }

    async fn get(
        &self,
        path_or_url: &str,
        follow_redirects: bool,
    ) -> Result<reqwest::Response, NativeError> {
        let mut url = common::same_origin_url(&self.base_origin, &self.base_origin, path_or_url)
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let mut resp = self
            .no_redirect
            .get(url.clone())
            .send()
            .await
            .map_err(http_err)?;
        if !follow_redirects {
            return Ok(resp);
        }
        for hop in 0..=MAX_REDIRECTS {
            if !resp.status().is_redirection() {
                return Ok(resp);
            }
            let Some(loc_val) = resp.headers().get(http::header::LOCATION) else {
                return Ok(resp);
            };
            let location = loc_val
                .to_str()
                .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
            if redirects_to_logout(resp.status(), Some(location), url.as_str()) {
                return Err(session_expired());
            }
            if hop == MAX_REDIRECTS {
                return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
            }
            url = common::same_origin_url(&self.base_origin, &url, location)
                .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
            resp = self
                .no_redirect
                .get(url.clone())
                .send()
                .await
                .map_err(http_err)?;
        }
        Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))
    }

    async fn get_with_header(
        &self,
        path_or_url: &str,
        header_name: &'static str,
        header_value: &'static str,
    ) -> Result<reqwest::Response, NativeError> {
        let url = common::same_origin_url(&self.base_origin, &self.base_origin, path_or_url)
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        self.no_redirect
            .get(url)
            .header(header_name, header_value)
            .send()
            .await
            .map_err(http_err)
    }
}

// ─── Pending second-factor store ────────────────────────────────────────────

struct PendingState {
    session: SessionClient,
    api_url: String,
    user_hash: String,
    resource_id: String,
    form_state: String,
    validation_token: String,
    created_at: Instant,
}

#[derive(Default)]
struct PendingMap {
    states: HashMap<String, PendingState>,
}

// ─── Pure page extractors (public for unit/integration tests) ───────────────

pub fn extract_form_token(page: &str) -> Result<String, AccountsFormatError> {
    if let Some(cap) = FORM_TOKEN_RE.captures(page) {
        for name in ["token", "token_first"] {
            if let Some(mat) = cap.name(name) {
                let val = mat.as_str().trim();
                if !val.is_empty() {
                    return Ok(val.to_owned());
                }
            }
        }
    }
    Err(AccountsFormatError::new(
        FORMAT_CHANGED,
        "Login page carried no form token",
    ))
}

fn validate_path_segment(value: &str, label: &str) -> Result<(), AccountsFormatError> {
    if !SAFE_PATH_SEGMENT_RE.is_match(value) {
        return Err(AccountsFormatError::new(
            FORMAT_CHANGED,
            format!("BoursoBank payload carried an invalid {label}"),
        ));
    }
    Ok(())
}

fn is_boursobank_host(host: Option<&str>) -> bool {
    let Some(host) = host else {
        return false;
    };
    let lowered = host.to_ascii_lowercase();
    if lowered == "boursobank.com" {
        return true;
    }
    let Some(prefix) = lowered.strip_suffix(".boursobank.com") else {
        return false;
    };
    !prefix.is_empty()
        && prefix.split('.').all(|label| {
            let b = label.as_bytes();
            !b.is_empty()
                && b.len() <= 63
                && b[0].is_ascii_alphanumeric()
                && b[b.len() - 1].is_ascii_alphanumeric()
                && b.iter()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'-')
        })
}

pub fn validate_api_url(api_url: &str, base_url: &str) -> Result<String, AccountsFormatError> {
    let parsed = Url::parse(api_url).map_err(|_| {
        AccountsFormatError::new(FORMAT_CHANGED, "Home page carried an unparseable API_URL")
    })?;
    if !parsed.username().is_empty()
        || parsed.password().is_some()
        || parsed.query().is_some()
        || parsed.fragment().is_some()
    {
        return Err(AccountsFormatError::new(
            FORMAT_CHANGED,
            "Home page API_URL carried forbidden credentials, query, or fragment",
        ));
    }
    let base = Url::parse(base_url).map_err(|_| {
        AccountsFormatError::new(FORMAT_CHANGED, "Invalid configured BoursoBank base URL")
    })?;
    let same_origin_as_base = parsed.scheme() == base.scheme()
        && parsed.host_str() == base.host_str()
        && parsed.port_or_known_default() == base.port_or_known_default();
    let allowlisted_bourso = parsed.scheme() == "https"
        && matches!(parsed.port(), None | Some(443))
        && is_boursobank_host(parsed.host_str());
    if !same_origin_as_base && !allowlisted_bourso {
        return Err(AccountsFormatError::new(
            FORMAT_CHANGED,
            "Home page API_URL left the expected BoursoBank origin",
        ));
    }
    Ok(api_url.trim_end_matches('/').to_owned())
}

pub fn extract_brs_config(page: &str) -> Result<(String, String), AccountsFormatError> {
    let api_url = API_URL_RE
        .captures(page)
        .and_then(|c| c.name("url"))
        .map(|m| m.as_str().trim())
        .filter(|s| !s.is_empty());
    let user_hash = USER_HASH_RE
        .captures(page)
        .and_then(|c| c.name("hash"))
        .map(|m| m.as_str().trim())
        .filter(|s| !s.is_empty());
    let (Some(api_url), Some(user_hash)) = (api_url, user_hash) else {
        return Err(AccountsFormatError::new(
            FORMAT_CHANGED,
            "Home page carried no API_URL/USER_HASH",
        ));
    };
    validate_path_segment(user_hash, "USER_HASH")?;
    let unescaped = api_url.replace("\\/", "/").trim_end_matches('/').to_owned();
    Ok((unescaped, user_hash.to_owned()))
}

pub fn is_fraud_education_page(home: &str) -> bool {
    home.contains(FRAUD_EDUCATION_PATH)
}

pub fn strong_auth_params(page: &str) -> Result<(String, String), AccountsFormatError> {
    let raw = STRONG_AUTH_RE
        .captures(page)
        .and_then(|c| c.name("payload"))
        .map(|m| m.as_str().trim())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            AccountsFormatError::new(
                FORMAT_CHANGED,
                "Securisation page carried no authentication payload",
            )
        })?;
    let payload: Value = serde_json::from_str(&html_unescape(raw)).map_err(|_| {
        AccountsFormatError::new(
            FORMAT_CHANGED,
            "Authentication challenge payload has an unknown shape",
        )
    })?;
    let params = payload
        .get("challenges")
        .and_then(Value::as_array)
        .and_then(|arr| arr.first())
        .and_then(|c| c.get("parameters"))
        .and_then(|p| p.get("formScreen"))
        .and_then(|f| f.get("actions"))
        .and_then(|a| a.get("check"))
        .and_then(|c| c.get("api"))
        .and_then(|a| a.get("params"))
        .ok_or_else(|| {
            AccountsFormatError::new(
                FORMAT_CHANGED,
                "Authentication challenge payload has an unknown shape",
            )
        })?;
    let resource_id = params
        .get("resourceId")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            AccountsFormatError::new(
                FORMAT_CHANGED,
                "Authentication challenge is missing resourceId/formState",
            )
        })?;
    let form_state = params
        .get("formState")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            AccountsFormatError::new(
                FORMAT_CHANGED,
                "Authentication challenge is missing resourceId/formState",
            )
        })?;
    validate_path_segment(resource_id, "resourceId")?;
    Ok((resource_id.to_owned(), form_state.to_owned()))
}

pub fn json_success_body(body: &str) -> bool {
    serde_json::from_str::<Value>(body)
        .ok()
        .and_then(|v| v.as_object()?.get("success")?.as_bool())
        == Some(true)
}

pub fn redirects_to_identity_selector(
    status: StatusCode,
    location: Option<&str>,
    base_url: &str,
) -> bool {
    if !status.is_redirection() {
        return false;
    }
    let Ok(origin) = Url::parse(base_url) else {
        return false;
    };
    let Some(target) = common::same_origin_url(&origin, &origin, location.unwrap_or("")) else {
        return false;
    };
    target.path().trim_end_matches('/') == IDENTITY_SELECTOR_PATH
}

/// A refusal, or a redirect to the sign-in or logout page: the session expired, the page is not at
/// fault.
fn ends_session(status: StatusCode, location: Option<&str>, current_url: &str) -> bool {
    matches!(status, StatusCode::UNAUTHORIZED | StatusCode::FORBIDDEN)
        || (status.is_redirection() && location.is_some_and(|l| l.contains(LOGIN_PATH)))
        || redirects_to_logout(status, location, current_url)
}

/// A redirect to the logout page, on any host: it is never followed.
pub fn redirects_to_logout(status: StatusCode, location: Option<&str>, current_url: &str) -> bool {
    if !status.is_redirection() {
        return false;
    }
    let (Ok(current), Some(location)) = (Url::parse(current_url), location) else {
        return false;
    };
    current
        .join(location)
        .is_ok_and(|target| target.path().trim_end_matches('/') == LOGOUT_PATH)
}

fn session_expired() -> NativeError {
    NativeError::new(StatusCode::UNAUTHORIZED, "SESSION_EXPIRED")
}

pub fn redirects_to_profile_notice(
    status: StatusCode,
    location: Option<&str>,
    base_url: &str,
) -> bool {
    if !status.is_redirection() {
        return false;
    }
    let Ok(origin) = Url::parse(base_url) else {
        return false;
    };
    let Some(target) = common::same_origin_url(&origin, &origin, location.unwrap_or("")) else {
        return false;
    };
    target.path().starts_with(PROFILE_NOTICE_PATH)
}

pub fn notice_dismiss_link(page: &str, base_url: &str) -> Option<String> {
    let origin = Url::parse(base_url).ok()?;
    for pat in [&*HREF_DOUBLE_RE, &*HREF_SINGLE_RE] {
        for cap in pat.captures_iter(page) {
            let link = html_unescape(cap.get(1).unwrap().as_str());
            if let Ok(resolved) = origin.join(&link)
                && resolved.path().starts_with(DISMISS_NOTICE_PATH)
            {
                return Some(link);
            }
        }
    }
    None
}

pub fn same_origin_url(value: &str, base: &str, expected_origin: &str) -> Result<String, String> {
    let base_parsed = Url::parse(base).map_err(|_| "Invalid base URL".to_owned())?;
    let origin = Url::parse(expected_origin).map_err(|_| "Invalid origin URL".to_owned())?;
    common::same_origin_url(&origin, &base_parsed, value)
        .map(String::from)
        .ok_or_else(|| "BoursoBank link left the expected origin".to_owned())
}

fn allowed_notice_url(raw: &str, base_url: &str) -> Option<Url> {
    let url = Url::parse(raw).ok()?;
    if !url.username().is_empty() || url.password().is_some() {
        return None;
    }
    let base = Url::parse(base_url).ok()?;
    let same_origin = url.scheme() == base.scheme()
        && url.host_str() == base.host_str()
        && url.port_or_known_default() == base.port_or_known_default();
    let allowlisted = url.scheme() == "https"
        && url.port().is_none_or(|port| port == 443)
        && matches!(
            url.host_str(),
            Some("clients.boursobank.com" | "api.boursobank.com")
        );
    (same_origin || allowlisted).then_some(url)
}

fn notice_continuation(raw: &str, base_url: &str) -> Option<(Url, String)> {
    let url = allowed_notice_url(raw, base_url)?;
    if url.path() != "/feature-redirect" {
        return None;
    }
    let mut feature = None;
    let mut key = None;
    for (name, value) in url.query_pairs() {
        if name == "featureId" {
            feature = Some(value.to_string());
        } else if name == "params[continuationKey]" {
            key = Some(value.to_string());
        }
    }
    if feature.as_deref() != Some("customer.documents_list_more") {
        return None;
    }
    let key = key.filter(|value| !value.is_empty())?;
    Some((url, key))
}

// ─── NativeBourso sidecar ───────────────────────────────────────────────────

/// Makes room for `account_id` in a per-account cache, evicting another account when full.
fn evict_when_full<V>(cache: &mut HashMap<String, V>, account_id: &str) {
    if cache.len() >= MAX_NOTICE_CACHE_ACCOUNTS
        && !cache.contains_key(account_id)
        && let Some(first) = cache.keys().next().cloned()
    {
        cache.remove(&first);
    }
}

/// Where each listed document is cached, and what is cached there. A row whose document count
/// changed starts over, since positions may have moved.
async fn cache_slots<T: Clone>(
    cache: &DocumentCache<T>,
    account_id: &str,
    keys: &[String],
) -> Vec<(String, usize, Option<T>)> {
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for key in keys {
        *counts.entry(key).or_insert(0) += 1;
    }
    let mut cache = cache.lock().await;
    evict_when_full(&mut cache, account_id);
    let rows = cache.entry(account_id.to_owned()).or_default();
    for (key, count) in counts {
        if rows.get(key).is_none_or(|(cached, _)| *cached != count) {
            rows.insert(key.to_owned(), (count, HashMap::new()));
        }
    }
    let mut positions: HashMap<&str, usize> = HashMap::new();
    keys.iter()
        .map(|key| {
            let position = positions.entry(key).or_insert(0);
            let slot = *position;
            *position += 1;
            let cached = rows
                .get(key)
                .and_then(|(_, items)| items.get(&slot).cloned());
            (key.clone(), slot, cached)
        })
        .collect()
}

/// A download that failed for any other reason than the session or an outage is a page change.
fn unreadable_document(err: NativeError) -> NativeError {
    if err.status == StatusCode::UNAUTHORIZED || err.detail == "UPSTREAM_UNAVAILABLE" {
        err
    } else {
        NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED)
    }
}

/// An account's parsed documents: for each `date|title` row, how many documents it listed and
/// what each position read.
type DocumentCache<T> = Arc<Mutex<HashMap<String, HashMap<String, (usize, HashMap<usize, T>)>>>>;
type NoticeCache = DocumentCache<NoticeOperation>;
type StatementCache = Arc<Mutex<HashMap<String, HashMap<NaiveDate, LifeStatement>>>>;
type LifeCache = DocumentCache<Option<LifeOperation>>;
/// The last complete statement walk of an account: the day it ran and what it read.
type StatementWalks = Arc<Mutex<HashMap<String, (NaiveDate, Vec<BalancePointPayload>)>>>;
const STATEMENT_WALK_DAYS: i64 = 30;
const EMPTY_WALK_OVERLAP_DAYS: u64 = 14;

#[derive(Clone)]
pub struct NativeBourso {
    config: BoursoConfig,
    pending: Arc<Mutex<PendingMap>>,
    /// Parsed notices by account and `date|title` row, kept until the process exits so an
    /// unchanged documents list downloads no PDF again.
    notice_cache: NoticeCache,
    /// Parsed life-insurance amendment operations, same cache discipline as the notices.
    life_cache: LifeCache,
    /// Parsed situation statements by account and day.
    statement_cache: StatementCache,
    statement_walks: StatementWalks,
    /// The day a full read of a contract's payments last found none: nothing is stored to read
    /// from, so this stands in for `transactionsSince`.
    empty_life_walks: Arc<Mutex<HashMap<String, NaiveDate>>>,
}

impl Default for NativeBourso {
    fn default() -> Self {
        Self::new()
    }
}

impl NativeBourso {
    pub fn new() -> Self {
        Self::with_config(BoursoConfig::default())
    }

    pub fn with_base_url(base_url: impl Into<String>) -> Self {
        Self::with_config(BoursoConfig::with_base_url(base_url))
    }

    pub fn with_config(config: BoursoConfig) -> Self {
        Self {
            config,
            pending: Arc::new(Mutex::new(PendingMap::default())),
            notice_cache: Arc::new(Mutex::new(HashMap::new())),
            life_cache: Arc::new(Mutex::new(HashMap::new())),
            statement_cache: Arc::new(Mutex::new(HashMap::new())),
            statement_walks: Arc::new(Mutex::new(HashMap::new())),
            empty_life_walks: Arc::new(Mutex::new(HashMap::new())),
        }
    }

    /// Number of parked MFA login attempts (for lifecycle tests & observability).
    pub async fn pending_len(&self) -> usize {
        self.pending.lock().await.states.len()
    }

    /// Reclaim expired parked login attempts.
    pub async fn expire_pending(&self) {
        let ttl = self.config.pending_ttl;
        let mut guard = self.pending.lock().await;
        guard
            .states
            .retain(|_, state| state.created_at.elapsed() < ttl);
    }

    /// Drop every parked login attempt (shutdown cleanup).
    pub async fn close_all_pending(&self) {
        self.pending.lock().await.states.clear();
    }

    /// Main dispatch entry point returning `Result<Value, (StatusCode, String)>`.
    pub async fn call(&self, method: Method, path: &str, body: Option<Value>) -> NativeCallResult {
        self.call_raw(method, path, body)
            .await
            .map(|resp| resp.body)
            .map_err(NativeError::into_tuple)
    }

    /// Structured dispatch entry point returning `Result<NativeResponse, NativeError>`.
    pub async fn call_raw(
        &self,
        method: Method,
        path: &str,
        body: Option<Value>,
    ) -> Result<NativeResponse, NativeError> {
        let route = path.split('?').next().unwrap_or(path);
        match (method.clone(), route) {
            (Method::GET, "/health") => Ok(NativeResponse::ok(json!({ "status": "ok" }))),
            (Method::POST, "/initiate") => {
                let req = parse_initiate_request(body)?;
                let resp = self.initiate(req).await?;
                let value = serde_json::to_value(resp).map_err(|_| {
                    NativeError::new(StatusCode::INTERNAL_SERVER_ERROR, "INTERNAL_ERROR")
                })?;
                Ok(NativeResponse::ok(value))
            }
            (Method::POST, "/complete") => {
                let req = parse_complete_request(body)?;
                let resp = self.complete(req).await?;
                let value = serde_json::to_value(resp).map_err(|_| {
                    NativeError::new(StatusCode::INTERNAL_SERVER_ERROR, "INTERNAL_ERROR")
                })?;
                Ok(NativeResponse::ok(value))
            }
            (Method::POST, "/accounts") => {
                let req = parse_accounts_request(body)?;
                let resp = self.accounts(req).await?;
                let value = serde_json::to_value(resp).map_err(|_| {
                    NativeError::new(StatusCode::INTERNAL_SERVER_ERROR, "INTERNAL_ERROR")
                })?;
                Ok(NativeResponse::ok(value))
            }
            (_, "/health" | "/initiate" | "/complete" | "/accounts") => {
                let (status, detail) = method_not_allowed(&method);
                Err(NativeError::new(status, detail))
            }
            _ => {
                let (status, detail) = not_found();
                Err(NativeError::new(status, detail))
            }
        }
    }

    // ─── Pending store helpers ──────────────────────────────────────────────

    async fn park_pending(
        &self,
        process_id: String,
        state: PendingState,
    ) -> Result<(), NativeError> {
        let ttl = self.config.pending_ttl;
        let max_size = self.config.max_pending;
        let mut guard = self.pending.lock().await;
        if guard.states.len() >= max_size {
            guard.states.retain(|_, s| s.created_at.elapsed() < ttl);
        }
        if guard.states.len() >= max_size {
            return Err(NativeError::new(
                StatusCode::SERVICE_UNAVAILABLE,
                "UPSTREAM_UNAVAILABLE",
            ));
        }
        guard.states.insert(process_id, state);
        Ok(())
    }

    async fn take_pending(&self, process_id: &str) -> Option<PendingState> {
        let ttl = self.config.pending_ttl;
        let state = self.pending.lock().await.states.remove(process_id)?;
        if state.created_at.elapsed() >= ttl {
            return None;
        }
        Some(state)
    }

    // ─── Auth flow ──────────────────────────────────────────────────────────

    async fn initiate(&self, req: ParsedInitiate) -> Result<InitiateResponse, NativeError> {
        self.expire_pending().await;
        let process_id = Uuid::new_v4().to_string();
        let session = SessionClient::new(&self.config)?;

        self.login(&session, &req.customer_id, &req.password)
            .await?;
        let home = self.home(&session).await?;

        if home.contains(LOGGED_IN_MARKER) {
            return Ok(InitiateResponse {
                process_id: None,
                mfa_required: false,
                mfa_type: None,
                session_state: Some(session.cookies.serialize_json()),
            });
        }

        if !home.contains(SECURISATION_PATH) {
            if is_fraud_education_page(&home) {
                return Err(NativeError::new(
                    StatusCode::UNAUTHORIZED,
                    "FRAUD_ACK_REQUIRED",
                ));
            }
            return Err(NativeError::new(
                StatusCode::UNAUTHORIZED,
                "INVALID_CREDENTIALS",
            ));
        }

        let app_push = self.start_app_push(&session).await?;
        self.park_pending(
            process_id.clone(),
            PendingState {
                session,
                api_url: app_push.api_url,
                user_hash: app_push.user_hash,
                resource_id: app_push.resource_id,
                form_state: app_push.form_state,
                validation_token: app_push.validation_token,
                created_at: Instant::now(),
            },
        )
        .await?;

        Ok(InitiateResponse {
            process_id: Some(process_id),
            mfa_required: true,
            mfa_type: Some("APP_PUSH".to_owned()),
            session_state: None,
        })
    }

    async fn complete(&self, req: ParsedComplete) -> Result<SessionResponse, NativeError> {
        let Some(state) = self.take_pending(&req.process_id).await else {
            return Err(NativeError::new(StatusCode::GONE, "AUTH_ATTEMPT_EXPIRED"));
        };

        if !self.await_app_push(&state).await? {
            return Err(NativeError::new(
                StatusCode::REQUEST_TIMEOUT,
                "APP_VALIDATION_TIMEOUT",
            ));
        }

        self.confirm_validation(&state.session, &state.validation_token)
            .await?;

        let home = self.home(&state.session).await?;
        if !home.contains(LOGGED_IN_MARKER) {
            return Err(NativeError::new(
                StatusCode::BAD_GATEWAY,
                "UPSTREAM_FORMAT_CHANGED",
            ));
        }

        Ok(SessionResponse {
            session_state: state.session.cookies.serialize_json(),
        })
    }

    async fn accounts(&self, req: ParsedAccounts) -> Result<AccountsResponse, NativeError> {
        let session = SessionClient::new(&self.config)?;
        session.cookies.restore_json(&req.session_state)?;
        self.collect_accounts(&session, &req.known).await
    }

    async fn bootstrap(&self, session: &SessionClient) -> Result<String, NativeError> {
        let response = session.get(LOGIN_PATH, false).await?;
        let body = read_text(response).await?;
        if body.contains(LOGGED_IN_MARKER) {
            return Ok(body);
        }

        let token = BRS_MIT_RE
            .captures(&body)
            .and_then(|c| c.name("value"))
            .map(|m| m.as_str().trim().to_owned())
            .filter(|s| !s.is_empty())
            .or_else(|| session.cookies.get("__brs_mit"));

        let Some(token) = token else {
            tracing::warn!("BoursoBank login page did not hand out a __brs_mit token");
            return Err(NativeError::new(
                StatusCode::BAD_GATEWAY,
                "UPSTREAM_FORMAT_CHANGED",
            ));
        };

        session.cookies.set(
            "__brs_mit",
            token,
            &self.config.bootstrap_cookie_domain,
            "/",
        );
        session.cookies.set(
            "brsDomainMigration",
            "migrated",
            &self.config.bootstrap_cookie_domain,
            "/",
        );

        let second = session.get(LOGIN_PATH, false).await?;
        read_text(second).await
    }

    async fn login(
        &self,
        session: &SessionClient,
        customer_id: &str,
        password: &str,
    ) -> Result<(), NativeError> {
        let login_page = self.bootstrap(session).await?;
        let form_token = extract_form_token(&login_page).map_err(format_err)?;

        let pad_resp = session.get(VIRTUAL_PAD_PATH, false).await?;
        let pad_page = read_text(pad_resp).await?;

        let keys = parse_virtual_pad(&pad_page).map_err(|e| {
            tracing::warn!("BoursoBank virtual keyboard could not be decoded: {e}");
            NativeError::new(StatusCode::BAD_GATEWAY, "UPSTREAM_FORMAT_CHANGED")
        })?;
        let challenge = extract_challenge(&pad_page).map_err(|e| {
            tracing::warn!("BoursoBank virtual keyboard challenge missing: {e}");
            NativeError::new(StatusCode::BAD_GATEWAY, "UPSTREAM_FORMAT_CHANGED")
        })?;
        let encoded_password = encode_password(password, &keys).map_err(|e| {
            tracing::warn!("BoursoBank password encoding failed: {e}");
            NativeError::new(StatusCode::BAD_GATEWAY, "UPSTREAM_FORMAT_CHANGED")
        })?;

        let fake_password = "•".repeat(password.chars().count());
        let form = reqwest::multipart::Form::new()
            .text("form[clientNumber]", customer_id.to_owned())
            .text("form[password]", encoded_password)
            .text("form[matrixRandomChallenge]", challenge)
            .text("form[_token]", form_token)
            .text("form[fakePassword]", fake_password)
            .text("form[passwordAck]", r#"{"ry":[],"pt":[],"js":true}"#)
            .text("form[platformAuthenticatorAvailable]", "1")
            .text("form[ajx]", "1");

        let response = session
            .no_redirect
            .post(session.url(PASSWORD_PATH))
            .multipart(form)
            .send()
            .await
            .map_err(http_err)?;

        if response.status() != StatusCode::FOUND {
            let status = response.status();
            let body = read_text(response).await?;
            if BAD_CREDENTIALS_MARKERS
                .iter()
                .any(|marker| body.contains(marker))
            {
                return Err(NativeError::new(
                    StatusCode::UNAUTHORIZED,
                    "INVALID_CREDENTIALS",
                ));
            }
            tracing::warn!(
                "BoursoBank login returned HTTP {} instead of a redirect",
                status.as_u16()
            );
            return Err(NativeError::new(
                StatusCode::BAD_GATEWAY,
                "UPSTREAM_FORMAT_CHANGED",
            ));
        }

        Ok(())
    }

    async fn home(&self, session: &SessionClient) -> Result<String, NativeError> {
        let resp = session.get("/", true).await?;
        // An outage page also lacks the signed-in marker. Treating it as a
        // logout would discard a usable session or resubmit saved credentials.
        let status = resp.status();
        if matches!(
            status,
            StatusCode::REQUEST_TIMEOUT | StatusCode::TOO_MANY_REQUESTS
        ) || status.is_server_error()
        {
            return Err(NativeError::unavailable(status, resp.headers()));
        }
        read_text(resp).await
    }

    async fn start_app_push(
        &self,
        session: &SessionClient,
    ) -> Result<AppPushChallenge, NativeError> {
        let _ = session.get(SECURISATION_PATH, true).await?;
        let validation_resp = session.get(VALIDATION_PATH, true).await?;
        let page = read_text(validation_resp).await?;

        if !page.contains("brs-otp-webtoapp") {
            if let Some(cap) = OTHER_OTP_RE.captures(&page) {
                tracing::info!(
                    "BoursoBank asked for an unsupported second factor: {}",
                    cap.name("kind").unwrap().as_str()
                );
                return Err(NativeError::new(
                    StatusCode::NOT_IMPLEMENTED,
                    "MFA_TYPE_UNSUPPORTED",
                ));
            }
            tracing::warn!("BoursoBank securisation page offered no known second factor");
            return Err(NativeError::new(
                StatusCode::BAD_GATEWAY,
                "UPSTREAM_FORMAT_CHANGED",
            ));
        }

        let (raw_api_url, user_hash) = extract_brs_config(&page).map_err(format_err)?;
        let api_url = validate_api_url(&raw_api_url, &self.config.base_url).map_err(format_err)?;
        let (resource_id, form_state) = strong_auth_params(&page).map_err(format_err)?;
        let validation_token = extract_form_token(&page).map_err(format_err)?;

        let url = format!(
            "{api_url}/fr-FR/_user_/_{user_hash}_/session/challenge/startwebtoapp/{resource_id}"
        );
        let payload =
            serde_json::to_string(&json!({ "formState": form_state })).expect("json serialization");
        let response = session
            .no_redirect
            .post(&url)
            .header(
                http::header::CONTENT_TYPE,
                "application/json; charset=utf-8",
            )
            .body(payload)
            .send()
            .await
            .map_err(http_err)?;

        let status = response.status();
        let text = read_text(response).await?;
        if status != StatusCode::OK || !json_success_body(&text) {
            tracing::warn!(
                "BoursoBank refused to send the app push (HTTP {})",
                status.as_u16()
            );
            return Err(NativeError::new(
                StatusCode::BAD_GATEWAY,
                "UPSTREAM_UNAVAILABLE",
            ));
        }

        Ok(AppPushChallenge {
            api_url,
            user_hash,
            resource_id,
            form_state,
            validation_token,
        })
    }

    async fn await_app_push(&self, state: &PendingState) -> Result<bool, NativeError> {
        let deadline = Instant::now() + self.config.app_validation_timeout;
        let check_url = format!(
            "{}/_user_/_{}_/session/challenge/checkwebtoapp/{}",
            state.api_url, state.user_hash, state.resource_id
        );
        let payload = serde_json::to_string(&json!({ "formState": state.form_state }))
            .expect("json serialization");

        while Instant::now() < deadline {
            let response = state
                .session
                .no_redirect
                .post(&check_url)
                .header(
                    http::header::CONTENT_TYPE,
                    "application/json; charset=utf-8",
                )
                .body(payload.clone())
                .send()
                .await
                .map_err(http_err)?;

            let status = response.status();
            let text = read_text(response).await?;
            if status == StatusCode::OK && json_success_body(&text) {
                return Ok(true);
            }

            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                break;
            }
            tokio::time::sleep(self.config.app_validation_poll.min(remaining)).await;
        }
        Ok(false)
    }

    async fn confirm_validation(
        &self,
        session: &SessionClient,
        validation_token: &str,
    ) -> Result<(), NativeError> {
        let origin = self.config.base_url.trim_end_matches('/');
        let referer = format!("{origin}{VALIDATION_PATH}");
        let _ = session
            .no_redirect
            .post(session.url(VALIDATION_PATH))
            .header(http::header::ORIGIN, origin)
            .header(http::header::REFERER, referer)
            .form(&[("form[_token]", validation_token)])
            .send()
            .await
            .map_err(http_err)?;
        Ok(())
    }

    // ─── Accounts collection ────────────────────────────────────────────────

    async fn get_dashboard(
        &self,
        session: &SessionClient,
    ) -> Result<reqwest::Response, NativeError> {
        let response = session
            .get_with_header(ACCOUNTS_PATH, "X-Requested-With", "XMLHttpRequest")
            .await?;
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if redirects_to_logout(response.status(), location, &self.config.base_url) {
            return Err(session_expired());
        }
        Ok(response)
    }

    async fn dismiss_profile_notice(
        &self,
        session: &SessionClient,
        response: reqwest::Response,
    ) -> Result<reqwest::Response, NativeError> {
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok())
            .unwrap_or("");
        let target = same_origin_url(location, &self.config.base_url, &self.config.base_url)
            .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;

        let page = session.get(&target, true).await?;
        let final_url = page.url().clone();
        let page_text = read_text(page).await?;

        let notice = final_url
            .path()
            .strip_prefix(PROFILE_NOTICE_PATH)
            .and_then(|rest| rest.split('/').next())
            .filter(|s| !s.is_empty())
            .unwrap_or("unknown");

        let Some(link) = notice_dismiss_link(&page_text, &self.config.base_url) else {
            return Err(format_err(AccountsFormatError::new(
                FORMAT_CHANGED,
                format!(
                    "BoursoBank served the '{notice}' notice in place of the dashboard and it cannot be postponed: open the BoursoBank website once to answer it"
                ),
            )));
        };

        let dismiss_url = same_origin_url(&link, final_url.as_str(), &self.config.base_url)
            .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let _ = session.get(&dismiss_url, true).await?;
        tracing::info!(
            "BoursoBank: postponed the '{notice}' notice served in place of the dashboard"
        );

        let next = self.get_dashboard(session).await?;
        let next_loc = next
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if redirects_to_profile_notice(next.status(), next_loc, &self.config.base_url) {
            return Err(format_err(AccountsFormatError::new(
                FORMAT_CHANGED,
                format!("BoursoBank served the '{notice}' notice again after postponing it"),
            )));
        }
        Ok(next)
    }

    async fn dashboard(&self, session: &SessionClient) -> Result<(String, bool), NativeError> {
        let mut response = self.get_dashboard(session).await?;
        let loc = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if redirects_to_profile_notice(response.status(), loc, &self.config.base_url) {
            response = self.dismiss_profile_notice(session, response).await?;
        }

        let loc = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if !redirects_to_identity_selector(response.status(), loc, &self.config.base_url) {
            let text = read_text(response).await?;
            return Ok((text, false));
        }

        let selector_resp = session.get(IDENTITY_SELECTOR_PATH, true).await?;
        let selector = read_text(selector_resp).await?;
        let switch_path = choose_personal_identity_for_origin(&selector, &self.config.base_url)
            .map_err(format_err)?;
        let _ = session.get(&switch_path, true).await?;

        let after = self.get_dashboard(session).await?;
        let after_loc = after
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if redirects_to_identity_selector(after.status(), after_loc, &self.config.base_url) {
            return Err(format_err(AccountsFormatError::new(
                FORMAT_CHANGED,
                "Identity selector was served again after switching identity",
            )));
        }
        tracing::info!(
            "BoursoBank: switched to the personal identity before reading the dashboard"
        );
        let text = read_text(after).await?;
        Ok((text, true))
    }

    async fn fetch_trading_account(
        &self,
        session: &SessionClient,
        api_url: &str,
        user_hash: &str,
        account_id: &str,
    ) -> Result<Result<accounts_parser::TradingSummary, AccountsFormatError>, NativeError> {
        validate_path_segment(account_id, "accountId").map_err(format_err)?;
        let url = format!("{api_url}/_user_/_{user_hash}_/trading/accounts/summary/{account_id}");
        let response = session
            .no_redirect
            .get(&url)
            .query(&[
                ("_host", "tradingboard.boursobank.com"),
                ("position", "ACCOUNTING"),
                ("responseFormat", "true"),
            ])
            .header(http::header::ACCEPT, "application/json")
            .send()
            .await
            .map_err(http_err)?;

        let status = response.status();
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if ends_session(status, location, &url) {
            return Err(NativeError::new(
                StatusCode::UNAUTHORIZED,
                "SESSION_EXPIRED",
            ));
        }
        if status != StatusCode::OK {
            let short = &account_id[..account_id.len().min(8)];
            tracing::warn!(
                "BoursoBank trading summary failed for account {short}… (HTTP {})",
                status.as_u16()
            );
            if status == StatusCode::TOO_MANY_REQUESTS || status.is_server_error() {
                return Err(NativeError::unavailable(status, response.headers()));
            }
            return Ok(Err(AccountsFormatError::new(
                FORMAT_CHANGED,
                format!("Trading summary answered HTTP {}", status.as_u16()),
            )));
        }

        let body = read_text(response).await?;
        Ok(serde_json::from_str::<Value>(&body)
            .map_err(|_| AccountsFormatError::new(FORMAT_CHANGED, "Trading summary was not JSON"))
            .and_then(|payload| parse_trading_summary(&payload, account_id)))
    }

    async fn positions_page(
        &self,
        session: &SessionClient,
        account_href: &str,
        kind: &str,
    ) -> Result<(StatusCode, String), NativeError> {
        let account_url =
            same_origin_url(account_href, &self.config.base_url, &self.config.base_url)
                .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let base_with_slash = format!("{}/", account_url.trim_end_matches('/'));
        let positions_url =
            same_origin_url("positions", &base_with_slash, &self.config.base_url)
                .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;

        let response = session.get(&positions_url, false).await?;
        let status = response.status();
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|v| v.to_str().ok());
        if ends_session(status, location, &positions_url) {
            return Err(NativeError::new(
                StatusCode::UNAUTHORIZED,
                "SESSION_EXPIRED",
            ));
        }
        if status != StatusCode::OK {
            tracing::warn!("BoursoBank {kind} page failed (HTTP {})", status.as_u16());
            if status == StatusCode::TOO_MANY_REQUESTS || status.is_server_error() {
                return Err(NativeError::unavailable(status, response.headers()));
            }
        }
        let text = read_text(response).await?;
        Ok((status, text))
    }

    async fn fetch_life_insurance(
        &self,
        session: &SessionClient,
        account_href: &str,
    ) -> Result<Result<accounts_parser::LineValuedSummary, AccountsFormatError>, NativeError> {
        let (status, text) = self
            .positions_page(session, account_href, "assurance-vie")
            .await?;
        if status != StatusCode::OK {
            return Ok(Err(AccountsFormatError::new(
                FORMAT_CHANGED,
                format!("Assurance-vie page answered HTTP {}", status.as_u16()),
            )));
        }
        Ok(parse_life_insurance(&text))
    }

    async fn fetch_per(
        &self,
        session: &SessionClient,
        account_href: &str,
    ) -> Result<Result<accounts_parser::LineValuedSummary, AccountsFormatError>, NativeError> {
        let (status, text) = self.positions_page(session, account_href, "PER").await?;
        if status != StatusCode::OK {
            return Ok(Err(AccountsFormatError::new(
                FORMAT_CHANGED,
                format!("PER page answered HTTP {}", status.as_u16()),
            )));
        }
        Ok(parse_per(&text))
    }

    async fn fetch_iban(
        &self,
        session: &SessionClient,
        account_href: &str,
    ) -> Result<Option<String>, String> {
        let account_url =
            same_origin_url(account_href, &self.config.base_url, &self.config.base_url)?;
        // The RIB page answers on the untyped /compte/<id>/rib only: the card's typed
        // /compte/cav/<id>/rib, which /mouvements accepts, answers 404 (#772).
        let path = Url::parse(&account_url)
            .map_err(|_| "Invalid account URL".to_owned())?
            .path()
            .to_owned();
        let id = path
            .strip_prefix("/compte/")
            .and_then(|rest| rest.trim_end_matches('/').rsplit('/').next())
            .filter(|id| {
                id.len() == 32 && id.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
            })
            .ok_or_else(|| "Expected an account card URL".to_owned())?;
        let rib_url = same_origin_url(
            &format!("/compte/{id}/rib"),
            &account_url,
            &self.config.base_url,
        )?;
        let response = session
            .get(&rib_url, false)
            .await
            .map_err(|_| "IBAN request failed".to_owned())?;
        if !response.status().is_success() {
            return Err(format!("IBAN HTTP {}", response.status().as_u16()));
        }
        let text = read_text(response)
            .await
            .map_err(|_| "IBAN body read failed".to_owned())?;
        Ok(parse_iban_page(&text))
    }

    pub async fn fetch_operations_for_href(
        &self,
        session_state: &str,
        account_href: &str,
        today: Option<NaiveDate>,
    ) -> Result<(Vec<MovementTransaction>, bool), String> {
        let session = SessionClient::new(&self.config).map_err(|e| e.detail)?;
        session
            .cookies
            .restore_json(session_state)
            .map_err(|e| e.detail)?;
        self.fetch_operations(&session, account_href, today).await
    }

    async fn fetch_operations(
        &self,
        session: &SessionClient,
        account_href: &str,
        today: Option<NaiveDate>,
    ) -> Result<(Vec<MovementTransaction>, bool), String> {
        self.fetch_operations_with_days(session, account_href, today, 90)
            .await
    }

    async fn fetch_operations_with_days(
        &self,
        session: &SessionClient,
        account_href: &str,
        today: Option<NaiveDate>,
        days: i64,
    ) -> Result<(Vec<MovementTransaction>, bool), String> {
        let today = today
            .or(self.config.today_override)
            .unwrap_or_else(|| civil_today(SystemClock.now(), self.config.zone));
        let from_date = today - TimeDelta::days(days);

        let account_url =
            same_origin_url(account_href, &self.config.base_url, &self.config.base_url)?;
        let parsed_account =
            Url::parse(&account_url).map_err(|_| "Invalid account URL".to_owned())?;
        if parsed_account
            .path()
            .trim_end_matches('/')
            .ends_with("/mouvements")
        {
            return Err("Expected an account card URL".to_owned());
        }
        let base_with_slash = format!("{}/", account_url.trim_end_matches('/'));
        let movement_base = same_origin_url("mouvements", &base_with_slash, &self.config.base_url)?;
        let mut movement_url =
            Url::parse(&movement_base).map_err(|_| "Invalid movements URL".to_owned())?;
        movement_url
            .query_pairs_mut()
            .clear()
            .append_pair(
                "movementSearch[fromDate]",
                &from_date.format("%d/%m/%Y").to_string(),
            )
            .append_pair(
                "movementSearch[toDate]",
                &today.format("%d/%m/%Y").to_string(),
            )
            .append_pair("movementSearch[advanced]", "1");

        let mut collected: Vec<MovementTransaction> = Vec::new();
        let mut seen_ids: HashSet<String> = HashSet::new();
        let mut seen_tokens: HashSet<String> = HashSet::new();

        for _ in 0..MAX_MOVEMENT_PAGES {
            let response = session
                .get(movement_url.as_str(), false)
                .await
                .map_err(|_| "Movements request failed".to_owned())?;
            if !response.status().is_success() {
                return Err(format!("Movements HTTP {}", response.status().as_u16()));
            }
            let text = read_text(response)
                .await
                .map_err(|_| "Movements body read failed".to_owned())?;
            let (page_txs, next_token) =
                parse_operations(&text, from_date, today).map_err(|e| e.to_string())?;
            for tx in page_txs {
                if seen_ids.insert(tx.external_id.clone()) {
                    collected.push(tx);
                }
            }
            let Some(token) = next_token else {
                return Ok((collected, false));
            };
            if !seen_tokens.insert(token.clone()) {
                return Ok((collected, true));
            }

            let mut next_url = movement_url.clone();
            next_url.set_fragment(None);
            next_url
                .query_pairs_mut()
                .clear()
                .append_pair("rumroute", "accounts.bank.movements")
                .append_pair("continuationToken", &token);
            let verified = same_origin_url(
                next_url.as_str(),
                &self.config.base_url,
                &self.config.base_url,
            )?;
            movement_url =
                Url::parse(&verified).map_err(|_| "Invalid next movements URL".to_owned())?;
        }
        Ok((collected, true))
    }

    fn notice_documents_url(
        &self,
        account_id: &str,
        from_date: NaiveDate,
        to_date: NaiveDate,
    ) -> String {
        let mut serializer = url::form_urlencoded::Serializer::new(String::new());
        serializer
            .append_pair(
                "FiltersTradingAccountDocumentsType[accountsKeys][]",
                account_id,
            )
            .append_pair(
                "FiltersTradingAccountDocumentsType[fromDate]",
                &from_date.format("%d/%m/%Y").to_string(),
            )
            .append_pair(
                "FiltersTradingAccountDocumentsType[toDate]",
                &to_date.format("%d/%m/%Y").to_string(),
            );
        for document_type in NOTICE_DOCUMENT_TYPES {
            serializer.append_pair(
                "FiltersTradingAccountDocumentsType[documentsTypes][]",
                document_type,
            );
        }
        serializer
            .append_pair("FiltersTradingAccountDocumentsType[filterIsin]", "")
            .append_pair("FiltersTradingAccountDocumentsType[buttons][submit]", "");
        let query = serializer.finish();
        format!(
            "{}{DOCUMENTS_PATH}?{query}",
            self.config.base_url.trim_end_matches('/')
        )
    }

    async fn send_notice_request(
        &self,
        session: &SessionClient,
        url: &str,
        ajax: bool,
    ) -> Result<reqwest::Response, NativeError> {
        let mut request = session.no_redirect.get(url);
        if ajax {
            request = request
                .header("X-Requested-With", "XMLHttpRequest")
                .header(http::header::ACCEPT, "text/html, */*; q=0.01");
        }
        let response = request.send().await.map_err(http_err)?;
        let status = response.status();
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|value| value.to_str().ok());
        if ends_session(status, location, url) {
            return Err(session_expired());
        }
        if status == StatusCode::TOO_MANY_REQUESTS || status.is_server_error() {
            return Err(NativeError::unavailable(status, response.headers()));
        }
        Ok(response)
    }

    async fn fetch_notice_list_page(
        &self,
        session: &SessionClient,
        url: &str,
    ) -> Result<(Vec<transaction_notices::NoticeRow>, Option<String>), NativeError> {
        let validated = allowed_notice_url(url, &self.config.base_url)
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let response = self
            .send_notice_request(session, validated.as_str(), false)
            .await?;
        if response.status() != StatusCode::OK {
            tracing::warn!(
                "BoursoBank securities documents page answered HTTP {}",
                response.status().as_u16()
            );
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let text = read_text(response).await?;
        parse_notice_list(&text).map_err(|err| {
            tracing::warn!(
                "BoursoBank securities documents page rejected ({}: {})",
                err.code,
                err.message
            );
            NativeError::new(StatusCode::BAD_GATEWAY, err.code)
        })
    }

    async fn fetch_notice_continuation(
        &self,
        session: &SessionClient,
        next_url: &str,
    ) -> Result<(Vec<transaction_notices::NoticeRow>, Option<String>), NativeError> {
        let (url, _key) = notice_continuation(next_url, &self.config.base_url)
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let response = self
            .send_notice_request(session, url.as_str(), true)
            .await?;
        if !response.status().is_redirection() {
            tracing::warn!(
                "BoursoBank securities pagination answered HTTP {} instead of a redirect",
                response.status().as_u16()
            );
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|value| value.to_str().ok())
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let joined = url
            .join(location)
            .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let target = allowed_notice_url(joined.as_str(), &self.config.base_url)
            .filter(|target| target.path().starts_with("/documents/documents-suite/"))
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let page = self
            .send_notice_request(session, target.as_str(), true)
            .await?;
        if page.status() != StatusCode::OK {
            tracing::warn!(
                "BoursoBank securities continuation answered HTTP {}",
                page.status().as_u16()
            );
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let text = read_text(page).await?;
        parse_notice_list(&text).map_err(|err| {
            tracing::warn!(
                "BoursoBank securities continuation rejected ({}: {})",
                err.code,
                err.message
            );
            NativeError::new(StatusCode::BAD_GATEWAY, err.code)
        })
    }

    async fn fetch_notice_pdf(
        &self,
        session: &SessionClient,
        href: &str,
    ) -> Result<Vec<u8>, NativeError> {
        if !is_notice_document_link_on(href, &self.config.base_url) {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let response = self.send_notice_request(session, href, false).await?;
        if response.status() != StatusCode::OK {
            tracing::warn!(
                "BoursoBank securities notice document answered HTTP {}",
                response.status().as_u16()
            );
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let bytes = response.bytes().await.map_err(http_err)?;
        if bytes.len() > 10_000_000 || !bytes.starts_with(b"%PDF-") {
            tracing::warn!("BoursoBank securities notice document was not a valid PDF");
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        Ok(bytes.to_vec())
    }

    async fn fetch_security_notices(
        &self,
        session: &SessionClient,
        account_id: &str,
        since: Option<NaiveDate>,
    ) -> Result<Vec<MovementTransaction>, NativeError> {
        let today = self.today();
        // A window as wide as a full read's is asked, since BoursoBank returns nothing
        // for some narrow ones; rows older than `since` are then not downloaded.
        let query_from = since.and_then(|since| {
            today
                .checked_sub_days(Days::new(HISTORY_WINDOW_DAYS - 1))
                .map(|wide| since.min(wide))
        });
        let mut documents: Vec<transaction_notices::NoticeRow> = Vec::new();
        let mut seen_keys: HashSet<String> = HashSet::new();
        let mut pages = 0usize;
        for (from_date, to_date) in history_windows_since(today, query_from) {
            pages += 1;
            if pages > MAX_NOTICE_PAGES {
                return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
            }
            let url = self.notice_documents_url(account_id, from_date, to_date);
            let (rows, mut next_url) = self.fetch_notice_list_page(session, &url).await?;
            documents.extend(rows);
            while let Some(next) = next_url {
                let (_, key) = notice_continuation(&next, &self.config.base_url)
                    .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
                if !seen_keys.insert(key) {
                    return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
                }
                pages += 1;
                if pages > MAX_NOTICE_PAGES {
                    return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
                }
                let (rows, following) = self.fetch_notice_continuation(session, &next).await?;
                documents.extend(rows);
                next_url = following;
            }
            if documents.len() > MAX_NOTICES {
                return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
            }
        }
        if let Some(since) = since {
            let since = since.format("%Y-%m-%d").to_string();
            documents.retain(|row| row.date.to_string() >= since);
        }
        if documents.is_empty() {
            return Ok(Vec::new());
        }
        let keys: Vec<String> = documents
            .iter()
            .map(|row| format!("{}|{}", row.date, row.title))
            .collect();
        let slots = cache_slots(&self.notice_cache, account_id, &keys).await;
        let downloads: Vec<(String, usize, String)> = documents
            .iter()
            .zip(&slots)
            .filter(|(_, (_, _, cached))| cached.is_none())
            .map(|(row, (key, position, _))| (key.clone(), *position, row.href.clone()))
            .collect();
        let downloaded_count = downloads.len();
        // Cached one by one: a read cut short by a failure or the deadline resumes.
        let results = futures::stream::iter(downloads.into_iter().map(
            |(key, position, href)| async move {
                let pdf = self
                    .fetch_notice_pdf(session, &href)
                    .await
                    .map_err(unreadable_document)?;
                let item = parse_transaction_notice(&pdf).map_err(|err| {
                    tracing::warn!(
                        "BoursoBank securities notice rejected ({}: {})",
                        err.code,
                        err.message
                    );
                    NativeError::new(StatusCode::BAD_GATEWAY, err.code)
                })?;
                if let Some((_, items)) = self
                    .notice_cache
                    .lock()
                    .await
                    .get_mut(account_id)
                    .and_then(|rows| rows.get_mut(&key))
                {
                    items.insert(position, item.clone());
                }
                Ok::<_, NativeError>((key, position, item))
            },
        ))
        .buffer_unordered(NOTICE_DOWNLOAD_CONCURRENCY)
        .collect::<Vec<_>>()
        .await;
        let mut read: HashMap<(String, usize), NoticeOperation> = HashMap::new();
        for result in results {
            let (key, position, item) = result?;
            read.insert((key, position), item);
        }
        let notices: Vec<_> = slots
            .into_iter()
            .filter_map(|(key, position, cached)| cached.or_else(|| read.remove(&(key, position))))
            .collect();
        tracing::info!(
            "BoursoBank securities history: {} notice(s) read ({} downloaded, {} cached, {} page(s))",
            notices.len(),
            downloaded_count,
            notices.len().saturating_sub(downloaded_count),
            pages
        );
        Ok(fingerprint_notices(notices)
            .into_iter()
            .filter_map(|notice| {
                notice.external_id.map(|external_id| MovementTransaction {
                    external_id,
                    date: notice.date.format("%Y-%m-%d").to_string(),
                    amount: notice.amount,
                    description: notice.description,
                    counterparty: None,
                    kind: notice.kind,
                    tx_type: Some(notice.tx_type),
                    isin: Some(notice.isin),
                    quantity: Some(notice.quantity),
                    unit_price: Some(notice.unit_price),
                    fees: Some(notice.fees),
                })
            })
            .collect())
    }

    async fn read_security_notices(
        &self,
        session: &SessionClient,
        entry: &mut AccountPayload,
        account_id: &str,
        since: Option<NaiveDate>,
    ) -> Result<(), NativeError> {
        match self
            .fetch_security_notices(session, account_id, since)
            .await
        {
            Ok(transactions) => {
                entry.transactions = transactions;
                Ok(())
            }
            Err(err) if err.status == StatusCode::UNAUTHORIZED => Err(err),
            Err(err) => {
                let warning = if err.detail == INCOMPLETE {
                    "TRANSACTIONS_INCOMPLETE"
                } else {
                    "TRANSACTIONS_UNAVAILABLE"
                };
                entry.transaction_warning = Some(warning.to_owned());
                tracing::warn!("BoursoBank securities history: {warning} ({})", err.detail);
                Ok(())
            }
        }
    }

    fn life_documents_url(
        &self,
        account_id: &str,
        from_date: NaiveDate,
        to_date: NaiveDate,
        document_types: &[&str],
    ) -> String {
        let mut serializer = url::form_urlencoded::Serializer::new(String::new());
        serializer
            .append_pair("FiltersLifeInsuranceType[accountsKeys][]", account_id)
            .append_pair(
                "FiltersLifeInsuranceType[fromDate]",
                &from_date.format("%d/%m/%Y").to_string(),
            )
            .append_pair(
                "FiltersLifeInsuranceType[toDate]",
                &to_date.format("%d/%m/%Y").to_string(),
            );
        for document_type in document_types {
            serializer.append_pair("FiltersLifeInsuranceType[documentsTypes][]", document_type);
        }
        format!(
            "{}{LIFE_DOCUMENTS_PATH}?{}",
            self.config.base_url.trim_end_matches('/'),
            serializer.finish()
        )
    }

    async fn fetch_life_list_page(
        &self,
        session: &SessionClient,
        url: &str,
    ) -> Result<(Vec<transaction_notices::NoticeRow>, Option<String>), NativeError> {
        let validated = allowed_notice_url(url, &self.config.base_url)
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let response = self
            .send_notice_request(session, validated.as_str(), false)
            .await?;
        if response.status() != StatusCode::OK {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let text = read_text(response).await?;
        parse_life_document_list(&text)
            .map_err(|err| NativeError::new(StatusCode::BAD_GATEWAY, err.code))
    }

    async fn fetch_life_continuation(
        &self,
        session: &SessionClient,
        next_url: &str,
    ) -> Result<(Vec<transaction_notices::NoticeRow>, Option<String>), NativeError> {
        let (url, _) = notice_continuation(next_url, &self.config.base_url)
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let response = self
            .send_notice_request(session, url.as_str(), true)
            .await?;
        if !response.status().is_redirection() {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let location = response
            .headers()
            .get(http::header::LOCATION)
            .and_then(|value| value.to_str().ok())
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let joined = url
            .join(location)
            .map_err(|_| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let target = allowed_notice_url(joined.as_str(), &self.config.base_url)
            .filter(|target| target.path().starts_with("/documents/documents-suite/"))
            .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
        let page = self
            .send_notice_request(session, target.as_str(), true)
            .await?;
        if page.status() != StatusCode::OK {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let text = read_text(page).await?;
        parse_life_document_list(&text)
            .map_err(|err| NativeError::new(StatusCode::BAD_GATEWAY, err.code))
    }

    async fn fetch_life_operation_pdf(
        &self,
        session: &SessionClient,
        href: &str,
    ) -> Result<Vec<u8>, NativeError> {
        if !is_life_amendment_link_on(href, &self.config.base_url) {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let response = self.send_notice_request(session, href, false).await?;
        if response.status() != StatusCode::OK {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        let bytes = response.bytes().await.map_err(http_err)?;
        if bytes.len() > 10_000_000 || !bytes.starts_with(b"%PDF-") {
            return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
        }
        Ok(bytes.to_vec())
    }

    async fn remember_empty_life_walk(&self, account_id: &str, today: NaiveDate) {
        let mut walks = self.empty_life_walks.lock().await;
        evict_when_full(&mut walks, account_id);
        walks.insert(account_id.to_owned(), today);
    }

    async fn fetch_life_operations(
        &self,
        session: &SessionClient,
        account_id: &str,
        since: Option<NaiveDate>,
    ) -> Result<Vec<MovementTransaction>, NativeError> {
        let today = self.today();
        let since = match since {
            Some(since) => Some(since),
            None => self
                .empty_life_walks
                .lock()
                .await
                .get(account_id)
                .and_then(|walked| walked.checked_sub_days(Days::new(EMPTY_WALK_OVERLAP_DAYS))),
        };
        // A window as wide as a full read's is asked, since BoursoBank returns nothing
        // for some narrow ones; rows older than `since` are then not downloaded.
        let query_from = since.and_then(|since| {
            today
                .checked_sub_days(Days::new(HISTORY_WINDOW_DAYS - 1))
                .map(|wide| since.min(wide))
        });
        let mut documents: Vec<transaction_notices::NoticeRow> = Vec::new();
        let mut seen_keys: HashSet<String> = HashSet::new();
        let mut pages = 0usize;
        for (from_date, to_date) in life_history_windows_since(today, query_from) {
            pages += 1;
            if pages > MAX_NOTICE_PAGES {
                return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
            }
            let url = self.life_documents_url(account_id, from_date, to_date, &LIFE_DOCUMENT_TYPES);
            let (rows, mut next_url) = self.fetch_life_list_page(session, &url).await?;
            documents.extend(rows);
            while let Some(next) = next_url {
                let (_, key) = notice_continuation(&next, &self.config.base_url)
                    .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
                if !seen_keys.insert(key) {
                    return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
                }
                pages += 1;
                if pages > MAX_NOTICE_PAGES {
                    return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
                }
                let (rows, following) = self.fetch_life_continuation(session, &next).await?;
                documents.extend(rows);
                next_url = following;
            }
            if documents.len() > MAX_NOTICES {
                return Err(NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE));
            }
        }
        if let Some(since) = since {
            let since = since.format("%Y-%m-%d").to_string();
            documents.retain(|row| row.date.to_string() >= since);
        }
        if documents.is_empty() {
            self.remember_empty_life_walk(account_id, today).await;
            return Ok(Vec::new());
        }
        let keys: Vec<String> = documents
            .iter()
            .map(|row| format!("{}|{}", row.date, row.title))
            .collect();
        let slots = cache_slots(&self.life_cache, account_id, &keys).await;
        let downloads: Vec<(String, usize, String)> = documents
            .iter()
            .zip(&slots)
            .filter(|(_, (_, _, cached))| cached.is_none())
            .map(|(row, (key, position, _))| (key.clone(), *position, row.href.clone()))
            .collect();
        let downloaded_count = downloads.len();
        // Cached one by one: a read cut short by a failure or the deadline resumes.
        let results = futures::stream::iter(downloads.into_iter().map(
            |(key, position, href)| async move {
                let pdf = self
                    .fetch_life_operation_pdf(session, &href)
                    .await
                    .map_err(unreadable_document)?;
                let item = parse_life_document(&pdf).map_err(|err| {
                    tracing::warn!(
                        "BoursoBank life-insurance document rejected ({}: {})",
                        err.code,
                        err.message
                    );
                    NativeError::new(StatusCode::BAD_GATEWAY, err.code)
                })?;
                if let Some((_, items)) = self
                    .life_cache
                    .lock()
                    .await
                    .get_mut(account_id)
                    .and_then(|rows| rows.get_mut(&key))
                {
                    items.insert(position, item.clone());
                }
                Ok::<_, NativeError>((key, position, item))
            },
        ))
        .buffer_unordered(NOTICE_DOWNLOAD_CONCURRENCY)
        .collect::<Vec<_>>()
        .await;
        let mut read: HashMap<(String, usize), Option<LifeOperation>> = HashMap::new();
        for result in results {
            let (key, position, item) = result?;
            read.insert((key, position), item);
        }
        let operations: Vec<_> = slots
            .into_iter()
            .filter_map(|(key, position, cached)| cached.or_else(|| read.remove(&(key, position))))
            .flatten()
            .collect();
        tracing::info!(
            "BoursoBank life-insurance history: {} operation(s) read ({} downloaded, {} cached, {} page(s))",
            operations.len(),
            downloaded_count,
            operations.len().saturating_sub(downloaded_count),
            pages
        );
        if operations.is_empty() {
            self.remember_empty_life_walk(account_id, today).await;
        }
        Ok(fingerprint_life_operations(operations)
            .into_iter()
            .filter_map(|operation| {
                operation
                    .external_id
                    .map(|external_id| MovementTransaction {
                        external_id,
                        date: operation.date.format("%Y-%m-%d").to_string(),
                        amount: operation.amount,
                        description: operation.description,
                        counterparty: None,
                        kind: operation.kind,
                        tx_type: Some("DEPOSIT".to_owned()),
                        isin: None,
                        quantity: None,
                        unit_price: None,
                        fees: None,
                    })
            })
            .collect())
    }

    /// Every situation statement of the contract, walked back window by window. The whole range is
    /// listed each time: the points are only ever added, so none may depend on an earlier sync.
    async fn list_life_statements(
        &self,
        session: &SessionClient,
        account_id: &str,
        today: NaiveDate,
    ) -> Result<BTreeMap<NaiveDate, String>, NativeError> {
        let incomplete = || NativeError::new(StatusCode::BAD_GATEWAY, INCOMPLETE);
        let mut found: BTreeMap<NaiveDate, String> = BTreeMap::new();
        let mut seen_keys: HashSet<String> = HashSet::new();
        let mut pages = 0usize;
        for (index, (from_date, to_date)) in life_statement_windows(today).into_iter().enumerate() {
            let before = found.len();
            let url =
                self.life_documents_url(account_id, from_date, to_date, &[LIFE_STATEMENT_TYPE]);
            let (mut rows, mut next_url) = self.fetch_life_list_page(session, &url).await?;
            loop {
                for row in rows {
                    if let Some(day) = life_statement_date(&row.title)
                        && day < today
                        && is_life_statement_link_on(&row.href, &self.config.base_url)
                    {
                        found.entry(day).or_insert(row.href);
                    }
                }
                let Some(next) = next_url else { break };
                let (_, key) = notice_continuation(&next, &self.config.base_url)
                    .ok_or_else(|| NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED))?;
                pages += 1;
                if !seen_keys.insert(key) || pages > MAX_NOTICE_PAGES {
                    return Err(incomplete());
                }
                (rows, next_url) = self.fetch_life_continuation(session, &next).await?;
            }
            if found.len() == before && index >= RECENT_WINDOWS {
                break;
            }
        }
        Ok(found)
    }

    /// Optional past values: a failure leaves the account and its operations as they are.
    async fn read_life_statements(
        &self,
        session: &SessionClient,
        entry: &mut AccountPayload,
        account_id: &str,
    ) -> Result<(), NativeError> {
        let today = self.today();
        if let Some((walked, points)) = self.statement_walks.lock().await.get(account_id)
            && (today - *walked).num_days() < STATEMENT_WALK_DAYS
        {
            entry.balance_history.clone_from(points);
            return Ok(());
        }
        match self.fetch_life_statements(session, account_id, today).await {
            // Set at the end only: the backend asks no more once it holds past days.
            Ok(points) => {
                let mut walks = self.statement_walks.lock().await;
                evict_when_full(&mut walks, account_id);
                walks.insert(account_id.to_owned(), (today, points.clone()));
                entry.balance_history = points;
            }
            Err(err) if err.status == StatusCode::UNAUTHORIZED => return Err(err),
            Err(err) => tracing::warn!(
                "BoursoBank life-insurance statements: unavailable ({})",
                err.detail
            ),
        }
        Ok(())
    }

    /// Every point, or an error: a statement that could not be downloaded drops them all, while
    /// one that cannot be read is only left out.
    async fn fetch_life_statements(
        &self,
        session: &SessionClient,
        account_id: &str,
        today: NaiveDate,
    ) -> Result<Vec<BalancePointPayload>, NativeError> {
        let mut points = Vec::new();
        let mut rejected = 0usize;
        for (day, href) in self
            .list_life_statements(session, account_id, today)
            .await?
        {
            let cached = self
                .statement_cache
                .lock()
                .await
                .get(account_id)
                .and_then(|statements| statements.get(&day).cloned());
            let statement = match cached {
                Some(statement) => statement,
                None => {
                    let response = self.send_notice_request(session, &href, false).await?;
                    let ok = response.status() == StatusCode::OK;
                    let bytes = response.bytes().await.map_err(http_err)?;
                    if !ok || bytes.len() > 10_000_000 {
                        return Err(NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED));
                    }
                    match parse_life_statement(&bytes) {
                        Ok(statement) if statement.date == day => {
                            let mut cache = self.statement_cache.lock().await;
                            evict_when_full(&mut cache, account_id);
                            cache
                                .entry(account_id.to_owned())
                                .or_default()
                                .insert(day, statement.clone());
                            statement
                        }
                        Ok(_) => {
                            rejected += 1;
                            continue;
                        }
                        Err(err) => {
                            tracing::warn!(
                                "BoursoBank life-insurance statement rejected ({}: {})",
                                err.code,
                                err.message
                            );
                            rejected += 1;
                            continue;
                        }
                    }
                }
            };
            points.push(BalancePointPayload {
                date: statement.date,
                balance_eur: statement.balance,
                invested_eur: statement.invested,
            });
        }
        tracing::info!(
            "BoursoBank life-insurance statements: {} read, {rejected} rejected",
            points.len()
        );
        Ok(points)
    }

    async fn read_life_operations(
        &self,
        session: &SessionClient,
        entry: &mut AccountPayload,
        account_id: &str,
        since: Option<NaiveDate>,
    ) -> Result<(), NativeError> {
        match self.fetch_life_operations(session, account_id, since).await {
            Ok(transactions) => {
                entry.transactions = transactions;
                Ok(())
            }
            Err(err) if err.status == StatusCode::UNAUTHORIZED => Err(err),
            Err(err) => {
                let warning = if err.detail == INCOMPLETE {
                    "TRANSACTIONS_INCOMPLETE"
                } else {
                    "TRANSACTIONS_UNAVAILABLE"
                };
                entry.transaction_warning = Some(warning.to_owned());
                tracing::warn!(
                    "BoursoBank life-insurance history: {warning} ({})",
                    err.detail
                );
                Ok(())
            }
        }
    }

    fn today(&self) -> NaiveDate {
        self.config
            .today_override
            .unwrap_or_else(|| civil_today(SystemClock.now(), self.config.zone))
    }

    async fn read_history(
        &self,
        session: &SessionClient,
        entry: &mut AccountPayload,
        href: &str,
        known: KnownAccount,
    ) {
        if !known.has_iban {
            match self.fetch_iban(session, href).await {
                Ok(Some(iban)) => entry.iban = Some(iban),
                // Fixed code only: the URL and the page carry the account id and the IBAN.
                _ => tracing::warn!("BoursoBank IBAN: IBAN_UNAVAILABLE"),
            }
        }
        let days = if matches!(
            entry.account_type,
            AccountKind::Savings
                | AccountKind::Lep
                | AccountKind::LivretA
                | AccountKind::Ldds
                | AccountKind::LivretJeune
                | AccountKind::Pel
                | AccountKind::Cel
        ) {
            SAVINGS_HISTORY_DAYS
        } else {
            90
        };
        let days = known.transactions_since.map_or(days, |since| {
            days.min((self.today() - since).num_days().max(0))
        });
        match self
            .fetch_operations_with_days(session, href, None, days)
            .await
        {
            Ok((txs, truncated)) => {
                entry.transactions = txs;
                if truncated {
                    entry.transaction_warning = Some("TRANSACTIONS_INCOMPLETE".to_owned());
                    tracing::warn!("BoursoBank transaction history: TRANSACTIONS_INCOMPLETE");
                }
            }
            Err(_) => {
                entry.transaction_warning = Some("TRANSACTIONS_UNAVAILABLE".to_owned());
                tracing::warn!("BoursoBank transaction history: TRANSACTIONS_UNAVAILABLE");
            }
        }
    }

    async fn collect_accounts(
        &self,
        session: &SessionClient,
        known: &HashMap<String, KnownAccount>,
    ) -> Result<AccountsResponse, NativeError> {
        let known_of =
            |entry: &AccountPayload| known.get(&entry.external_id).copied().unwrap_or_default();
        let deadline = Instant::now() + self.config.accounts_history_deadline;

        let mut home = self.home(session).await?;
        if !home.contains(LOGGED_IN_MARKER) {
            return Err(NativeError::new(
                StatusCode::UNAUTHORIZED,
                "SESSION_EXPIRED",
            ));
        }

        let (dashboard_html, switched) = self.dashboard(session).await?;
        if switched {
            home = self.home(session).await?;
        }
        let (raw_api_url, user_hash) = extract_brs_config(&home).map_err(format_err)?;
        let api_url = validate_api_url(&raw_api_url, &self.config.base_url).map_err(format_err)?;

        let (accounts, third_party) = parse_dashboard(&dashboard_html).map_err(format_err)?;
        if third_party > 0 {
            tracing::info!(
                "BoursoBank: skipped {third_party} aggregated third-party account(s) -- out of scope"
            );
        }
        let mut skipped: Vec<SkippedAccount> = (0..third_party)
            .map(|_| SkippedAccount {
                kind: "THIRD_PARTY",
                reason: "OUT_OF_SCOPE",
                external_id: None,
            })
            .collect();

        let mut payloads: Vec<AccountPayload> = Vec::with_capacity(accounts.len());
        let mut history_pending: Vec<(usize, String)> = Vec::new();
        let mut notices_pending: Vec<(usize, String)> = Vec::new();
        let mut life_pending: Vec<(usize, String)> = Vec::new();
        let mut unreadable: usize = 0;

        for account in accounts {
            let mut entry = AccountPayload {
                external_id: format!("bourso_{}", account.id),
                name: account.name,
                account_type: account.kind,
                balance_eur: account.balance_eur,
                cash_balance: None,
                positions: Vec::new(),
                valuation_line_count: None,
                iban: None,
                transactions: Vec::new(),
                transaction_warning: None,
                balance_history: Vec::new(),
                snapshot_complete: true,
            };

            // Each investment account is read and reconciled from a page of its own. An unusable
            // one -- unexpected status, shape or reconciliation -- skips that account rather than
            // failing every other (#1174); the backend keeps its last synced values. An expired
            // session or an outage is the outer error and still ends the sync: those are not
            // about this page.
            let portfolio = match account.kind {
                AccountKind::AssuranceVie => self
                    .fetch_life_insurance(session, &account.href)
                    .await?
                    .map(Portfolio::from),
                AccountKind::Per => self
                    .fetch_per(session, &account.href)
                    .await?
                    .map(Portfolio::from),
                _ if account.section == "trading" => self
                    .fetch_trading_account(session, &api_url, &user_hash, &account.id)
                    .await?
                    .map(Portfolio::from),
                _ => {
                    history_pending.push((payloads.len(), account.href));
                    payloads.push(entry);
                    continue;
                }
            };
            let portfolio = portfolio.and_then(|portfolio| {
                guard_symbol_collisions(&portfolio.positions)?;
                Ok(portfolio)
            });
            match portfolio {
                Ok(portfolio) => {
                    entry.balance_eur = portfolio.total_eur;
                    entry.cash_balance = Some(portfolio.cash_eur);
                    entry.positions = portfolio.positions;
                    entry.valuation_line_count = portfolio.valuation_line_count;
                    if matches!(account.kind, AccountKind::Pea | AccountKind::CompteTitres) {
                        notices_pending.push((payloads.len(), account.id.clone()));
                    } else if account.kind == AccountKind::AssuranceVie {
                        life_pending.push((payloads.len(), account.id.clone()));
                    }
                }
                Err(exc) => {
                    let short = &account.id[..account.id.len().min(8)];
                    // The message carries the failing check, never an amount.
                    tracing::warn!(
                        "BoursoBank: {:?} {short}… unreadable, skipped ({}: {})",
                        account.kind,
                        exc.code,
                        exc.message
                    );
                    unreadable += 1;
                    skipped.push(SkippedAccount {
                        kind: if account.kind == AccountKind::Per {
                            "PER_UNREADABLE"
                        } else {
                            "ACCOUNT_UNREADABLE"
                        },
                        reason: exc.code,
                        external_id: Some(entry.external_id),
                    });
                    continue;
                }
            }
            payloads.push(entry);
        }

        if unreadable > 0 {
            tracing::warn!(
                "BoursoBank: skipped {unreadable} unreadable account(s); they keep their last synced values"
            );
        }

        // Second pass: optional IBAN + movement history bounded by the overall deadline.
        let mut unread: usize = 0;
        for (idx, href) in history_pending {
            let now = Instant::now();
            if now < deadline {
                let remaining = deadline.saturating_duration_since(now);
                let timed = tokio::time::timeout(remaining, {
                    let known = known_of(&payloads[idx]);
                    self.read_history(session, &mut payloads[idx], &href, known)
                })
                .await;
                if timed.is_ok() {
                    continue;
                }
            }
            payloads[idx].transaction_warning = Some("TRANSACTIONS_UNAVAILABLE".to_owned());
            unread += 1;
        }
        for (idx, account_id) in notices_pending {
            let now = Instant::now();
            if now < deadline {
                let remaining = deadline.saturating_duration_since(now);
                match tokio::time::timeout(remaining, {
                    let since = known_of(&payloads[idx]).transactions_since;
                    self.read_security_notices(session, &mut payloads[idx], &account_id, since)
                })
                .await
                {
                    Ok(Ok(())) => continue,
                    Ok(Err(err)) => return Err(err),
                    Err(_) => {}
                }
            }
            payloads[idx].transaction_warning = Some("TRANSACTIONS_UNAVAILABLE".to_owned());
            unread += 1;
        }
        for (idx, account_id) in &life_pending {
            let (idx, account_id) = (*idx, account_id.as_str());
            let now = Instant::now();
            if now < deadline {
                let remaining = deadline.saturating_duration_since(now);
                match tokio::time::timeout(remaining, {
                    let since = known_of(&payloads[idx]).transactions_since;
                    self.read_life_operations(session, &mut payloads[idx], account_id, since)
                })
                .await
                {
                    Ok(Ok(())) => continue,
                    Ok(Err(err)) => return Err(err),
                    Err(_) => {}
                }
            }
            payloads[idx].transaction_warning = Some("TRANSACTIONS_UNAVAILABLE".to_owned());
            unread += 1;
        }
        for (idx, account_id) in life_pending {
            if known_of(&payloads[idx]).has_balance_history {
                continue;
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                break;
            }
            match tokio::time::timeout(
                remaining,
                self.read_life_statements(session, &mut payloads[idx], &account_id),
            )
            .await
            {
                Ok(Ok(())) => {}
                Ok(Err(err)) => return Err(err),
                Err(_) => break,
            }
        }
        if unread > 0 {
            tracing::warn!(
                "BoursoBank transaction history: deadline reached, {unread} account(s) without history"
            );
        }

        let unresolved: usize = payloads
            .iter()
            .flat_map(|e| e.positions.iter())
            .filter(|p| p.isin.is_none())
            .count();
        if unresolved > 0 {
            tracing::info!("BoursoBank: {unresolved} instrument(s) kept their symbol as ticker");
        }

        for entry in &payloads {
            entry.validate()?;
        }

        Ok(AccountsResponse {
            accounts: payloads,
            skipped,
        })
    }
}

struct AppPushChallenge {
    api_url: String,
    user_hash: String,
    resource_id: String,
    form_state: String,
    validation_token: String,
}

fn format_err(exc: AccountsFormatError) -> NativeError {
    tracing::warn!(
        "BoursoBank payload rejected (code={}): {}",
        exc.code,
        exc.message
    );
    NativeError::new(StatusCode::BAD_GATEWAY, exc.code)
}

async fn read_text(response: reqwest::Response) -> Result<String, NativeError> {
    common::read_capped_text(response, common::MAX_RESPONSE_BYTES)
        .await
        .map_err(|err| match err {
            common::ReadBodyError::Transport(e) => http_err(e),
            common::ReadBodyError::TooLarge { limit } => {
                tracing::warn!("BoursoBank upstream response exceeded {limit} bytes");
                NativeError::new(StatusCode::BAD_GATEWAY, FORMAT_CHANGED)
            }
        })
}

fn http_err(err: reqwest::Error) -> NativeError {
    tracing::warn!(
        "BoursoBank upstream HTTP request failed (timeout={}, connect={})",
        err.is_timeout(),
        err.is_connect()
    );
    NativeError::request_failed(&err)
}

#[cfg(test)]
mod civil_day_tests {
    use chrono::TimeZone;

    use super::*;

    #[test]
    fn the_movement_window_ends_on_the_app_day_not_the_container_day() {
        // 00:30 in Paris on 1 March is still 28 February in UTC.
        let now = Utc.with_ymd_and_hms(2026, 2, 28, 23, 30, 0).unwrap();
        assert_eq!(
            civil_today(now, chrono_tz::Europe::Paris),
            NaiveDate::from_ymd_opt(2026, 3, 1).unwrap()
        );
        assert_eq!(
            civil_today(now, chrono_tz::UTC),
            NaiveDate::from_ymd_opt(2026, 2, 28).unwrap()
        );
    }
}
