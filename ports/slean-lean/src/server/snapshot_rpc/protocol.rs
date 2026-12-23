//! The snapshot protocol's method names, parameters and results as JSON (spec 032 FR1-FR4). The parameters are Lean's
//! `Json`, as its parser read them.

use crate::data::data::json::{self as j, field, jarr, jnat, jobj, jstr};
use lean_obj::{Int, Nat};
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{
    Json, JsonApi as _, JsonNumber, JsonNumberApi as _, JsonView,
};

fn text(v: &Json) -> Option<String> {
    j::as_text(v).map(str::to_string)
}

/// An array of strings.
fn texts(v: Option<Json>) -> Option<Vec<String>> {
    match v?.view() {
        JsonView::Arr { elems } => elems.iter().map(text).collect(),
        _ => None,
    }
}

/// The protocol version `snapshotPing` reports; bumped on incompatible changes.
pub const PROTOCOL_VERSION: u64 = 1;

pub const PING: &str = "$/slean/snapshotPing";
pub const CAPTURE: &str = "$/slean/snapshotCapture";
pub const BRANCH: &str = "$/slean/snapshotBranch";
pub const RELEASE: &str = "$/slean/snapshotRelease";

/// Every method of the protocol.
pub const METHODS: [&str; 4] = [PING, CAPTURE, BRANCH, RELEASE];

/// Whether `method` is one of the protocol's methods.
pub fn is_snapshot_method(method: &str) -> bool {
    METHODS.contains(&method)
}

/// The document a request is about: `textDocument.uri` (the LSP convention) or `uri`.
pub fn uri_of(params: &Json) -> Option<String> {
    let uri = field(params, "textDocument").and_then(|d| field(&d, "uri"));
    text(&uri.or_else(|| field(params, "uri"))?)
}

fn nat_field(params: &Json, key: &str) -> Result<Option<u64>, String> {
    let Some(v) = field(params, key) else {
        return Ok(None);
    };
    let n = match j::get_nat_q(v).view() {
        ExceptView::Ok { a0 } => a0.to_u64(),
        ExceptView::Error { .. } => None,
    };
    n.map(Some)
        .ok_or_else(|| format!("`{key}` must be a non-negative integer"))
}

fn bool_field(params: &Json, key: &str, default: bool) -> Result<bool, String> {
    match field(params, key).as_ref().map(|v| v.view()) {
        None => Ok(default),
        Some(JsonView::Bool { b }) => Ok(b),
        Some(_) => Err(format!("`{key}` must be a boolean")),
    }
}

fn str_field(params: &Json, key: &str) -> Result<String, String> {
    let v = field(params, key).and_then(|v| text(&v));
    v.ok_or_else(|| format!("`{key}` must be a string"))
}

/// `snapshotCapture`'s parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CaptureParams {
    /// LSP position: 0-based line, UTF-16 column.
    pub line: u64,
    pub character: u64,
    /// How long to wait for the file's elaboration to reach the position.
    pub timeout_ms: Option<u64>,
}

/// Parses `{line, character}` or `{position: {line, character}}`, plus `timeoutMs`.
pub fn parse_capture(params: &Json) -> Result<CaptureParams, String> {
    let at = match field(params, "position") {
        Some(p) if matches!(p.view(), JsonView::Obj { .. }) => p,
        _ => params.clone(),
    };
    let line = nat_field(&at, "line")?.ok_or("`line` is required")?;
    let character = nat_field(&at, "character")?.ok_or("`character` is required")?;
    Ok(CaptureParams {
        line,
        character,
        timeout_ms: nat_field(params, "timeoutMs")?,
    })
}

/// `snapshotBranch`'s parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchParams {
    pub snapshot_id: String,
    pub candidates: Vec<String>,
    /// Evaluate the candidates on several threads (default) or one after another.
    pub parallel: bool,
    /// The most threads to use; default: the machine's parallelism.
    pub max_parallel: Option<u64>,
    /// Wall-clock limit per candidate, in milliseconds.
    pub timeout_ms: Option<u64>,
    /// Heartbeat limit per candidate, in thousands (the `maxHeartbeats` option's unit).
    pub max_heartbeats: Option<u64>,
    /// Re-check closed proofs with the kernel (default).
    pub kernel_check: bool,
    /// Store a child snapshot for each candidate that leaves goals (default).
    pub keep_children: bool,
    /// Run the candidates on this goal of the snapshot alone (0-based); default: on all its
    /// goals, as the next tactic of the block.
    pub goal_index: Option<u64>,
}

/// Parses `snapshotBranch`'s parameters.
pub fn parse_branch(params: &Json) -> Result<BranchParams, String> {
    let candidates =
        texts(field(params, "candidates")).ok_or("`candidates` must be an array of strings")?;
    Ok(BranchParams {
        snapshot_id: str_field(params, "snapshotId")?,
        candidates,
        parallel: bool_field(params, "parallel", true)?,
        max_parallel: nat_field(params, "maxParallel")?,
        timeout_ms: nat_field(params, "timeoutMs")?,
        max_heartbeats: nat_field(params, "maxHeartbeats")?,
        kernel_check: bool_field(params, "kernelCheck", true)?,
        keep_children: bool_field(params, "keepChildren", true)?,
        goal_index: nat_field(params, "goalIndex")?,
    })
}

/// `snapshotRelease`'s parameters: the ids to free, or every snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReleaseParams {
    Ids(Vec<String>),
    All,
}

/// Parses `{snapshotIds: [...]}` or `{all: true}`.
pub fn parse_release(params: &Json) -> Result<ReleaseParams, String> {
    if bool_field(params, "all", false)? {
        return Ok(ReleaseParams::All);
    }
    let ids = field(params, "snapshotIds");
    match ids.as_ref().map(|v| v.view()) {
        Some(JsonView::Arr { .. }) => texts(ids)
            .map(ReleaseParams::Ids)
            .ok_or_else(|| "`snapshotIds` must be an array of strings".to_string()),
        _ => Err("`snapshotIds` (an array of strings) or `all: true` is required".into()),
    }
}

/// The threads a branch request uses: one when sequential, else at most `max_parallel` (or the
/// machine's parallelism) and at most one per candidate.
pub fn branch_threads(p: &BranchParams, available: usize) -> usize {
    if !p.parallel || p.candidates.len() <= 1 {
        return 1;
    }
    let cap = p
        .max_parallel
        .map(|n| n as usize)
        .unwrap_or(available)
        .max(1);
    cap.min(p.candidates.len())
}

/// One message a candidate logged, as reported.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MessageOut {
    /// `error`, `warning` or `information`.
    pub severity: &'static str,
    /// Lean's position in the candidate text: 1-based line, 0-based codepoint column.
    pub line: u64,
    pub column: u64,
    pub text: String,
}

/// One candidate's outcome.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct CandidateOut {
    pub candidate: String,
    pub ok: bool,
    pub closed: bool,
    pub remaining_goals: Vec<String>,
    pub child_snapshot_id: Option<String>,
    pub messages: Vec<MessageOut>,
    pub error: Option<String>,
    pub kernel_checked: Option<bool>,
    /// A closed candidate's axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
    pub axioms: Option<Vec<String>>,
    pub elapsed: std::time::Duration,
}

/// A duration in milliseconds, to the microsecond.
pub fn ms(d: std::time::Duration) -> Json {
    let micros = Nat::from_u64(u64::try_from(d.as_micros()).unwrap_or(u64::MAX));
    Json::num(JsonNumber::mk(Int::of_nat(&micros), Nat::small(3)))
}

/// These strings, as an array.
pub fn jstrs(texts: &[impl AsRef<str>]) -> Json {
    jarr(texts.iter().map(|t| jstr(t.as_ref())).collect())
}

impl CandidateOut {
    pub fn to_json(&self) -> Json {
        let message = |m: &MessageOut| {
            jobj(vec![
                ("severity", jstr(m.severity)),
                ("line", jnat(Nat::from_u64(m.line))),
                ("column", jnat(Nat::from_u64(m.column))),
                ("text", jstr(&m.text)),
            ])
        };
        let mut fields = vec![
            ("candidate", jstr(&self.candidate)),
            ("ok", Json::bool(self.ok)),
            ("closed", Json::bool(self.closed)),
            ("remainingGoals", jstrs(&self.remaining_goals)),
            (
                "messages",
                jarr(self.messages.iter().map(message).collect()),
            ),
            ("elapsedMs", ms(self.elapsed)),
        ];
        let more = [
            (
                "childSnapshotId",
                self.child_snapshot_id.as_deref().map(jstr),
            ),
            ("error", self.error.as_deref().map(jstr)),
            ("kernelChecked", self.kernel_checked.map(Json::bool)),
            ("axioms", self.axioms.as_deref().map(jstrs)),
        ];
        fields.extend(more.into_iter().filter_map(|(k, v)| Some((k, v?))));
        jobj(fields)
    }
}
