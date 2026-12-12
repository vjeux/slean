//! The snapshot protocol's method names, parameters and results as JSON (spec 032 FR1-FR4):
//! plain Rust over `serde_json`, so parsing and encoding are tested without a Lean runtime.

use serde_json::{Map, Value, json};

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
pub fn uri_of(params: &Value) -> Option<String> {
    params
        .get("textDocument")
        .and_then(|d| d.get("uri"))
        .or_else(|| params.get("uri"))
        .and_then(Value::as_str)
        .map(str::to_string)
}

fn nat_field(params: &Value, key: &str) -> Result<Option<u64>, String> {
    match params.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("`{key}` must be a non-negative integer")),
    }
}

fn bool_field(params: &Value, key: &str, default: bool) -> Result<bool, String> {
    match params.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(Value::Bool(b)) => Ok(*b),
        Some(_) => Err(format!("`{key}` must be a boolean")),
    }
}

fn str_field(params: &Value, key: &str) -> Result<String, String> {
    params
        .get(key)
        .and_then(Value::as_str)
        .map(str::to_string)
        .ok_or_else(|| format!("`{key}` must be a string"))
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
pub fn parse_capture(params: &Value) -> Result<CaptureParams, String> {
    let at = match params.get("position") {
        Some(p) if p.is_object() => p,
        _ => params,
    };
    let line = nat_field(at, "line")?.ok_or("`line` is required")?;
    let character = nat_field(at, "character")?.ok_or("`character` is required")?;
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
pub fn parse_branch(params: &Value) -> Result<BranchParams, String> {
    let candidates = match params.get("candidates") {
        Some(Value::Array(cs)) => cs
            .iter()
            .map(|c| {
                c.as_str()
                    .map(str::to_string)
                    .ok_or_else(|| "`candidates` must be an array of strings".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?,
        _ => return Err("`candidates` must be an array of strings".into()),
    };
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
pub fn parse_release(params: &Value) -> Result<ReleaseParams, String> {
    if bool_field(params, "all", false)? {
        return Ok(ReleaseParams::All);
    }
    match params.get("snapshotIds") {
        Some(Value::Array(ids)) => ids
            .iter()
            .map(|i| {
                i.as_str()
                    .map(str::to_string)
                    .ok_or_else(|| "`snapshotIds` must be an array of strings".to_string())
            })
            .collect::<Result<Vec<_>, _>>()
            .map(ReleaseParams::Ids),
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
    pub elapsed_ms: f64,
}

/// A duration in milliseconds, rounded to microseconds.
pub fn ms(d: std::time::Duration) -> f64 {
    (d.as_secs_f64() * 1e6).round() / 1e3
}

impl CandidateOut {
    pub fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("candidate".into(), json!(self.candidate));
        m.insert("ok".into(), json!(self.ok));
        m.insert("closed".into(), json!(self.closed));
        m.insert("remainingGoals".into(), json!(self.remaining_goals));
        if let Some(id) = &self.child_snapshot_id {
            m.insert("childSnapshotId".into(), json!(id));
        }
        m.insert(
            "messages".into(),
            Value::Array(
                self.messages
                    .iter()
                    .map(|msg| {
                        json!({
                            "severity": msg.severity,
                            "line": msg.line,
                            "column": msg.column,
                            "text": msg.text,
                        })
                    })
                    .collect(),
            ),
        );
        if let Some(e) = &self.error {
            m.insert("error".into(), json!(e));
        }
        if let Some(k) = self.kernel_checked {
            m.insert("kernelChecked".into(), json!(k));
        }
        if let Some(a) = &self.axioms {
            m.insert("axioms".into(), json!(a));
        }
        m.insert("elapsedMs".into(), json!(self.elapsed_ms));
        Value::Object(m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR1: the protocol's four methods, and nothing else, are snapshot methods.
    #[test]
    fn snapshot_protocol_methods() {
        for m in METHODS {
            assert!(is_snapshot_method(m));
        }
        assert!(!is_snapshot_method("$/slean/snapshot"));
        assert!(!is_snapshot_method("$/lean/plainGoal"));
    }

    /// spec 032 FR6: the document comes from `textDocument.uri` or `uri`.
    #[test]
    fn snapshot_protocol_uri() {
        assert_eq!(
            uri_of(&json!({"textDocument": {"uri": "file:///a.lean"}})).as_deref(),
            Some("file:///a.lean")
        );
        assert_eq!(
            uri_of(&json!({"uri": "file:///b.lean"})).as_deref(),
            Some("file:///b.lean")
        );
        assert_eq!(uri_of(&json!({"snapshotId": "x"})), None);
    }

    /// spec 032 FR2: capture takes a position flat or nested, and an optional timeout.
    #[test]
    fn snapshot_protocol_capture_params() {
        let p = parse_capture(&json!({"uri": "u", "line": 3, "character": 4})).unwrap();
        assert_eq!(
            p,
            CaptureParams {
                line: 3,
                character: 4,
                timeout_ms: None
            }
        );
        let p = parse_capture(
            &json!({"textDocument": {"uri": "u"}, "position": {"line": 1, "character": 0}, "timeoutMs": 500}),
        )
        .unwrap();
        assert_eq!((p.line, p.character, p.timeout_ms), (1, 0, Some(500)));
        assert!(parse_capture(&json!({"line": 1})).is_err());
        assert!(parse_capture(&json!({"line": -1, "character": 0})).is_err());
    }

    /// spec 032 FR3: branch parameters, their defaults and their errors.
    #[test]
    fn snapshot_protocol_branch_params() {
        let p =
            parse_branch(&json!({"snapshotId": "s1", "candidates": ["simp", "omega"]})).unwrap();
        assert_eq!(p.snapshot_id, "s1");
        assert_eq!(p.candidates, vec!["simp", "omega"]);
        assert!(p.parallel && p.kernel_check && p.keep_children);
        assert_eq!(
            (p.max_parallel, p.timeout_ms, p.max_heartbeats, p.goal_index),
            (None, None, None, None)
        );
        let p = parse_branch(&json!({
            "snapshotId": "s1", "candidates": [], "parallel": false, "maxParallel": 3,
            "timeoutMs": 1000, "maxHeartbeats": 50, "kernelCheck": false, "keepChildren": false,
            "goalIndex": 2
        }))
        .unwrap();
        assert!(!p.parallel && !p.kernel_check && !p.keep_children);
        assert_eq!(
            (p.max_parallel, p.timeout_ms, p.max_heartbeats, p.goal_index),
            (Some(3), Some(1000), Some(50), Some(2))
        );
        assert!(parse_branch(&json!({"candidates": ["rfl"]})).is_err());
        assert!(parse_branch(&json!({"snapshotId": "s", "candidates": [1]})).is_err());
        assert!(
            parse_branch(&json!({"snapshotId": "s", "candidates": ["rfl"], "parallel": 1}))
                .is_err()
        );
    }

    /// spec 032 FR3: the thread count of a branch request.
    #[test]
    fn snapshot_protocol_branch_threads() {
        let mut p =
            parse_branch(&json!({"snapshotId": "s", "candidates": ["a", "b", "c"]})).unwrap();
        assert_eq!(branch_threads(&p, 30), 3);
        assert_eq!(branch_threads(&p, 2), 2);
        p.max_parallel = Some(1);
        assert_eq!(branch_threads(&p, 30), 1);
        p.max_parallel = Some(0);
        assert_eq!(branch_threads(&p, 30), 1);
        p.max_parallel = None;
        p.parallel = false;
        assert_eq!(branch_threads(&p, 30), 1);
    }

    /// spec 032 FR4: release takes ids or `all`.
    #[test]
    fn snapshot_protocol_release_params() {
        assert_eq!(
            parse_release(&json!({"snapshotIds": ["a", "b"]})).unwrap(),
            ReleaseParams::Ids(vec!["a".into(), "b".into()])
        );
        assert_eq!(
            parse_release(&json!({"all": true})).unwrap(),
            ReleaseParams::All
        );
        assert!(parse_release(&json!({})).is_err());
        assert!(parse_release(&json!({"snapshotIds": [3]})).is_err());
    }

    /// spec 032 FR3: a candidate's result fields, optional ones omitted when absent.
    #[test]
    fn snapshot_protocol_candidate_json() {
        let c = CandidateOut {
            candidate: "simp".into(),
            ok: true,
            closed: false,
            remaining_goals: vec!["⊢ True".into()],
            child_snapshot_id: Some("s2".into()),
            messages: vec![MessageOut {
                severity: "warning",
                line: 1,
                column: 0,
                text: "w".into(),
            }],
            error: None,
            kernel_checked: None,
            axioms: None,
            elapsed_ms: 1.5,
        };
        let j = c.to_json();
        assert_eq!(j["childSnapshotId"], "s2");
        assert_eq!(j["remainingGoals"][0], "⊢ True");
        assert_eq!(j["messages"][0]["severity"], "warning");
        assert!(j.get("error").is_none() && j.get("kernelChecked").is_none());
    }
}
