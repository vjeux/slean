//! Unit tests of `slean_lean::server::snapshot_rpc::protocol`, moved from `src/server/snapshot_rpc/protocol.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use slean_lean::server::snapshot_rpc::protocol::*;

mod tests {
    use super::*;

    /// A request's parameters, as Lean's parser reads them.
    fn lean(text: &str) -> lean_types::lean::data::json::basic::Json {
        let mut p = slean_base::json::P::of_text(text, 0);
        slean_lean::data::data::json_parse::value(&mut p).unwrap()
    }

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
            uri_of(&lean(r#"{"textDocument": {"uri": "file:///a.lean"}}"#)).as_deref(),
            Some("file:///a.lean")
        );
        assert_eq!(
            uri_of(&lean(r#"{"uri": "file:///b.lean"}"#)).as_deref(),
            Some("file:///b.lean")
        );
        assert_eq!(uri_of(&lean(r#"{"snapshotId": "x"}"#)), None);
    }

    /// spec 032 FR2: capture takes a position flat or nested, and an optional timeout.
    #[test]
    fn snapshot_protocol_capture_params() {
        let p = parse_capture(&lean(r#"{"uri": "u", "line": 3, "character": 4}"#)).unwrap();
        assert_eq!(
            p,
            CaptureParams {
                line: 3,
                character: 4,
                timeout_ms: None
            }
        );
        let p = parse_capture(
            &lean(r#"{"textDocument": {"uri": "u"}, "position": {"line": 1, "character": 0}, "timeoutMs": 500}"#),
        )
        .unwrap();
        assert_eq!((p.line, p.character, p.timeout_ms), (1, 0, Some(500)));
        assert!(parse_capture(&lean(r#"{"line": 1}"#)).is_err());
        assert!(parse_capture(&lean(r#"{"line": -1, "character": 0}"#)).is_err());
    }

    /// spec 032 FR3: branch parameters, their defaults and their errors.
    #[test]
    fn snapshot_protocol_branch_params() {
        let p = parse_branch(&lean(
            r#"{"snapshotId": "s1", "candidates": ["simp", "omega"]}"#,
        ))
        .unwrap();
        assert_eq!(p.snapshot_id, "s1");
        assert_eq!(p.candidates, vec!["simp", "omega"]);
        assert!(p.parallel && p.kernel_check && p.keep_children);
        assert_eq!(
            (p.max_parallel, p.timeout_ms, p.max_heartbeats, p.goal_index),
            (None, None, None, None)
        );
        let p = parse_branch(&lean(r#"{ "snapshotId": "s1", "candidates": [], "parallel": false, "maxParallel": 3, "timeoutMs": 1000, "maxHeartbeats": 50, "kernelCheck": false, "keepChildren": false, "goalIndex": 2 }"#))
        .unwrap();
        assert!(!p.parallel && !p.kernel_check && !p.keep_children);
        assert_eq!(
            (p.max_parallel, p.timeout_ms, p.max_heartbeats, p.goal_index),
            (Some(3), Some(1000), Some(50), Some(2))
        );
        assert!(parse_branch(&lean(r#"{"candidates": ["rfl"]}"#)).is_err());
        assert!(parse_branch(&lean(r#"{"snapshotId": "s", "candidates": [1]}"#)).is_err());
        assert!(
            parse_branch(&lean(
                r#"{"snapshotId": "s", "candidates": ["rfl"], "parallel": 1}"#
            ))
            .is_err()
        );
    }

    /// spec 032 FR3: the thread count of a branch request.
    #[test]
    fn snapshot_protocol_branch_threads() {
        let mut p = parse_branch(&lean(
            r#"{"snapshotId": "s", "candidates": ["a", "b", "c"]}"#,
        ))
        .unwrap();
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
            parse_release(&lean(r#"{"snapshotIds": ["a", "b"]}"#)).unwrap(),
            ReleaseParams::Ids(vec!["a".into(), "b".into()])
        );
        assert_eq!(
            parse_release(&lean(r#"{"all": true}"#)).unwrap(),
            ReleaseParams::All
        );
        assert!(parse_release(&lean(r#"{}"#)).is_err());
        assert!(parse_release(&lean(r#"{"snapshotIds": [3]}"#)).is_err());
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
            elapsed: std::time::Duration::from_micros(1500),
        };
        let text = |c: &CandidateOut| slean_lean::data::data::json::compress(c.to_json());
        assert_eq!(
            text(&c).as_str(),
            r#"{"candidate":"simp","childSnapshotId":"s2","closed":false,"elapsedMs":1.5,"messages":[{"column":0,"line":1,"severity":"warning","text":"w"}],"ok":true,"remainingGoals":["⊢ True"]}"#
        );
        let whole = CandidateOut {
            error: Some("e".into()),
            kernel_checked: Some(true),
            axioms: Some(vec!["a".into()]),
            ..CandidateOut::default()
        };
        assert_eq!(
            text(&whole).as_str(),
            r#"{"axioms":["a"],"candidate":"","closed":false,"elapsedMs":0,"error":"e","kernelChecked":true,"messages":[],"ok":false,"remainingGoals":[]}"#
        );
    }
}
