//! spec 031 FR66: the lake side of `lean --lake-worker`'s protocol. The module is included on its
//! own (std, serde_json and slean-config only), so this test needs no Lean runtime.

#[allow(dead_code)]
#[path = "../src/build/lake_workers.rs"]
mod lake_workers;

use lake_workers::{Answer, answer, request};

/// spec 031 FR66: a request carries the command line, the directory and the variables; an
/// answer is the exit code, the outputs' lengths and whether the worker retires, or a decline, for
/// its request only.
#[test]
fn requests_and_answers_are_one_json_line_each() {
    let r = request(
        7,
        &["-o".into(), "A.slean".into(), "A.lean".into()],
        "/w",
        &[("LEAN_PATH".into(), "/l".into())],
    );
    let v: serde_json::Value = serde_json::from_str(&r).unwrap();
    assert_eq!(v["id"], 7);
    assert_eq!(v["argv"][2], "A.lean");
    assert_eq!(v["cwd"], "/w");
    assert_eq!(v["env"][0][1], "/l");
    assert_eq!(
        answer(r#"{"id": 7, "exit": 1, "stdout": 3, "stderr": 0}"#, 7),
        Some(Answer::Ran {
            exit: 1,
            stdout: 3,
            stderr: 0,
            retire: false
        })
    );
    // A worker past its memory budget ends after its answer.
    assert_eq!(
        answer(
            r#"{"id": 7, "exit": 0, "stdout": 0, "stderr": 0, "retire": true}"#,
            7
        ),
        Some(Answer::Ran {
            exit: 0,
            stdout: 0,
            stderr: 0,
            retire: true
        })
    );
    assert_eq!(
        answer(r#"{"id": 7, "declined": "x"}"#, 7),
        Some(Answer::Declined)
    );
    assert_eq!(
        answer(r#"{"id": 8, "exit": 0, "stdout": 0, "stderr": 0}"#, 7),
        None
    );
    assert_eq!(answer("not json", 7), None);
}
