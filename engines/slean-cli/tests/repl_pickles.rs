//! `slean repl` saves a session's environments and proof states and reads them back (spec 034 FR3). On
//! slean's toolchain.

use serde_json::{Value, json};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

/// The answers of a REPL in `dir` to `requests`, which it must all give, ending with exit code 0.
fn session(toolchain: &Path, dir: &Path, requests: &[Value]) -> Vec<Value> {
    let mut child = Command::new(toolchain.join("bin/repl"))
        .current_dir(dir)
        .env_remove("SLEAN_REPL_SERVER")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let text: String = requests.iter().map(|r| format!("{r}\n\n")).collect();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let said = String::from_utf8(out.stderr).unwrap();
    assert_eq!((out.status.code(), said.as_str()), (Some(0), ""));
    let answers: Vec<Value> = String::from_utf8(out.stdout)
        .unwrap()
        .split("\n\n")
        .filter(|a| !a.trim().is_empty())
        .map(|a| serde_json::from_str(a).unwrap())
        .collect();
    assert_eq!(answers.len(), requests.len(), "{answers:?}");
    answers
}

/// spec 034 FR3, spec 017 FR46: what one session saved, another goes on from, whatever the file's name:
/// a definition, a theorem proved with `sorry` and its proof state, and a derived fact an earlier command
/// put in place of an equation, which stays the axiom it is. (Until Dec 22, 2026 `pickleTo` a name not
/// ending in `.olean` ended the session with an error.)
#[test]
fn a_session_goes_on_from_what_another_saved() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-pickles-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let fact = "Lean.Name.isPrefixOf.eq_1";
    for (env, proof, pack) in [
        ("env.pickle", "proof.pickle", true),
        ("env", "proof.slean", true),
        ("env.olean", "proof.olean", false),
    ] {
        let saved = session(
            &toolchain,
            &dir,
            &[
                json!({"cmd": "import Lean\ndef x := 41\ntheorem t (n : Nat) : n + 0 = n := by sorry"}),
                json!({"env": 0, "cmd": format!("open Lean Meta in\nrun_meta realizeConst ``Name.isPrefixOf \
                    `{fact} do\n  addDecl <| .axiomDecl {{ name := `{fact}, levelParams := [], \
                    type := mkConst ``False, isUnsafe := false }}")}),
                json!({"pickleTo": env, "env": 1}),
                json!({"pickleTo": proof, "proofState": 0}),
            ],
        );
        assert_eq!(saved[2], json!({"env": 1}), "{env}");
        for f in [env, proof] {
            let bytes = std::fs::read(dir.join(f)).unwrap();
            assert_eq!(bytes.starts_with(b"SLEANPK"), pack, "{f}");
        }
        let after = session(
            &toolchain,
            &dir,
            &[
                json!({"unpickleEnvFrom": env}),
                json!({"env": 0, "cmd": "#check x\nexample : x = 41 := rfl\n#print axioms t"}),
                json!({"env": 0, "cmd": format!("theorem w : 1 = 2 := {fact}.elim"),
                    "slean": {"cheatCheck": true}}),
                json!({"unpickleProofStateFrom": proof, "env": 0}),
                json!({"tactic": "simp", "proofState": 0}),
                json!({"unpickleProofStateFrom": proof}),
                json!({"tactic": "exact absurd rfl (by assumption)", "proofState": 2}),
            ],
        );
        assert_eq!(after[0], json!({"env": 0}), "{env}");
        assert_eq!(after[1]["messages"][0]["data"], "x : Nat", "{env}");
        assert_eq!(
            after[1]["messages"][1]["data"],
            "'t' depends on axioms: [sorryAx]"
        );
        assert_eq!(after[2]["slean"]["axioms"], json!([fact]), "{}", after[2]);
        assert_eq!(after[4]["goals"], json!([]), "{}", after[4]);
        let wrong = after[6]["message"].as_str().unwrap();
        assert!(wrong.starts_with("Lean error:"), "{wrong}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
