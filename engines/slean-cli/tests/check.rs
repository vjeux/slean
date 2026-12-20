//! `slean check FILE.ndjson` is slean-kcheck's command line (spec 014 FR26): its options reach the
//! export reader and the checker as `slean-kcheck`'s do.

use std::process::Command;

/// Axioms `T : Prop` and `t : T`, a theorem `th : T := t`, and a theorem `uses : T := th`.
const EXPORT: &str = r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":0,"str":"t"}}
{"in":3,"str":{"pre":0,"str":"th"}}
{"in":4,"str":{"pre":0,"str":"uses"}}
{"ie":0,"sort":0}
{"const":{"name":1,"us":[]},"ie":1}
{"const":{"name":2,"us":[]},"ie":2}
{"const":{"name":3,"us":[]},"ie":3}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":2}}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":3}}
"#;

/// `slean check` of the export with `args`: its exit code, standard
/// output and standard error.
fn check(args: &[&str]) -> (i32, String, String) {
    let dir = std::env::temp_dir().join(format!("slean-check-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    let path = dir.join("thm.ndjson");
    std::fs::write(&path, EXPORT).expect("the export");
    let mut c = Command::new(env!("CARGO_BIN_EXE_slean"));
    c.arg("check")
        .arg(&path)
        .args(args)
        .env_remove("SLEAN_TUNE");
    let out = c.output().expect("run slean check");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// spec 014 FR26: `slean check --cold-proofs` keeps the theorems' proofs out of memory, as
/// slean-kcheck's does (`slean check` kept a copy of the options of its own that dropped it), and
/// the check still accepts.
#[test]
fn slean_check_takes_the_theorems_values_out_of_the_store() {
    let left_out = "the proofs' in a file";
    let (code, out, err) = check(&["--stats", "-j", "1"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.starts_with("accepted 4 declarations"), "{out}{err}");
    assert!(
        !err.contains(left_out),
        "proofs in memory by default: {err}"
    );
    let (code, out, err) = check(&["--stats", "--cold-proofs", "-j", "1"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.starts_with("accepted 4 declarations"), "{out}{err}");
    assert!(err.contains(left_out), "{err}");
}
