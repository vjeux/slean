//! spec 010 FR35: the census of a toolchain's own `lean` names the functions that it says. (Its program lies where its file says when it's built as a release is,
//! spec 004 FR22: then names were those of functions 2 MB further on.)
#![cfg(target_os = "linux")]

#[test]
fn the_census_of_a_toolchain_names_who_marks_most() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-census-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (file, says) = (dir.join("a.lean"), dir.join("census"));
    // (a million, three times what `lean` marks for itself: so that's the first line, whatever else is marked, and in whatever way slean was built)
    let marks = "def marks (n : Nat) : IO Unit := do\n  let l ← Runtime.markMultiThreaded (List.range n)\n  IO.println s!\"{l.length}\"\n#eval marks 1000000\n";
    std::fs::write(&file, marks).unwrap();
    let mut lean = slean_test_env::slean_tool(&toolchain, "lean");
    let out = lean
        .arg(&file)
        .env("SLEAN_LOG", format!("rc-census={}", says.display()))
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let said = std::fs::read_to_string(&says).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let (_, marks) = said.split_once("lean_mark_mt by caller").expect("marks");
    let first = marks.lines().nth(1).unwrap_or_default();
    assert!(
        first.contains("mark_multi_threaded") || first.contains("markMultiThreaded"),
        "{marks}"
    );
}
