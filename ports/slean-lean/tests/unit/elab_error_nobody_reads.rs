//! What becomes of an error, said beforehand (`ErrorIs` in `src/elab/term/term_elab_m.rs`).

/// spec 023 FR135: a term that's tried again and again doesn't go through every constant each time for the hint of an error that's dropped.
#[test]
fn a_dropped_error_costs_no_walk_through_the_constants() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let out = slean_test_env::slean_tool(&toolchain, "lean")
        .arg("elab_error_nobody_reads.lean")
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .output()
        .expect("lean runs");
    let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
    assert!(out.status.success(), "{said}");
}
