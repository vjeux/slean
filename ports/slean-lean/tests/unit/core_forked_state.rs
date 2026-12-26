//! `Core.wrapAsyncAsSnapshot` in `src/env/core_m_ops.rs`.

/// spec 023 FR31: an action that's forked as a snapshot isn't given the state's snapshot tasks, so that the next one that's logged is put to them where
/// they lie. (A plain fork is given all of the state, as in Lean: that's how the file shows that it can tell. Worked out by hand.)
#[test]
fn a_forked_action_has_none_of_the_commands_tasks() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let out = slean_test_env::slean_tool(&toolchain, "lean")
        .arg("core_forked_state.lean")
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .output()
        .expect("lean runs");
    let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
    assert!(out.status.success(), "{said}");
    let copied = "shared RC copied";
    let words = ["no fork", "wrapAsync", copied, "wrapAsyncAsSnapshot"];
    assert_eq!(said.lines().collect::<Vec<_>>(), words);
}
