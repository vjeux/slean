//! spec 010 FR114: Lean's task manager is the one that the proof was read against.

/// spec 010 FR114: `proofs/tasks-as-leans` proves that slean's task manager does nothing that Lean's couldn't, and what Lean's does is a model that was read beside
/// the C++ text. Where a new version of Lean has another text somebody reads it again, changes `Official.lean` if it does something else by then, and writes the new
/// digest there.
#[test]
fn leans_task_manager_is_the_one_that_was_read() {
    let Some(lean) = slean_test_env::lean_sources() else {
        return;
    };
    let text = |path: &std::path::Path| {
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let cpp = text(&lean.join("src/runtime/object.cpp"));
    // the class, and the functions around it that tasks and promises are made with
    let (_, tasks) = cpp
        .split_once("\nclass task_manager {")
        .expect("`class task_manager` in object.cpp");
    let (tasks, _) = tasks
        .split_once("\n// Natural numbers\n")
        .expect("what comes after the tasks in object.cpp");
    let now = slean_base::hash::hex(&slean_base::hash::digest(tasks.as_bytes()));
    let model =
        text(&slean_test_env::root().join("proofs/tasks-as-leans/TasksAsLeans/Official.lean"));
    let (_, read) = model
        .split_once("with the digest `")
        .expect("the digest of what was read in Official.lean");
    let (read, _) = read.split_once('`').expect("the end of the digest");
    assert_eq!(
        read,
        &now[..8],
        "Lean's task manager is another than proofs/tasks-as-leans/TasksAsLeans/Official.lean was read against: read it again, then write the new digest there"
    );
}
