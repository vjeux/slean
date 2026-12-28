//! spec 027 FR75: which `grind`s go on from where the last one stood, by what slean's log says of each (`SLEAN_LOG=grind-start`). That they
//! say and prove the same as stock Lean's is `oracle slean-tests`' to see, on the same files.

use std::path::Path;

/// What the log says of each start in the test `file`, in order.
fn starts(toolchain: &Path, file: &str) -> Vec<String> {
    let path = slean_test_env::root().join("tests/lean/grind").join(file);
    let out = slean_test_env::slean_tool(toolchain, "lean")
        .args(["-j1".as_ref(), path.as_os_str()])
        .env("SLEAN_LOG", "grind-start")
        // (their hypotheses take few heartbeats)
        .env("SLEAN_DEBUG", "grind-starts")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stderr);
    let is_one = |l: &&str| {
        let its = ["taken", "not taken", "made and", "another one", "broke off"];
        its.iter().any(|w| l.starts_with(w))
    };
    said.lines().filter(is_one).map(String::from).collect()
}

fn count(starts: &[String], what: &str) -> usize {
    starts.iter().filter(|s| s.starts_with(what)).count()
}

/// spec 027 FR75: goals with the same hypotheses are taken over, and one that differs in any way isn't: each kind of difference that the file
/// makes is one that the comparison says.
#[test]
fn goals_with_the_same_hypotheses_are_taken_over() {
    let Some(tc) = slean_test_env::slean_toolchain() else {
        return;
    };
    let starts = starts(&tc, "starts_one_after_another.lean");
    let taken = count(&starts, "taken over");
    assert!(taken >= 40, "only {taken} of {}: {starts:#?}", starts.len());
    for differs in [
        "Meta's context",
        "GrindM's context",
        "Core's context",
        "the environment",
        "the kernel's environment",
        "the heartbeats' limit is near",
        "whether the environment is marked",
    ] {
        let of = format!("another one than the last: {differs}");
        assert!(
            count(&starts, &of) > 0,
            "no start with another {differs}: {starts:#?}"
        );
    }
}

/// spec 027 FR75: nothing of a start that broke off, at the recursion's depth, for its heartbeats or since its work wasn't wanted any
/// more, is taken over: the next one is made.
#[test]
fn a_start_that_broke_off_isnt_taken_over() {
    let Some(tc) = slean_test_env::slean_toolchain() else {
        return;
    };
    for (file, least) in [
        ("starts_one_after_another.lean", 7),
        ("starts_that_arent_kept.lean", 3),
    ] {
        let starts = starts(&tc, file);
        let after = starts.windows(2).filter(|w| w[0].starts_with("broke off"));
        let after: Vec<&String> = after.map(|w| &w[1]).collect();
        assert!(after.len() >= least, "{}: {starts:#?}", after.len());
        assert!(
            after.iter().all(|s| !s.starts_with("taken over")),
            "{after:#?}"
        );
    }
}

/// spec 027 FR75: a start in which a program's code took part isn't kept, whatever that code did, and none after it is taken over.
#[test]
fn a_programs_code_isnt_taken_over() {
    let Some(tc) = slean_test_env::slean_toolchain() else {
        return;
    };
    let starts = starts(&tc, "starts_that_arent_kept.lean");
    let its = "made and not kept: a user's code";
    assert!(count(&starts, its) >= 9, "{starts:#?}");
    let after = starts.windows(2).filter(|w| w[0] == its);
    let after: Vec<&String> = after.map(|w| &w[1]).collect();
    assert!(
        after.iter().all(|s| !s.starts_with("taken over")),
        "{after:#?}"
    );
}

/// spec 027 FR75: a start that goes over a map of names that it made itself, in the order of their hashes, isn't kept: made another time it
/// can meet them in another order. (Which walk that is, no list says: the maps notice it.)
#[test]
fn an_order_of_its_own_names_isnt_taken_over() {
    let Some(tc) = slean_test_env::slean_toolchain() else {
        return;
    };
    let starts = starts(&tc, "starts_that_arent_kept.lean");
    let its = "made and not kept: an order of its own names' hashes";
    assert!(count(&starts, its) >= 2, "{starts:#?}");
    let after = starts.windows(2).filter(|w| w[0] == its);
    let after: Vec<&String> = after.map(|w| &w[1]).collect();
    assert!(
        after.iter().all(|s| !s.starts_with("taken over")),
        "{after:#?}"
    );
}

/// spec 027 FR75: a start belongs to a loop over goals and is noted only while that has others to come: the last goal takes over what's there
/// and keeps nothing, and neither does a `grind` that stands in no loop, or one in the next loop take over what the one before had.
#[test]
fn a_start_is_a_loops() {
    let Some(tc) = slean_test_env::slean_toolchain() else {
        return;
    };
    let starts = starts(&tc, "starts_of_a_loop.lean");
    let said: Vec<&str> = starts
        .iter()
        .map(|s| s.split(':').next().unwrap())
        .collect();
    let (kept, taken) = ("made and kept", "taken over");
    let of_loops: [&[&str]; 5] = [
        // `<;>` on three goals, `all_goals` on two, `any_goals` on two
        &[kept, taken, taken],
        &[kept, taken],
        &[kept, taken],
        // a loop in a loop: the inner one's last goal isn't the outer one's
        &[kept, taken, taken, taken],
        // other hypotheses at the last goal
        &[kept, "another one than the last", "made and not kept"],
    ];
    assert_eq!(said, of_loops.concat(), "{starts:#?}");
}

/// spec 027 FR75: a program sets the generator of names back, below names that somebody has: a hypothesis, a metavariable or an import. A start
/// whose names would be among those isn't taken over, and one that made such a name isn't kept, or can't be put in another's place; what's
/// taken over there has none of the names that it made (what `Meta` says of the variables that got them later is `oracle slean-tests`' to
/// see).
#[test]
fn a_name_thats_there_already_isnt_made_by_a_kept_start() {
    let Some(tc) = slean_test_env::slean_toolchain() else {
        return;
    };
    let starts = starts(&tc, "starts_and_names_put_back.lean");
    assert!(count(&starts, "taken over") >= 8, "{starts:#?}");
    let of = [
        "another one than the last: a name that's there already",
        "made and not kept: a name that was there already",
        "not taken over: a name of its own is somewhere else, too",
    ];
    // (The first: a name of two hypotheses, of a metavariable and of an import, each met by a step that's looked for. The second: the next one after
    // each of the first three, and three with a metavariable that has a value. The third: a kept one's own name is an import's, twice.)
    let counts = of.map(|what| count(&starts, what));
    assert_eq!(counts, [4, 6, 2], "{starts:#?}");
}
