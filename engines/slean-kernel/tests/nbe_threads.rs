//! The evaluation-based checker's verdict does not depend on the number of threads
//! (spec 014 FR4). The exports are generated: a chain of definitions and theorems over an
//! axiom, with and without one ill-typed theorem among them.

use slean_kernel::CheckOptions;
use slean_kernel::nbe::check_export_nbe;

/// An export of `n` definitions `d_i : T := d_{i-1}` (`d_0 := t`) and theorems
/// `th_i : T := d_i` over axioms `T : Prop` and `t : T`; with `bad`, theorem `bad` in the
/// middle claims `T` for `fun x : T => x`, whose type is `T → T`.
fn export(n: u64, bad: bool) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    let mut line = |l: String| {
        s.push_str(&l);
        s.push('\n');
    };
    // Names: 1 = T, 2 = t, 3 = x, 4 = bad, then 5 + 2i = d_i and 6 + 2i = th_i.
    line(r#"{"in":1,"str":{"pre":0,"str":"T"}}"#.into());
    line(r#"{"in":2,"str":{"pre":0,"str":"t"}}"#.into());
    line(r#"{"in":3,"str":{"pre":0,"str":"x"}}"#.into());
    line(r#"{"in":4,"str":{"pre":0,"str":"bad"}}"#.into());
    for i in 0..n {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"d{i}"}}}}"#,
            5 + 2 * i
        ));
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"th{i}"}}}}"#,
            6 + 2 * i
        ));
    }
    // Expressions: 0 = Prop, 1 = T, 2 = t, 3 = #0, 4 = fun x : T => x, 5 + i = d_i.
    line(r#"{"ie":0,"sort":0}"#.into());
    line(r#"{"const":{"name":1,"us":[]},"ie":1}"#.into());
    line(r#"{"const":{"name":2,"us":[]},"ie":2}"#.into());
    line(r#"{"bvar":0,"ie":3}"#.into());
    line(r#"{"ie":4,"lam":{"binderInfo":"default","body":3,"name":3,"type":1}}"#.into());
    for i in 0..n {
        line(format!(
            r#"{{"const":{{"name":{},"us":[]}},"ie":{}}}"#,
            5 + 2 * i,
            5 + i
        ));
    }
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#.into());
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#.into());
    for i in 0..n {
        let value = if i == 0 { 2 } else { 5 + i - 1 };
        line(format!(
            r#"{{"def":{{"all":[{d}],"hints":{{"regular":{h}}},"levelParams":[],"name":{d},"safety":"safe","type":1,"value":{value}}}}}"#,
            d = 5 + 2 * i,
            h = i + 1
        ));
        line(format!(
            r#"{{"thm":{{"all":[{t}],"levelParams":[],"name":{t},"type":1,"value":{v}}}}}"#,
            t = 6 + 2 * i,
            v = 5 + i
        ));
        if bad && i == n / 2 {
            line(r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":4}}"#.into());
        }
    }
    s
}

/// spec 014 FR4: the same verdict at any number of threads.
#[test]
fn nbe_verdict_does_not_depend_on_threads() {
    for bad in [false, true] {
        let text = export(400, bad);
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
        for threads in [1, 2, 3, 8] {
            let opts = CheckOptions {
                threads,
                ..CheckOptions::default()
            };
            let report = check_export_nbe(&ex.store, &ex.decls, &opts);
            match (&report.result, bad) {
                (Ok(()), false) => {}
                (Err(e), true) => {
                    assert!(
                        matches!(e.error.failure(), slean_kernel::Failure::Reject),
                        "{threads} threads: {e:?}"
                    );
                }
                (r, _) => panic!("{threads} threads, bad = {bad}: {r:?}"),
            }
        }
    }
}

/// spec 014 FR48: a check of few declarations that its first worker finishes in its head start
/// runs on that worker alone, at any number of threads (one run of a few may be slowed past it on
/// a loaded machine); a check of many starts every worker at once.
#[test]
fn a_check_of_few_declarations_starts_its_other_workers_only_if_it_takes_time() {
    let few = export(4, false);
    let ex = slean_olean::ndjson::read_bytes(few.as_bytes(), 1).expect("read the export");
    let opts = CheckOptions {
        threads: 4,
        ..CheckOptions::default()
    };
    let workers: Vec<usize> = (0..5)
        .map(|_| {
            let report = check_export_nbe(&ex.store, &ex.decls, &opts);
            assert!(report.result.is_ok(), "{:?}", report.result);
            report.workers
        })
        .collect();
    assert!(workers.contains(&1), "{workers:?}");
    assert!(workers.iter().all(|&w| (1..=4).contains(&w)), "{workers:?}");
    let many = export(400, false);
    let ex = slean_olean::ndjson::read_bytes(many.as_bytes(), 2).expect("read the export");
    let report = check_export_nbe(&ex.store, &ex.decls, &opts);
    assert!(report.result.is_ok(), "{:?}", report.result);
    assert_eq!(report.workers, 4);
}

/// An export whose theorem `early : T := late` names a constant declared after it, with
/// `n` definitions `d_i : T := t` before and after it (`late : T := t` comes last).
fn forward_reference(n: u64) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    let mut line = |l: String| {
        s.push_str(&l);
        s.push('\n');
    };
    // Names: 1 = T, 2 = t, 3 = early, 4 = late, then 5 + i = d_i.
    for (id, name) in [(1, "T"), (2, "t"), (3, "early"), (4, "late")] {
        line(format!(r#"{{"in":{id},"str":{{"pre":0,"str":"{name}"}}}}"#));
    }
    for i in 0..2 * n {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"d{i}"}}}}"#,
            5 + i
        ));
    }
    // Expressions: 0 = Prop, 1 = T, 2 = t, 3 = late.
    line(r#"{"ie":0,"sort":0}"#.into());
    line(r#"{"const":{"name":1,"us":[]},"ie":1}"#.into());
    line(r#"{"const":{"name":2,"us":[]},"ie":2}"#.into());
    line(r#"{"const":{"name":4,"us":[]},"ie":3}"#.into());
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#.into());
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#.into());
    let def = |name: u64| {
        format!(
            r#"{{"def":{{"all":[{name}],"hints":{{"regular":1}},"levelParams":[],"name":{name},"safety":"safe","type":1,"value":2}}}}"#
        )
    };
    for i in 0..n {
        line(def(5 + i));
    }
    line(r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":3}}"#.into());
    for i in n..2 * n {
        line(def(5 + i));
    }
    line(def(4));
    s
}

/// spec 014 FR4: a declaration that names a later constant is rejected at any number of
/// threads, also when a worker that checked the later constant then takes the earlier
/// declaration from another worker's part.
#[test]
fn nbe_rejects_a_forward_reference_at_any_number_of_threads() {
    let text = forward_reference(300);
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
    for threads in [1, 2, 3, 4, 8, 16] {
        for _ in 0..4 {
            let opts = CheckOptions {
                threads,
                ..CheckOptions::default()
            };
            let report = check_export_nbe(&ex.store, &ex.decls, &opts);
            match &report.result {
                Err(e) if matches!(e.error.failure(), slean_kernel::Failure::Reject) => {}
                r => panic!("{threads} threads: {r:?}"),
            }
        }
    }
}

/// Two halves of `2n + 3` declarations, for two workers. The first: `T`, `t`, `n` slow
/// definitions (`s_i : T := g_i^depth t`, with an axiom `g_i : T → T` each), then
/// `early : T := late`, which names a later constant. The second: `late : T := t`,
/// `use : T := late`, then quick definitions `q_j : T := t`. The worker of the second
/// half finishes first and takes the end of the first half, `early` included, after
/// checking `use`.
fn backward_steal(n: u64, depth: u64) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    let mut line = |l: String| {
        s.push_str(&l);
        s.push('\n');
    };
    let quick = 2 * n + 1;
    // Names: 1 = T, 2 = t, 3 = early, 4 = late, 5 = use, 6 + 2i = s_i, 7 + 2i = g_i,
    // 6 + 2n + j = q_j.
    for (id, name) in [(1, "T"), (2, "t"), (3, "early"), (4, "late"), (5, "use")] {
        line(format!(r#"{{"in":{id},"str":{{"pre":0,"str":"{name}"}}}}"#));
    }
    for i in 0..n {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"s{i}"}}}}"#,
            6 + 2 * i
        ));
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"g{i}"}}}}"#,
            7 + 2 * i
        ));
    }
    for j in 0..quick {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"q{j}"}}}}"#,
            6 + 2 * n + j
        ));
    }
    // Expressions: 0 = Prop, 1 = T, 2 = t, 3 = late, 4 = T → T, then per i from
    // base(i): g_i, g_i t, g_i (g_i t), ...
    line(r#"{"ie":0,"sort":0}"#.into());
    line(r#"{"const":{"name":1,"us":[]},"ie":1}"#.into());
    line(r#"{"const":{"name":2,"us":[]},"ie":2}"#.into());
    line(r#"{"const":{"name":4,"us":[]},"ie":3}"#.into());
    line(r#"{"forallE":{"binderInfo":"default","body":1,"name":2,"type":1},"ie":4}"#.into());
    let base = |i: u64| 5 + i * (depth + 1);
    for i in 0..n {
        line(format!(
            r#"{{"const":{{"name":{},"us":[]}},"ie":{}}}"#,
            7 + 2 * i,
            base(i)
        ));
        for d in 1..=depth {
            let arg = if d == 1 { 2 } else { base(i) + d - 1 };
            line(format!(
                r#"{{"app":{{"arg":{arg},"fn":{}}},"ie":{}}}"#,
                base(i),
                base(i) + d
            ));
        }
    }
    let axiom = |name: u64, ty: u64| {
        format!(r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{name},"type":{ty}}}}}"#)
    };
    let def = |name: u64, value: u64| {
        format!(
            r#"{{"def":{{"all":[{name}],"hints":{{"regular":1}},"levelParams":[],"name":{name},"safety":"safe","type":1,"value":{value}}}}}"#
        )
    };
    let thm = |name: u64, value: u64| {
        format!(
            r#"{{"thm":{{"all":[{name}],"levelParams":[],"name":{name},"type":1,"value":{value}}}}}"#
        )
    };
    line(axiom(1, 0));
    line(axiom(2, 1));
    for i in 0..n {
        line(axiom(7 + 2 * i, 4));
        line(def(6 + 2 * i, base(i) + depth));
    }
    line(thm(3, 3));
    line(def(4, 2));
    line(thm(5, 3));
    for j in 0..quick {
        line(def(6 + 2 * n + j, 2));
    }
    s
}

/// spec 014 FR4: a worker that takes a declaration before ones it checked, from
/// another worker's part, does not use what it learnt from them: `early`, which names
/// `late`, is rejected although the worker checked `use : T := late` first.
#[test]
fn nbe_backward_steal_forgets_later_constants() {
    let text = backward_steal(300, 200);
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
    assert_eq!(ex.decls.len(), 2 * (2 * 300 + 3));
    for _ in 0..8 {
        let opts = CheckOptions {
            threads: 2,
            ..CheckOptions::default()
        };
        let report = check_export_nbe(&ex.store, &ex.decls, &opts);
        match &report.result {
            Err(e) if matches!(e.error.failure(), slean_kernel::Failure::Reject) => {}
            r => panic!("{r:?}"),
        }
    }
}
