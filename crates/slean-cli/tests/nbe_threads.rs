//! The evaluation-based checker's verdict does not depend on the number of threads
//! (spec 014 FR4). The exports are generated: a chain of definitions and theorems over an
//! axiom, with and without one ill-typed theorem among them.

use slean_kernel::CheckOptions;
use slean_kernel::nbe::check_export_nbe;

/// An export of `n` definitions `d_i : T := d_{i-1}` (`d_0 := t`) and theorems
/// `th_i : T := d_i` over axioms `T : Prop` and `t : T`; with `bad`, theorem `bad` in the
/// middle claims `T` for `fun x : T => x`, whose type is `T → T`.
fn export(n: u64, bad: bool) -> String {
    let mut s = String::new();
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
        let ex = slean_export::read_bytes(text.as_bytes(), 2).expect("read the export");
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
                        matches!(e.error.failure, slean_kernel::Failure::Reject),
                        "{threads} threads: {e:?}"
                    );
                }
                (r, _) => panic!("{threads} threads, bad = {bad}: {r:?}"),
            }
        }
    }
}
