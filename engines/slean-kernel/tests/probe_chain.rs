//! spec 014 FR67: a chain of nested applications of one regular definition is compared in steps
//! linear in its length, past the early argument probe's budget.
//!
//! The export is made here: `T : Type`, `P : T → Prop`, `z : T`, `f (x y : T) : T := x`, and the
//! theorem `∀ a b : T, P (chain a) → P (chain b)` proved by `fun a b h => h`, where `chain v` is
//! `f (… (f (f z v) v) …) v` with `LINKS` applications of `f`. Checking it compares `chain a` with
//! `chain b`: `f`'s second argument is not one it reads, so the comparison of each link's
//! arguments is the comparison of the links under it, `LINKS` deep, past `EARLY_PROBE`'s steps.
//! Before FR67 the probe at each link had a budget of its own: the links past it fell back to
//! unfolding, and each of their comparisons probed the chain again, about `LINKS · EARLY_PROBE`
//! steps (the Lean Kernel Arena's `perf/unit-like-eta-fail`, a chain of 20,000 `Nat.add`, took
//! 18 s).

use slean_kernel::CheckOptions;
use slean_kernel::nbe::check_export_nbe;
use std::fmt::Write;
use std::sync::mpsc;
use std::time::Duration;

/// Applications of `f` in the chain: past what the early probe's 16,384 steps compare.
const LINKS: usize = 50_000;

/// The export, in lean4export 3.1.0's format.
fn chain_export(links: usize) -> String {
    let mut s = String::new();
    s.push_str(r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.36.0"}}}"#);
    s.push('\n');
    for (i, n) in ["T", "P", "z", "f", "x", "y", "chain", "a", "b", "h"]
        .iter()
        .enumerate()
    {
        writeln!(s, r#"{{"in":{},"str":{{"pre":0,"str":"{n}"}}}}"#, i + 1).unwrap();
    }
    let (t, p, z, f, x, y, thm, a, b, h) = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
    s.push_str("{\"il\":1,\"succ\":0}\n");
    let mut next = 0u64;
    let mut expr = |s: &mut String, body: String| -> u64 {
        let id = next;
        next += 1;
        writeln!(s, r#"{{"ie":{id},{body}}}"#).unwrap();
        id
    };
    let ty = expr(&mut s, r#""sort":1"#.into());
    let prop = expr(&mut s, r#""sort":0"#.into());
    let tc = expr(&mut s, format!(r#""const":{{"name":{t},"us":[]}}"#));
    let pc = expr(&mut s, format!(r#""const":{{"name":{p},"us":[]}}"#));
    let zc = expr(&mut s, format!(r#""const":{{"name":{z},"us":[]}}"#));
    let fc = expr(&mut s, format!(r#""const":{{"name":{f},"us":[]}}"#));
    let pi = |s: &mut String,
              expr: &mut dyn FnMut(&mut String, String) -> u64,
              n: u64,
              d: u64,
              b: u64|
     -> u64 {
        expr(
            s,
            format!(r#""forallE":{{"binderInfo":"default","body":{b},"name":{n},"type":{d}}}"#),
        )
    };
    let lam = |s: &mut String,
               expr: &mut dyn FnMut(&mut String, String) -> u64,
               n: u64,
               d: u64,
               b: u64|
     -> u64 {
        expr(
            s,
            format!(r#""lam":{{"binderInfo":"default","body":{b},"name":{n},"type":{d}}}"#),
        )
    };
    let p_ty = pi(&mut s, &mut expr, x, tc, prop);
    let t_t = pi(&mut s, &mut expr, y, tc, tc);
    let f_ty = pi(&mut s, &mut expr, x, tc, t_t);
    let b1 = expr(&mut s, r#""bvar":1"#.into());
    let b0 = expr(&mut s, r#""bvar":0"#.into());
    let f_body = lam(&mut s, &mut expr, y, tc, b1);
    let f_val = lam(&mut s, &mut expr, x, tc, f_body);
    // `chain #1`, one term: `chain a` as the type of `h` (under `a b`), `chain b` in its body
    // (under `a b h`), the two values the check compares.
    let mut c = zc;
    for _ in 0..links {
        let fa = expr(&mut s, format!(r#""app":{{"arg":{c},"fn":{fc}}}"#));
        c = expr(&mut s, format!(r#""app":{{"arg":{b1},"fn":{fa}}}"#));
    }
    let p_chain = expr(&mut s, format!(r#""app":{{"arg":{c},"fn":{pc}}}"#));
    let goal = pi(&mut s, &mut expr, h, p_chain, p_chain);
    let over_b = pi(&mut s, &mut expr, b, tc, goal);
    let thm_ty = pi(&mut s, &mut expr, a, tc, over_b);
    let id_h = lam(&mut s, &mut expr, h, p_chain, b0);
    let over_b = lam(&mut s, &mut expr, b, tc, id_h);
    let thm_val = lam(&mut s, &mut expr, a, tc, over_b);
    for (n, ty) in [(t, ty), (p, p_ty), (z, tc)] {
        writeln!(
            s,
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{n},"type":{ty}}}}}"#
        )
        .unwrap();
    }
    writeln!(s, r#"{{"def":{{"all":[{f}],"hints":{{"regular":1}},"levelParams":[],"name":{f},"safety":"safe","type":{f_ty},"value":{f_val}}}}}"#).unwrap();
    writeln!(
        s,
        r#"{{"thm":{{"all":[{thm}],"levelParams":[],"name":{thm},"type":{thm_ty},"value":{thm_val}}}}}"#
    )
    .unwrap();
    s
}

/// spec 014 FR67: the chain's theorem is accepted, with one worker, in at most 60 seconds (in a
/// debug build; about 0.1 s in a release one, where each link's own probe took minutes).
#[test]
fn a_chain_of_one_definition_compares_in_linear_steps() {
    let text = chain_export(LINKS);
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
            let opts = CheckOptions {
                threads: 1,
                ..CheckOptions::default()
            };
            let r = check_export_nbe(&ex.store, &ex.decls, &opts).result;
            tx.send(r.map_err(|e| e.to_string())).ok();
        })
        .expect("spawn");
    let r = rx
        .recv_timeout(Duration::from_secs(60))
        .expect("the check ends in a minute");
    assert_eq!(r, Ok(()), "the chain's theorem is accepted");
}
