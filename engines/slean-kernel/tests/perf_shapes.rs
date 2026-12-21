//! Shapes the evaluation-based kernel must check without an avoidable blowup (spec 014 FR14).
//!
//! `let-fold.ndjson.zst` is the Lean Kernel Arena's (github.com/leanprover/lean-kernel-arena,
//! Apache License 2.0) `perf/let-fold` test, lean4export's output (Lean v4.36.0) of its
//! `tests/perf/let-fold.lean` with `n` raised from 16 to 60, compressed with zstd:
//! `let d := bits #n 0; (rfl : d + 0 = Nat.add d 0)`, where `bits #n 0` makes 2^n recursive
//! calls to evaluate (never ending, at 60) and the comparison needs only `HAdd.hAdd` unfolded.
//!
//! `unfold-before-literal.ndjson.zst` is the arena's `perf/unfold-before-literal` test, its
//! export with the count of `g` that `slowA`, `slowB` and `slowC` call raised from 19 to 60,
//! compressed with zstd: `[slowA, 1].sum = slowA + (1 + 0)`, `[slowB, 0].sum = slowB + 0` and
//! `[2, slowC, 1].sum = 2 + (slowC + (1 + 0))`, all by `rfl`, where the comparisons need only
//! unfolding and evaluating `g 60 _` never ends.
//!
//! `cases-alike.ndjson.zst` is lean4export's output (Lean v4.36.0), compressed with zstd, of
//! `alike_1` and `alike_2` in
//!
//! ```lean
//! def costly (n : Nat) : Bool := n == n + 0
//! theorem alike_1 (p q : Nat) : (false && costly p) = (false && (p == q)) := rfl
//! theorem alike_2 (p q : Nat) :
//!     ((false && costly p) && (q == p)) = ((false && (p == q)) && costly q) := rfl
//! ```

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};
use std::sync::mpsc;
use std::time::Duration;

const LET_FOLD: &[u8] = include_bytes!("data/let-fold.ndjson.zst");
const UNFOLD_BEFORE_LITERAL: &[u8] = include_bytes!("data/unfold-before-literal.ndjson.zst");
const CASES_ALIKE: &[u8] = include_bytes!("data/cases-alike.ndjson.zst");

/// The evaluation-based kernel's verdict on `text`, which must come within `limit`.
fn verdict(text: Vec<u8>, limit: Duration) -> Result<(), slean_kernel::CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let ex = slean_olean::ndjson::read_bytes(&text, 2).expect("read the export");
        let opts = CheckOptions {
            threads: 1,
            ..CheckOptions::default()
        };
        tx.send(check_export_nbe(&ex.store, &ex.decls, &opts).result)
            .ok();
    });
    rx.recv_timeout(limit)
        .expect("the check ends within the time limit")
}

/// An export of axioms `T : Type`, `z : T`, `f : T → T → T` and the definition
/// `ladder : T := (fun x₁ => … (fun xₙ => f x₁ (f x₂ (… (f xₙ z)))) z …) z`: `n` beta redexes
/// over a body that reads every binder (the arena's `perf/beta-ladder`, without `Nat`).
fn beta_ladder(n: u32) -> Vec<u8> {
    let mut s = String::new();
    let mut line = |l: String| {
        s.push_str(&l);
        s.push('\n');
    };
    for (i, name) in ["T", "z", "f", "x", "ladder"].iter().enumerate() {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"{name}"}}}}"#,
            i + 1
        ));
    }
    line(r#"{"il":1,"succ":0}"#.into());
    line(r#"{"ie":0,"sort":1}"#.into());
    line(r#"{"const":{"name":1,"us":[]},"ie":1}"#.into());
    line(r#"{"const":{"name":2,"us":[]},"ie":2}"#.into());
    line(r#"{"const":{"name":3,"us":[]},"ie":3}"#.into());
    line(r#"{"forallE":{"binderInfo":"default","body":1,"name":4,"type":1},"ie":4}"#.into());
    line(r#"{"forallE":{"binderInfo":"default","body":4,"name":4,"type":1},"ie":5}"#.into());
    let mut next = 6u32;
    let mut mk = |line: &mut dyn FnMut(String), body: String| {
        let id = next;
        next += 1;
        line(body.replace("$ID", &id.to_string()));
        id
    };
    // The body, innermost first: `f #i b`.
    let mut b = 2u32;
    for i in 0..n {
        let v = mk(&mut line, format!(r#"{{"bvar":{i},"ie":$ID}}"#));
        let fv = mk(
            &mut line,
            format!(r#"{{"app":{{"arg":{v},"fn":3}},"ie":$ID}}"#),
        );
        b = mk(
            &mut line,
            format!(r#"{{"app":{{"arg":{b},"fn":{fv}}},"ie":$ID}}"#),
        );
    }
    // The redexes, innermost first: `(fun x : T => e) z`.
    let mut e = b;
    for _ in 0..n {
        let l = mk(
            &mut line,
            format!(
                r#"{{"ie":$ID,"lam":{{"binderInfo":"default","body":{e},"name":4,"type":1}}}}"#
            ),
        );
        e = mk(
            &mut line,
            format!(r#"{{"app":{{"arg":2,"fn":{l}}},"ie":$ID}}"#),
        );
    }
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#.into());
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#.into());
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":5}}"#.into());
    line(format!(
        r#"{{"def":{{"all":[5],"hints":"opaque","levelParams":[],"name":5,"safety":"safe","type":1,"value":{e}}}}}"#
    ));
    s.into_bytes()
}

/// spec 014 FR14: a ladder of beta redexes is checked with a linear number of inferences:
/// the type a lambda's body was checked at is the lambda's type wherever it is applied
/// (before, the body was inferred again below every redex: 4.5 s for the arena's 2,000
/// redexes, quadratic; now well under the limit for 4,000 in a debug build).
#[test]
fn a_ladder_of_beta_redexes_is_checked_in_linear_time() {
    let r = verdict(beta_ladder(4000), Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// An export of axioms `T : Type`, `g : T → T → T` and the definition `shared : T → T :=
/// fun x => eₙ` where `e₀ = x` and `eᵢ₊₁ = g eᵢ eᵢ`: an open term of `n + 1` nodes whose tree
/// has `2ⁿ` leaves, each node met twice by the inference of the one above it.
fn shared_open_term(n: u32) -> Vec<u8> {
    let mut s = String::new();
    let mut line = |l: String| {
        s.push_str(&l);
        s.push('\n');
    };
    for (i, name) in ["T", "g", "shared", "x"].iter().enumerate() {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"{name}"}}}}"#,
            i + 1
        ));
    }
    line(r#"{"il":1,"succ":0}"#.into());
    line(r#"{"ie":0,"sort":1}"#.into());
    line(r#"{"const":{"name":1,"us":[]},"ie":1}"#.into());
    line(r#"{"forallE":{"binderInfo":"default","body":1,"name":4,"type":1},"ie":2}"#.into());
    line(r#"{"forallE":{"binderInfo":"default","body":2,"name":4,"type":1},"ie":3}"#.into());
    line(r#"{"const":{"name":2,"us":[]},"ie":4}"#.into());
    line(r#"{"bvar":0,"ie":5}"#.into());
    let (mut e, mut next) = (5u32, 6u32);
    for _ in 0..n {
        line(format!(r#"{{"app":{{"arg":{e},"fn":4}},"ie":{next}}}"#));
        line(format!(
            r#"{{"app":{{"arg":{e},"fn":{next}}},"ie":{}}}"#,
            next + 1
        ));
        e = next + 1;
        next += 2;
    }
    line(format!(
        r#"{{"ie":{next},"lam":{{"binderInfo":"default","body":{e},"name":4,"type":1}}}}"#
    ));
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#.into());
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":3}}"#.into());
    line(format!(
        r#"{{"def":{{"all":[3],"hints":{{"regular":1}},"levelParams":[],"name":3,"safety":"safe","type":2,"value":{next}}}}}"#
    ));
    s.into_bytes()
}

/// An export of axioms `T : Type`, `C : T → … → T → Type` (`n` arguments) and
/// `g : (y : T) → C y … y`, and the definition `u : (x : T) → C x … x := fun x => g x`: checking
/// `u` infers `g x`, whose type is `C x … x` evaluated, and compares it with the declared one, an
/// application wider than the evaluator's and the inference's fixed spines.
fn wide_application(n: u32) -> Vec<u8> {
    let mut s = String::new();
    let mut line = |l: String| {
        s.push_str(&l);
        s.push('\n');
    };
    for (i, name) in ["T", "C", "g", "u", "x"].iter().enumerate() {
        line(format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"{name}"}}}}"#,
            i + 1
        ));
    }
    line(r#"{"il":1,"succ":0}"#.into());
    line(r#"{"ie":0,"sort":1}"#.into());
    line(r#"{"const":{"name":1,"us":[]},"ie":1}"#.into());
    line(r#"{"const":{"name":2,"us":[]},"ie":2}"#.into());
    line(r#"{"const":{"name":3,"us":[]},"ie":3}"#.into());
    line(r#"{"bvar":0,"ie":4}"#.into());
    let mut next = 5u32;
    // `T → … → T → Type` with `n` arrows.
    let mut c_ty = 0u32;
    for _ in 0..n {
        line(format!(
            r#"{{"forallE":{{"binderInfo":"default","body":{c_ty},"name":5,"type":1}},"ie":{next}}}"#
        ));
        c_ty = next;
        next += 1;
    }
    // `C #0 … #0`.
    let mut app = 2u32;
    for _ in 0..n {
        line(format!(r#"{{"app":{{"arg":4,"fn":{app}}},"ie":{next}}}"#));
        app = next;
        next += 1;
    }
    let pi = next;
    line(format!(
        r#"{{"forallE":{{"binderInfo":"default","body":{app},"name":5,"type":1}},"ie":{pi}}}"#
    ));
    let g_x = pi + 1;
    line(format!(r#"{{"app":{{"arg":4,"fn":3}},"ie":{g_x}}}"#));
    let lam = g_x + 1;
    line(format!(
        r#"{{"ie":{lam},"lam":{{"binderInfo":"default","body":{g_x},"name":5,"type":1}}}}"#
    ));
    line(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#.into());
    line(format!(
        r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":2,"type":{c_ty}}}}}"#
    ));
    line(format!(
        r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":3,"type":{pi}}}}}"#
    ));
    line(format!(
        r#"{{"def":{{"all":[4],"hints":{{"regular":1}},"levelParams":[],"name":4,"safety":"safe","type":{pi},"value":{lam}}}}}"#
    ));
    s.into_bytes()
}

/// spec 014 FR53: applications wider than the fixed spines (here 40 and 100 arguments) are
/// evaluated and inferred, their arguments on the stack up to 64 and in a vector past that.
#[test]
fn a_wide_application_is_checked() {
    for n in [40, 100] {
        let r = verdict(wide_application(n), Duration::from_secs(60));
        assert!(r.is_ok(), "{n} arguments: {r:?}");
    }
}

/// spec 014 FR52: an open term met many times is inferred once: an open term whose inference
/// takes a few steps keeps its type in the memo, not in the direct-mapped caches alone, so a
/// term of 200 levels each naming the one below twice (2^200 leaves) is checked at once.
#[test]
fn a_shared_open_term_is_inferred_once() {
    let r = verdict(shared_open_term(200), Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// spec 014 FR14: a `let`'s body is checked with its variable free and bound to its value, so
/// a comparison that needs only unfolding does not evaluate the value: the arena's `let-fold`
/// is accepted at once (it evaluated `bits #n 0` before, 2^n calls, which at n = 60 never ends).
#[test]
fn a_let_value_is_not_evaluated_for_a_comparison() {
    let text = zstd::decode_all(LET_FOLD).expect("decompress the export");
    let r = verdict(text, Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// spec 014 FR42: a replay for Lean's refusals spends steps of its own, never the budget of the
/// probe it runs in: the arena's `unfold-before-literal` is accepted at once. Its third
/// comparison settles inside FR34's probe of the arguments of the two sides' `Nat.add 2 …`, and
/// the replay of that settlement spent the probe's budget, so the probe failed and `slowC` was
/// evaluated (a recursion too deep to end at `g 60`, declined after 18 s).
#[test]
fn a_replay_for_lean_s_refusals_spends_no_probe_s_budget() {
    let text = zstd::decode_all(UNFOLD_BEFORE_LITERAL).expect("decompress the export");
    let r = verdict(text, Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// spec 014 FR47: two applications of `Bool.and`, which cases on its first argument, whose first
/// arguments are `false` (`alike_1`), or reduce to it (`alike_2`), are unfolded to that branch
/// before their arguments are compared: neither theorem unfolds `costly`, which comparing the
/// second arguments, `costly p` with `p == q`, did.
#[test]
fn a_shared_branch_is_taken_before_the_arguments_are_compared() {
    use slean_term::Terms;
    use slean_term::decl::ExportDecl;
    let text = zstd::decode_all(CASES_ALIKE).expect("decompress the export");
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
            let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let holding = slean_kernel::Loading::new(slean_kernel::NoLoader);
            let mut w = slean_kernel::nbe::Worker::<false>::with_loader(
                &ex.store,
                &env,
                slean_kernel::nbe::Buffers::new(),
                &holding,
            );
            w.set_stack_room(512 << 20);
            let mut counted = 0;
            for k in 0..ex.decls.len() {
                let name = match &ex.decls[k] {
                    ExportDecl::Constant(c) => ex.store.name_to_string(c.name()),
                    _ => String::new(),
                };
                let count = name.starts_with("alike_");
                if count {
                    w.count_unfolds();
                }
                let _ = w
                    .check(&ex.decls, k)
                    .unwrap_or_else(|e| panic!("{name}: {e:?}"));
                if count {
                    counted += 1;
                    for (counts, st) in w.take_unfolds() {
                        for (c, n) in counts {
                            let c = st.name_to_string(c);
                            assert_ne!(c, "costly", "{name} unfolds costly {n} times");
                        }
                    }
                }
            }
            assert_eq!(counted, 2, "both theorems are checked");
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
}

/// spec 014 FR15: a check takes at most its step budget and stops when cancelled (both polled
/// every few thousand counted steps), declining either way: the kernel on `addDecl` then leaves
/// the declaration to the reference, which times out or stops as Lean does. A small budget is
/// polled as soon as it runs out.
#[test]
fn a_check_declines_past_its_step_budget_or_when_cancelled() {
    let text = beta_ladder(100);
    let run = move |steps: Option<u64>, cancel: Option<fn() -> bool>| {
        let text = text.clone();
        std::thread::Builder::new()
            .stack_size(512 << 20)
            .spawn(move || {
                let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
                let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
                let holding = slean_kernel::Loading::new(slean_kernel::NoLoader);
                let mut w = slean_kernel::nbe::Worker::<false>::with_loader(
                    &ex.store,
                    &env,
                    slean_kernel::nbe::Buffers::new(),
                    &holding,
                );
                w.set_stack_room(512 << 20);
                w.set_limits(steps, cancel);
                (0..ex.decls.len())
                    .map(|k| {
                        w.check(&ex.decls, k)
                            .map(drop)
                            .map_err(|e| (e.failure(), e.msg().to_string()))
                    })
                    .find(|r| r.is_err())
                    .unwrap_or(Ok(()))
            })
            .expect("spawn")
            .join()
            .expect("the check thread")
    };
    // Positive controls: no bound, and bounds the check stays within.
    assert_eq!(run(None, None), Ok(()));
    assert_eq!(run(Some(u64::MAX / 2), Some(|| false)), Ok(()));
    assert_eq!(
        run(Some(1), None),
        Err((Failure::Decline, "step budget exhausted".to_string()))
    );
    assert_eq!(
        run(Some(1), Some(|| true)),
        Err((Failure::Decline, "cancelled".to_string()))
    );
}

/// An export of axioms `T : Type`, `z : T`, `f : T → T` and the definition
/// `deep : T := f (f (… (f z)))`, `n` applications deep.
fn deep_chain(n: u32) -> Vec<u8> {
    let mut s = String::new();
    for (i, name) in ["T", "z", "f", "deep"].iter().enumerate() {
        s.push_str(&format!(
            "{{\"in\":{},\"str\":{{\"pre\":0,\"str\":\"{name}\"}}}}\n",
            i + 1
        ));
    }
    s.push_str("{\"il\":1,\"succ\":0}\n{\"ie\":0,\"sort\":1}\n");
    for c in 1..=3 {
        s.push_str(&format!(
            "{{\"const\":{{\"name\":{c},\"us\":[]}},\"ie\":{c}}}\n"
        ));
    }
    s.push_str(
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":1,\"type\":1},\"ie\":4}\n",
    );
    let mut e = 2;
    for id in 5..5 + n {
        s.push_str(&format!(
            "{{\"app\":{{\"arg\":{e},\"fn\":3}},\"ie\":{id}}}\n"
        ));
        e = id;
    }
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n");
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n");
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":4}}\n");
    s.push_str(&format!(
        "{{\"def\":{{\"all\":[4],\"hints\":\"opaque\",\"levelParams\":[],\"name\":4,\"safety\":\"safe\",\"type\":1,\"value\":{e}}}}}\n"
    ));
    s.into_bytes()
}

/// spec 014 FR6: a term nested deeper than the worker's stack has room for is declined
/// ("deep recursion"), not checked into a stack overflow; the same term a thousand
/// applications deep is accepted.
#[test]
fn a_term_nested_past_the_stack_is_declined() {
    let run = |n: u32| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let text = deep_chain(n);
                let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
                let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
                let holding = slean_kernel::Loading::new(slean_kernel::NoLoader);
                let mut w = slean_kernel::nbe::Worker::<false>::with_loader(
                    &ex.store,
                    &env,
                    slean_kernel::nbe::Buffers::new(),
                    &holding,
                );
                w.set_stack_room(64 << 20);
                (0..ex.decls.len())
                    .map(|k| {
                        w.check(&ex.decls, k)
                            .map(drop)
                            .map_err(|e| (e.failure(), e.msg().to_string()))
                    })
                    .find(|r| r.is_err())
                    .unwrap_or(Ok(()))
            })
            .expect("spawn")
            .join()
            .expect("the check thread")
    };
    assert_eq!(run(1_000), Ok(()));
    assert_eq!(
        run(2_000_000),
        Err((Failure::Decline, "deep recursion".to_string()))
    );
}

/// spec 014 FR1: a worker that reads its store's expressions straight from their contiguous
/// block (`Worker<_, true>`, as an export's check does on an export read in one block) gives the
/// verdicts of one that reads them through the table (`Worker<_, false>`, as on a store built
/// term by term), on accepted declarations and on declined ones.
#[test]
fn flat_and_table_reads_give_the_same_verdicts() {
    for text in [beta_ladder(50), deep_chain(1_000), deep_chain(2_000_000)] {
        let (flat, table) = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
                assert!(ex.store.expr_table().flat().is_some(), "one block");
                let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
                let holding = slean_kernel::Loading::new(slean_kernel::NoLoader);
                let mut flat = slean_kernel::nbe::Worker::<false, true>::with_loader(
                    &ex.store,
                    &env,
                    slean_kernel::nbe::Buffers::new(),
                    &holding,
                );
                let mut table = slean_kernel::nbe::Worker::<false, false>::with_loader(
                    &ex.store,
                    &env,
                    slean_kernel::nbe::Buffers::new(),
                    &holding,
                );
                flat.set_stack_room(64 << 20);
                table.set_stack_room(64 << 20);
                let n = ex.decls.len();
                let a: Vec<_> = (0..n)
                    .map(|k| {
                        flat.check(&ex.decls, k)
                            .map(drop)
                            .map_err(|e| (e.failure(), e.msg().to_string()))
                    })
                    .collect();
                let b: Vec<_> = (0..n)
                    .map(|k| {
                        table
                            .check(&ex.decls, k)
                            .map(drop)
                            .map_err(|e| (e.failure(), e.msg().to_string()))
                    })
                    .collect();
                (a, b)
            })
            .expect("spawn")
            .join()
            .expect("the check thread");
        assert_eq!(flat, table);
    }
}

/// An export of `Nat` and its recursor (`good_issue5_nat_literals.ndjson`'s, lean4export's
/// output), then `names` (name ids from 20) and `lines` (expression ids from 36; the prefix's
/// expressions: 1 `Nat`, 2 `Nat → Nat`, 5 `#0`, 6 `Nat.zero`; its constant 9 is `Nat.rec`; level
/// 1 is `1`).
fn nat_export(names: &[&str], lines: &[&str]) -> Vec<u8> {
    let nat = include_str!("data/gruszka/good_issue5_nat_literals.ndjson");
    let mut s = String::new();
    for l in nat.lines() {
        s.push_str(l);
        s.push('\n');
        if l.starts_with(r#"{"inductive""#) {
            break;
        }
    }
    for (i, name) in names.iter().enumerate() {
        s.push_str(&format!(
            r#"{{"in":{},"str":{{"pre":0,"str":"{name}"}}}}"#,
            20 + i
        ));
        s.push('\n');
    }
    for l in lines {
        s.push_str(l);
        s.push('\n');
    }
    s.into_bytes()
}

/// `low n := Nat.rec 0 (fun _ _ => 0) n` (an abbreviation), `slow n := Nat.rec 0 (fun _ ih =>
/// ih) n` (it recurses `n` times), `wrap := low (slow 10^18)`, axioms `Q : Nat → Prop`,
/// `q : Q wrap`, and `check : Q (low (slow 10^18)) := q`.
fn recursor_waits() -> Vec<u8> {
    nat_export(
        &["Q", "q", "low", "slow", "wrap", "check", "n", "ih", "x"],
        &[
            r#"{"sort":0,"ie":36}"#,
            r#"{"forallE":{"binderInfo":"default","body":36,"name":28,"type":1},"ie":37}"#,
            r#"{"axiom":{"name":20,"type":37,"levelParams":[],"isUnsafe":false}}"#,
            r#"{"const":{"name":20,"us":[]},"ie":38}"#,
            r#"{"const":{"name":9,"us":[1]},"ie":39}"#,
            r#"{"ie":40,"lam":{"binderInfo":"default","body":1,"name":28,"type":1}}"#,
            r#"{"app":{"arg":40,"fn":39},"ie":41}"#,
            r#"{"app":{"arg":6,"fn":41},"ie":42}"#,
            r#"{"ie":43,"lam":{"binderInfo":"default","body":6,"name":27,"type":1}}"#,
            r#"{"ie":44,"lam":{"binderInfo":"default","body":43,"name":26,"type":1}}"#,
            r#"{"app":{"arg":44,"fn":42},"ie":45}"#,
            r#"{"app":{"arg":5,"fn":45},"ie":46}"#,
            r#"{"ie":47,"lam":{"binderInfo":"default","body":46,"name":28,"type":1}}"#,
            r#"{"def":{"name":22,"type":2,"value":47,"levelParams":[],"all":[22],"hints":"abbrev","safety":"safe"}}"#,
            r#"{"ie":48,"lam":{"binderInfo":"default","body":5,"name":27,"type":1}}"#,
            r#"{"ie":49,"lam":{"binderInfo":"default","body":48,"name":26,"type":1}}"#,
            r#"{"app":{"arg":49,"fn":42},"ie":50}"#,
            r#"{"app":{"arg":5,"fn":50},"ie":51}"#,
            r#"{"ie":52,"lam":{"binderInfo":"default","body":51,"name":28,"type":1}}"#,
            r#"{"def":{"name":23,"type":2,"value":52,"levelParams":[],"all":[23],"hints":{"regular":1},"safety":"safe"}}"#,
            r#"{"natVal":"1000000000000000000","ie":53}"#,
            r#"{"const":{"name":23,"us":[]},"ie":54}"#,
            r#"{"app":{"arg":53,"fn":54},"ie":55}"#,
            r#"{"const":{"name":22,"us":[]},"ie":56}"#,
            r#"{"app":{"arg":55,"fn":56},"ie":57}"#,
            r#"{"def":{"name":24,"type":1,"value":57,"levelParams":[],"all":[24],"hints":{"regular":2},"safety":"safe"}}"#,
            r#"{"const":{"name":24,"us":[]},"ie":58}"#,
            r#"{"app":{"arg":58,"fn":38},"ie":59}"#,
            r#"{"axiom":{"name":21,"type":59,"levelParams":[],"isUnsafe":false}}"#,
            r#"{"app":{"arg":57,"fn":38},"ie":60}"#,
            r#"{"const":{"name":21,"us":[]},"ie":61}"#,
            r#"{"thm":{"name":25,"type":60,"value":61,"levelParams":[],"all":[25]}}"#,
        ],
    )
}

/// spec 014 FR37: a recursor application on the side lazy delta reduction unfolds waits, when its
/// major premise takes long to reduce, for the other side, which lands on that side's earlier
/// form: `low (slow 10^18) =?= wrap` (`low` an abbreviation, unfolded first) is decided at once,
/// where reducing `slow 10^18` first never ends.
#[test]
fn a_recursor_whose_major_premise_computes_at_length_waits() {
    let r = verdict(recursor_waits(), Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// The first lines of the next two exports: `Q : Nat → Prop` (expression 38 `Q`), the constant
/// motive (40), `Nat.rec (fun _ => Nat) 0` (42), `fun _ ih => ih` (44), `Nat.rec … 0 (fun _ ih
/// => ih)` (45) and `slow n := Nat.rec (fun _ => Nat) 0 (fun _ ih => ih) n` (it recurses `n`
/// times; name 22).
const SLOW: [&str; 15] = [
    r#"{"sort":0,"ie":36}"#,
    r#"{"forallE":{"binderInfo":"default","body":36,"name":29,"type":1},"ie":37}"#,
    r#"{"axiom":{"name":20,"type":37,"levelParams":[],"isUnsafe":false}}"#,
    r#"{"const":{"name":20,"us":[]},"ie":38}"#,
    r#"{"const":{"name":9,"us":[1]},"ie":39}"#,
    r#"{"ie":40,"lam":{"binderInfo":"default","body":1,"name":29,"type":1}}"#,
    r#"{"app":{"arg":40,"fn":39},"ie":41}"#,
    r#"{"app":{"arg":6,"fn":41},"ie":42}"#,
    r#"{"ie":43,"lam":{"binderInfo":"default","body":5,"name":28,"type":1}}"#,
    r#"{"ie":44,"lam":{"binderInfo":"default","body":43,"name":27,"type":1}}"#,
    r#"{"app":{"arg":44,"fn":42},"ie":45}"#,
    r#"{"app":{"arg":5,"fn":45},"ie":46}"#,
    r#"{"ie":47,"lam":{"binderInfo":"default","body":46,"name":27,"type":1}}"#,
    r#"{"def":{"name":22,"type":2,"value":47,"levelParams":[],"all":[22],"hints":{"regular":1},"safety":"safe"}}"#,
    r#"{"natVal":"1000000000000000000","ie":48}"#,
];

/// spec 014 FR38: the arguments of a common regular head in lazy delta reduction are compared on
/// a budget: `wrapA =?= wrapB` (`wrapA := k (slow 10^18)`, `wrapB := k 0`, `k x := (fun _ => 0)
/// x`, equal heights) unfolds both to `k`, whose arguments' comparison never ends and whose
/// unfolding decides at once.
#[test]
fn a_common_head_s_arguments_are_compared_on_a_budget() {
    let mut lines = SLOW.to_vec();
    lines.extend([
        r#"{"ie":49,"lam":{"binderInfo":"default","body":6,"name":30,"type":1}}"#,
        r#"{"app":{"arg":5,"fn":49},"ie":50}"#,
        r#"{"ie":51,"lam":{"binderInfo":"default","body":50,"name":29,"type":1}}"#,
        r#"{"def":{"name":23,"type":2,"value":51,"levelParams":[],"all":[23],"hints":{"regular":1},"safety":"safe"}}"#,
        r#"{"const":{"name":22,"us":[]},"ie":52}"#,
        r#"{"app":{"arg":48,"fn":52},"ie":53}"#,
        r#"{"const":{"name":23,"us":[]},"ie":54}"#,
        r#"{"app":{"arg":53,"fn":54},"ie":55}"#,
        r#"{"def":{"name":24,"type":1,"value":55,"levelParams":[],"all":[24],"hints":{"regular":2},"safety":"safe"}}"#,
        r#"{"app":{"arg":6,"fn":54},"ie":56}"#,
        r#"{"def":{"name":25,"type":1,"value":56,"levelParams":[],"all":[25],"hints":{"regular":2},"safety":"safe"}}"#,
        r#"{"const":{"name":24,"us":[]},"ie":57}"#,
        r#"{"const":{"name":25,"us":[]},"ie":58}"#,
        r#"{"app":{"arg":58,"fn":38},"ie":59}"#,
        r#"{"axiom":{"name":21,"type":59,"levelParams":[],"isUnsafe":false}}"#,
        r#"{"app":{"arg":57,"fn":38},"ie":60}"#,
        r#"{"const":{"name":21,"us":[]},"ie":61}"#,
        r#"{"thm":{"name":26,"type":60,"value":61,"levelParams":[],"all":[26]}}"#,
    ]);
    let names = [
        "Q", "q", "slow", "k", "wrapA", "wrapB", "check", "n", "ih", "x", "y",
    ];
    let r = verdict(nat_export(&names, &lines), Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// spec 014 FR38: two applications of a recursor that lazy delta's cheap reduction left
/// unreduced (FR37) are compared argument by argument before their major premise is reduced in
/// full: `lowA =?= lowB` (`lowA := Nat.rec … 0 s (slow 10^18)`, `lowB := Nat.rec … zero' s (slow
/// 10^18)`, `zero' := 0`) holds by the arguments, where reducing `slow 10^18` never ends.
#[test]
fn stuck_recursor_applications_compare_their_arguments_first() {
    let mut lines = SLOW.to_vec();
    lines.extend([
        r#"{"def":{"name":23,"type":1,"value":6,"levelParams":[],"all":[23],"hints":{"regular":1},"safety":"safe"}}"#,
        r#"{"const":{"name":22,"us":[]},"ie":49}"#,
        r#"{"app":{"arg":48,"fn":49},"ie":50}"#,
        r#"{"app":{"arg":50,"fn":45},"ie":51}"#,
        r#"{"def":{"name":24,"type":1,"value":51,"levelParams":[],"all":[24],"hints":{"regular":3},"safety":"safe"}}"#,
        r#"{"const":{"name":23,"us":[]},"ie":52}"#,
        r#"{"app":{"arg":52,"fn":41},"ie":53}"#,
        r#"{"app":{"arg":44,"fn":53},"ie":54}"#,
        r#"{"app":{"arg":50,"fn":54},"ie":55}"#,
        r#"{"def":{"name":25,"type":1,"value":55,"levelParams":[],"all":[25],"hints":{"regular":3},"safety":"safe"}}"#,
        r#"{"const":{"name":24,"us":[]},"ie":56}"#,
        r#"{"const":{"name":25,"us":[]},"ie":57}"#,
        r#"{"app":{"arg":57,"fn":38},"ie":58}"#,
        r#"{"axiom":{"name":21,"type":58,"levelParams":[],"isUnsafe":false}}"#,
        r#"{"app":{"arg":56,"fn":38},"ie":59}"#,
        r#"{"const":{"name":21,"us":[]},"ie":60}"#,
        r#"{"thm":{"name":26,"type":59,"value":60,"levelParams":[],"all":[26]}}"#,
    ]);
    let names = [
        "Q", "q", "slow", "zero'", "lowA", "lowB", "check", "n", "ih", "x",
    ];
    let r = verdict(nat_export(&names, &lines), Duration::from_secs(60));
    assert!(r.is_ok(), "{r:?}");
}

/// spec 014 FR38: a common deep head's arguments are compared in full even after the entry
/// probe ran out of its budget on them (a probe that ran out found no difference): `deep (slow
/// 100000) =?= deep 0` (`deep x := Nat.rec (fun _ => Nat) x (fun _ ih => ih) 10^18`, height 10)
/// holds by its arguments, `slow 100000` reducing to `0` in more steps than the probe's budget,
/// where unfolding `deep` on both sides recurses 10^18 times (gruszka-verify's CFSG
/// `KernelD43.GX.eq`: `String.ofList` of two lists of 80,000 characters, 63 minutes and 89 GiB).
#[test]
fn a_deep_head_s_arguments_are_compared_in_full_after_the_probe_runs_out() {
    let mut lines = SLOW.to_vec();
    lines.extend([
        r#"{"natVal":"100000","ie":49}"#,
        r#"{"const":{"name":22,"us":[]},"ie":50}"#,
        r#"{"app":{"arg":49,"fn":50},"ie":51}"#,
        r#"{"app":{"arg":5,"fn":41},"ie":52}"#,
        r#"{"app":{"arg":44,"fn":52},"ie":53}"#,
        r#"{"app":{"arg":48,"fn":53},"ie":54}"#,
        r#"{"ie":55,"lam":{"binderInfo":"default","body":54,"name":29,"type":1}}"#,
        r#"{"def":{"name":23,"type":2,"value":55,"levelParams":[],"all":[23],"hints":{"regular":10},"safety":"safe"}}"#,
        r#"{"const":{"name":23,"us":[]},"ie":56}"#,
        r#"{"app":{"arg":51,"fn":56},"ie":57}"#,
        r#"{"app":{"arg":6,"fn":56},"ie":58}"#,
        r#"{"app":{"arg":58,"fn":38},"ie":59}"#,
        r#"{"axiom":{"name":21,"type":59,"levelParams":[],"isUnsafe":false}}"#,
        r#"{"app":{"arg":57,"fn":38},"ie":60}"#,
        r#"{"const":{"name":21,"us":[]},"ie":61}"#,
        r#"{"thm":{"name":26,"type":60,"value":61,"levelParams":[],"all":[26]}}"#,
    ]);
    let names = [
        "Q", "q", "slow", "deep", "unused", "unused2", "check", "n", "ih", "x", "y",
    ];
    let r = verdict(nat_export(&names, &lines), Duration::from_secs(30));
    assert!(r.is_ok(), "{r:?}");
}
