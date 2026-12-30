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
//!
//! `led-to-again.ndjson.zst` is `leanexport`'s output (Lean v4.36.0), compressed with zstd, of `led_to_again` in the following, where each theorem that it
//! names is an axiom instead: 500 terms that lead to one, `steps 500 true`, which 500 steps lead further.
//!
//! ```lean
//! def steps : Nat → Bool → Bool
//!   | 0, b => b
//!   | n + 1, b => steps n b
//! def asks (_ : Nat) (b : Bool) : Bool := steps 500 b
//! def all : Nat → Bool
//!   | 0 => true
//!   | n + 1 => asks n true && all n
//! set_option maxRecDepth 100000 in
//! theorem led_to_again : all 500 = true := by decide +kernel
//! ```
//!
//! `closed-bools.ndjson.zst` is made of ClosedBools.lean, beside it.
//!
//! `orbit-dec.ndjson.zst` is the same of `orbit_dec`, a theorem of the CFSG project's (github.com/AxiomMath/CFSG, Apache License 2.0),
//! CFSG/Quasithin/Background/H158TLab.lean: a labelling of 24 points is worked out in 16 rounds, for each two of 16 points once, by `decide +kernel`.
//! Of the two definitions with a string literal in them, which `getElem!` says at an index out of bounds, only the types are there: a literal of a
//! `String` made over axioms gets no verdict (spec 014 FR64).

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};
use std::sync::mpsc;
use std::time::Duration;

const LET_FOLD: &[u8] = include_bytes!("data/let-fold.ndjson.zst");

/// The evaluation-based kernel's verdict on `text`, which must come within `limit`.
fn verdict(text: Vec<u8>, limit: Duration) -> Result<(), slean_kernel::CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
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
    let mut s = String::from("{\"meta\":{}}\n");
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

/// spec 014 FR109: what many terms lead to is worked out once, as in Lean's kernel. The first proof took 3.5 million steps where 0.8 are enough. The
/// second one is refused by the limit that a file has unless it says otherwise (`maxHeartbeats` = 200,000 thousand steps) if that isn't so: it took 292
/// million, and takes 65. (Stock Lean's kernel counts between 60 and 80.)
#[test]
fn what_many_terms_lead_to_is_worked_out_once() {
    for (export, steps) in [
        (
            &include_bytes!("data/led-to-again.ndjson.zst")[..],
            1_600_000,
        ),
        (include_bytes!("data/orbit-dec.ndjson.zst"), 200_000_000),
    ] {
        let text = zstd::decode_all(export).expect("decompress the export");
        let limits = slean_kernel::nbe::Limits {
            steps: Some(steps),
            ..Default::default()
        };
        assert_eq!(checked_with(&text, 512 << 20, limits), Ok(()));
    }
}

/// spec 014 FR111: a closed `Bool` is run as a program beside the kernel's own way. That one takes 1.8 million steps for a list of 20,000 numbers that
/// is looked at twice (`Yes.long`); the program needs more memory than it may have at first, waits for it, and is done by the time that the kernel has
/// taken a tenth of its steps. The export's last two theorems have something else to compare behind it, and take all of the kernel's steps. (So does everything where a
/// release's kernel goes by other steps than the program's.)
#[test]
fn a_long_closed_computation_is_done_long_before_the_kernels_own_way() {
    let export = include_bytes!("data/closed-bools.ndjson.zst");
    let text = zstd::decode_all(&export[..]).expect("decompress the export");
    let text = String::from_utf8(text).expect("a text");
    let without_its_last = |text: &'_ str| {
        let at = text.rfind("\n{\"thm\":").expect("a theorem");
        text[..=at].to_string()
    };
    let limits = slean_kernel::nbe::Limits {
        steps: Some(300_000),
        ..Default::default()
    };
    let checked = |text: &str| checked_with(text.as_bytes(), 512 << 20, limits);
    let one = without_its_last(&text);
    let too_long = Err((Failure::Decline, "step budget exhausted".to_string()));
    let has_it = slean_kernel::nbe::HAS_THE_MACHINES_STEPS;
    let alone = if has_it { Ok(()) } else { too_long.clone() };
    assert_eq!(checked(&without_its_last(&one)), alone);
    assert_eq!(checked(&one), too_long);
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
    let mut s = String::from("{\"meta\":{}}\n");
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
    let mut s = String::from("{\"meta\":{}}\n");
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

/// What stops a check ([`slean_kernel::nbe::Limits::stop`]).
type Stop = &'static (dyn Fn() -> Option<slean_kernel::Limit> + Sync);

/// The export `text` checked on a thread with `stack` bytes of stack, within `limits`: how the first declaration fails that does.
fn checked_with(
    text: &[u8],
    stack: usize,
    limits: slean_kernel::nbe::Limits<'static>,
) -> Result<(), (Failure, String)> {
    let text = text.to_vec();
    let check = move || {
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let holding = slean_kernel::Loading::new(slean_kernel::NoLoader);
        let buffers = slean_kernel::nbe::Buffers::new();
        let mut w =
            slean_kernel::nbe::Worker::<false>::with_loader(&ex.store, &env, buffers, &holding);
        w.set_stack_room(stack);
        w.set_limits(limits);
        (0..ex.decls.len()).try_for_each(|k| {
            let checked = w.check(&ex.decls, k);
            checked.map_err(|e| (e.failure(), e.to_string()))
        })
    };
    let thread = std::thread::Builder::new().stack_size(stack).spawn(check);
    thread.expect("a thread").join().expect("no panic")
}

/// spec 014 FR15: a check takes at most its step budget and stops when cancelled (both polled
/// every few thousand counted steps), declining either way: the kernel on `addDecl` then leaves
/// the declaration to the reference, which times out or stops as Lean does. A small budget is
/// polled as soon as it runs out.
#[test]
fn a_check_declines_past_its_step_budget_or_when_cancelled() {
    let text = beta_ladder(100);
    let run = |steps: Option<u64>, stop: Option<Stop>| {
        let limits = slean_kernel::nbe::Limits {
            steps,
            stop,
            ..Default::default()
        };
        checked_with(&text, 512 << 20, limits)
    };
    // Positive controls: no bound, and bounds the check stays within.
    assert_eq!(run(None, None), Ok(()));
    assert_eq!(run(Some(u64::MAX / 2), Some(&|| None)), Ok(()));
    assert_eq!(
        run(Some(1), None),
        Err((Failure::Decline, "step budget exhausted".to_string()))
    );
    assert_eq!(
        run(Some(1), Some(&|| Some(slean_kernel::Limit::Cancelled))),
        Err((Failure::Decline, "cancelled".to_string()))
    );
    assert_eq!(
        run(Some(1), Some(&|| Some(slean_kernel::Limit::Memory))),
        Err((Failure::Decline, "out of memory".to_string()))
    );
}

/// spec 014 FR31: a declaration that's refused within its budget is refused, not given up: the check that's made again for the exception has a whole budget
/// of its own, however much of it the first one took.
#[test]
fn a_refusal_near_the_end_of_the_budget_is_a_refusal() {
    let right = String::from_utf8(beta_ladder(100)).expect("an export");
    // The same definition as `T → T`.
    let (at, wrong_at) = (
        r#""safety":"safe","type":1,"#,
        r#""safety":"safe","type":4,"#,
    );
    assert_eq!(right.matches(at).count(), 1);
    let wrong = right.replace(at, wrong_at);
    let run = |text: &str, steps: u64| {
        let limits = slean_kernel::nbe::Limits {
            steps: Some(steps),
            ..Default::default()
        };
        checked_with(text.as_bytes(), 512 << 20, limits).map_err(|(why, _)| why)
    };
    // The least budget that the right one gets by with, which takes about as many steps.
    let (mut less, mut enough) = (0, 1 << 20);
    assert_eq!(run(&right, enough), Ok(()));
    while less + 1 < enough {
        let steps = (less + enough) / 2;
        match run(&right, steps) {
            Ok(()) => enough = steps,
            Err(why) => {
                assert_eq!(why, Failure::Decline);
                less = steps;
            }
        }
    }
    assert!(enough > 100, "{enough}");
    assert_eq!(run(&wrong, enough + enough / 2), Err(Failure::Reject));
    assert_eq!(run(&wrong, enough / 2), Err(Failure::Decline));
}

/// An export of axioms `T : Type`, `z : T`, `f : T → T` and the definition
/// `deep : T := f (f (… (f z)))`, `n` applications deep.
fn deep_chain(n: u32) -> Vec<u8> {
    let mut s = String::from("{\"meta\":{}}\n");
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
                let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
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
                            .map_err(|e| (e.failure(), e.to_string()))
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
        Err((Failure::Decline, "out of stack".to_string()))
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
                let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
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
                            .map_err(|e| (e.failure(), e.to_string()))
                    })
                    .collect();
                let b: Vec<_> = (0..n)
                    .map(|k| {
                        table
                            .check(&ex.decls, k)
                            .map_err(|e| (e.failure(), e.to_string()))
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

/// spec 014 FR83: a common regular head's arguments are compared in full before it unfolds, as stock
/// Lean's `lazy_delta_reduction_step` does: `deep (slow 100000) =?= deep 0` (`deep x := Nat.rec (fun _
/// => Nat) x (fun _ ih => ih) 10^18`, height 10) holds by its arguments, `slow 100000` reducing to `0`,
/// where unfolding `deep` on both sides recurses 10^18 times.
#[test]
fn a_common_head_s_arguments_are_compared_in_full_before_it_unfolds() {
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

/// spec 014 FR101: `is_zero (up x 100000) =?= 0` for a variable `x`, where `up x n` is `Nat.succ` of `up x (n - 1)`: the form
/// of each of the 100,000 successors waits for the one below it, in no more stack than for one, and asks each time whether
/// the check is to stop. (By a call each they took more than the 32 MiB that this thread has to give.)
#[test]
fn a_chain_of_successors_is_followed_without_stack() {
    let mut lines = SLOW.to_vec();
    lines.extend([
        // `up x n := Nat.rec (fun _ => Nat) x (fun _ ih => Nat.succ ih) n`
        r#"{"app":{"arg":5,"fn":11},"ie":49}"#,
        r#"{"ie":50,"lam":{"binderInfo":"default","body":49,"name":28,"type":1}}"#,
        r#"{"ie":51,"lam":{"binderInfo":"default","body":50,"name":27,"type":1}}"#,
        r#"{"app":{"arg":12,"fn":41},"ie":52}"#,
        r#"{"app":{"arg":51,"fn":52},"ie":53}"#,
        r#"{"app":{"arg":5,"fn":53},"ie":54}"#,
        r#"{"ie":55,"lam":{"binderInfo":"default","body":54,"name":27,"type":1}}"#,
        r#"{"ie":56,"lam":{"binderInfo":"default","body":55,"name":29,"type":1}}"#,
        r#"{"forallE":{"binderInfo":"default","body":2,"name":29,"type":1},"ie":57}"#,
        r#"{"def":{"name":23,"type":57,"value":56,"levelParams":[],"all":[23],"hints":{"regular":1},"safety":"safe"}}"#,
        // `is_zero n := Nat.rec (fun _ => Nat) (Nat.succ Nat.zero) (fun _ _ => Nat.zero) n`
        r#"{"app":{"arg":6,"fn":11},"ie":58}"#,
        r#"{"ie":59,"lam":{"binderInfo":"default","body":6,"name":28,"type":1}}"#,
        r#"{"ie":60,"lam":{"binderInfo":"default","body":59,"name":27,"type":1}}"#,
        r#"{"app":{"arg":58,"fn":41},"ie":61}"#,
        r#"{"app":{"arg":60,"fn":61},"ie":62}"#,
        r#"{"app":{"arg":5,"fn":62},"ie":63}"#,
        r#"{"ie":64,"lam":{"binderInfo":"default","body":63,"name":27,"type":1}}"#,
        r#"{"def":{"name":24,"type":2,"value":64,"levelParams":[],"all":[24],"hints":{"regular":1},"safety":"safe"}}"#,
        // `q : Q 0` and `check : (x : Nat) → Q (is_zero (up x 100000)) := fun x => q`
        r#"{"natVal":"100000","ie":65}"#,
        r#"{"app":{"arg":6,"fn":38},"ie":66}"#,
        r#"{"axiom":{"name":21,"type":66,"levelParams":[],"isUnsafe":false}}"#,
        r#"{"const":{"name":23,"us":[]},"ie":67}"#,
        r#"{"app":{"arg":5,"fn":67},"ie":68}"#,
        r#"{"app":{"arg":65,"fn":68},"ie":69}"#,
        r#"{"const":{"name":24,"us":[]},"ie":70}"#,
        r#"{"app":{"arg":69,"fn":70},"ie":71}"#,
        r#"{"app":{"arg":71,"fn":38},"ie":72}"#,
        r#"{"forallE":{"binderInfo":"default","body":72,"name":29,"type":1},"ie":73}"#,
        r#"{"const":{"name":21,"us":[]},"ie":74}"#,
        r#"{"ie":75,"lam":{"binderInfo":"default","body":74,"name":29,"type":1}}"#,
        r#"{"thm":{"name":26,"type":73,"value":75,"levelParams":[],"all":[26]}}"#,
    ]);
    let names = [
        "Q", "q", "slow", "up", "is_zero", "unused", "check", "n", "ih", "x",
    ];
    let text = nat_export(&names, &lines);
    let all = slean_kernel::nbe::Limits::default();
    let with = |limits| checked_with(&text, 64 << 20, limits);
    assert_eq!(with(all), Ok(()));
    // Far fewer steps than there are successors: the check ends among them.
    let steps = Some(20_000);
    let ended = Err((Failure::Decline, "step budget exhausted".to_string()));
    assert_eq!(with(slean_kernel::nbe::Limits { steps, ..all }), ended);
    // As many as may wait (the last one's form is known), and one fewer.
    for (successors, right) in [(100_000, true), (99_999, false)] {
        let said = with(slean_kernel::nbe::Limits { successors, ..all });
        let deep = "a term nested past the scope's recursion depth".to_string();
        let deep = Err((Failure::Decline, deep));
        assert_eq!(said, if right { Ok(()) } else { deep }, "{successors}");
    }
}
