//! Port of `Lean.Util.ParamMinimizer` (`src/Lean/Util/ParamMinimizer.lean`, Copyright (c) 2025
//! Amazon.com, Inc. or its affiliates, Apache 2.0): a minimizer of parameter bitmasks against
//! a monotonic predicate. Monad-generic: `search` runs over the caller's `Monad`
//! dictionary, its `M m := ReaderT Context (ExceptT Unit (StateT State m))` program as an explicit
//! machine (`init`, then `prune`) that stops at each `test` call and resumes in that call's
//! `bind` continuation. A continuation's Lean values are its captures (the `Monad` instance,
//! `test`, `initialMask`, `maxCalls` and the call count); the rest of the state is plain Rust data
//! (spec 003 FR13).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::init::prelude::Monad;
use lean_types::lean::util::param_minimizer::{Result as PmResult, ResultApi as _, Status};
use lean_types::prelude::*;

/// `State` but the call count: the current mask, the parameters `init` added and whether a
/// solution was found.
#[derive(Clone)]
struct State {
    cur: Vec<bool>,
    added: Vec<usize>,
    found: bool,
}

/// Where the machine resumes after a `tryCur`: in `init` at index `i` (its `add` done), or in
/// `prune` at recorded index `j` (the parameter `added[j]` erased).
#[derive(Clone, Copy)]
enum Phase {
    Init(usize),
    Prune(usize),
}

/// The captures every continuation carries: `[inst, test, initialMask, maxCalls, numCalls]`.
const INST: usize = 0;
const TEST: usize = 1;
const INITIAL: usize = 2;
const MAX_CALLS: usize = 3;
const NUM_CALLS: usize = 4;

fn mask(cur: &[bool]) -> LArray<Boxed<bool>> {
    LArray::from_vec(cur.iter().map(|b| Boxed::new(*b)).collect())
}

fn initial_bits(c: &[Obj]) -> Vec<bool> {
    LArray::<Boxed<bool>>::cast_ref(&c[INITIAL])
        .iter()
        .map(|b| b.get())
        .collect()
}

/// The end of `search`: the status from whether a solution was found and how `main` ended
/// (`Err(())` for `throw ()`).
fn done(c: &[Obj], r: Result<(), ()>, s: &State) -> Obj {
    let status = if s.found {
        match r {
            Ok(()) => Status::Precise,
            Err(()) => Status::Approx,
        }
    } else {
        Status::Missing
    };
    let num_calls = Nat::from_obj(c[NUM_CALLS].clone());
    Dict::of(&c[INST]).pure(PmResult::mk(status, mask(&s.cur), num_calls).into_obj())
}

/// `init`'s end (`Ok(())` once `tryCur` succeeded or every index was tried, `Err(())` for
/// `throw ()`), then `main`'s `if found then prune`.
fn after_init(c: Vec<Obj>, r: Result<(), ()>, s: State) -> Obj {
    match r {
        Ok(()) if s.found => {
            // `let mut k := added.size - 1` (natural subtraction).
            let k0 = s.added.len().saturating_sub(1);
            prune(c, k0, s)
        }
        _ => done(&c, r, &s),
    }
}

/// `init` from index `i`: `unless initialMask[i] do add i`, then `tryCur`, stopping at the first
/// success.
fn init(c: Vec<Obj>, i: usize, mut s: State) -> Obj {
    let initial = initial_bits(&c);
    if i >= initial.len() {
        return after_init(c, Ok(()), s);
    }
    if !initial[i] {
        // `add i`.
        s.added.push(i);
        s.cur[i] = true;
    }
    try_cur(c, Phase::Init(i), s)
}

/// `prune` from `j` down: each recorded parameter but the last, in reverse, erased and restored
/// unless `tryCur` still succeeds.
fn prune(c: Vec<Obj>, j: usize, mut s: State) -> Obj {
    if j == 0 {
        return done(&c, Ok(()), &s);
    }
    let j = j - 1;
    // `erase added[j]`.
    s.cur[s.added[j]] = false;
    try_cur(c, Phase::Prune(j), s)
}

/// `tryCur`: out of budget, `throw ()`; else one more `test` of the current mask (marking a
/// solution found when it holds), the machine resuming at `phase` in its continuation.
fn try_cur(mut c: Vec<Obj>, phase: Phase, s: State) -> Obj {
    let (max_calls, num_calls) = (Nat::cast_ref(&c[MAX_CALLS]), Nat::cast_ref(&c[NUM_CALLS]));
    if *max_calls > Nat::small(0) && num_calls >= max_calls {
        return resume(c, phase, Err(()), s);
    }
    c[NUM_CALLS] = num_calls.add(&Nat::small(1)).into_obj();
    let t = Closure::cast_ref(&c[TEST]).apply1(mask(&s.cur).into_obj());
    let d = Dict::of(&c[INST]);
    d.bind_with(t, c, move |c, b| {
        let mut s = s.clone();
        let ok = b.unbox() == Some(1);
        if ok {
            // `markFound`.
            s.found = true;
        }
        resume(c.to_vec(), phase, Ok(ok), s)
    })
}

/// The machine after `tryCur` returned `r` at `phase`.
fn resume(c: Vec<Obj>, phase: Phase, r: Result<bool, ()>, mut s: State) -> Obj {
    match (phase, r) {
        (_, Err(())) => done(&c, Err(()), &s),
        (Phase::Init(_), Ok(true)) => after_init(c, Ok(()), s),
        (Phase::Init(i), Ok(false)) => init(c, i + 1, s),
        (Phase::Prune(j), Ok(ok)) => {
            if !ok {
                // `restore added[j]`.
                s.cur[s.added[j]] = true;
            }
            prune(c, j, s)
        }
    }
}

/// `Lean.Util.ParamMinimizer.search initialMask test maxCalls`: `.precise` when `initialMask`
/// passes; else `init` then `prune`, `.approx` when the budget ran out after a solution was
/// found and `.missing` when none was.
#[lean_obj::lean_export("Lean.Util.ParamMinimizer.search", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn search(
    inst: Monad<Obj>,
    initial_mask: LArray<Boxed<bool>>,
    test: Obj,
    max_calls: Nat,
) -> Obj {
    let d = Dict::new(&inst);
    let t = Closure::cast_ref(&test).apply1(initial_mask.clone().into_obj());
    let caps = vec![
        d.inst(),
        test,
        initial_mask.into_obj(),
        max_calls.into_obj(),
        Nat::small(1).into_obj(),
    ];
    d.bind_with(t, caps, |c, b| {
        if b.unbox() == Some(1) {
            let initial = LArray::<Boxed<bool>>::from_obj(c[INITIAL].clone());
            return Dict::of(&c[INST])
                .pure(PmResult::mk(Status::Precise, initial, Nat::small(1)).into_obj());
        }
        let s0 = State {
            cur: initial_bits(c),
            added: Vec::new(),
            found: false,
        };
        init(c.to_vec(), 0, s0)
    })
}
