//! Port of `Lean.Util.ParamMinimizer` (`src/Lean/Util/ParamMinimizer.lean`, Copyright (c) 2025
//! Amazon.com, Inc. or its affiliates, Apache 2.0): a minimizer of parameter bitmasks against
//! a monotonic predicate. Monad-generic (PORTING.md): `search` runs over the caller's `Monad`
//! dictionary, its `M m := ReaderT Context (ExceptT Unit (StateT State m))` steps as Rust
//! continuations threading the `State` (kept when `throw ()` interrupts the search).

use crate::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::init::prelude::Monad;
use lean_types::lean::util::param_minimizer::{Result as PmResult, ResultApi as _, Status};
use lean_types::prelude::*;
use std::rc::Rc;

/// `State`: the current mask, the parameters `init` added, the `test` calls so far and whether
/// a solution was found.
#[derive(Clone)]
struct State {
    cur: Vec<bool>,
    added: Vec<usize>,
    num_calls: Nat,
    found: bool,
}

/// What the search's steps share: the dictionary and `Context`.
struct Ctx {
    d: Rc<Dict>,
    initial_mask: Vec<bool>,
    test: Closure,
    max_calls: Nat,
}

/// A step's continuation: the step's result (`Err(())` for `throw ()`) and the state.
type K<T> = Rc<dyn Fn(Result<T, ()>, State) -> Obj>;

fn mask(cur: &[bool]) -> LArray<Boxed<bool>> {
    LArray::from_vec(cur.iter().map(|b| Boxed::new(*b)).collect())
}

/// `tryCur`: out of budget, `throw ()`; else one more `test` of the current mask, marking a
/// solution found when it holds.
fn try_cur(c: &Rc<Ctx>, mut s: State, k: K<bool>) -> Obj {
    if c.max_calls > Nat::small(0) && s.num_calls >= c.max_calls {
        return k(Err(()), s);
    }
    s.num_calls = s.num_calls.add(&Nat::small(1));
    let t = c.test.apply1(mask(&s.cur).into_obj());
    c.d.bind(t, move |b| {
        let mut s = s.clone();
        if b.unbox() == Some(1) {
            // `markFound`.
            s.found = true;
            k(Ok(true), s)
        } else {
            k(Ok(false), s)
        }
    })
}

/// `init` from index `i`: `unless initialMask[i] do add i`, then `tryCur`, stopping at the first
/// success.
fn init(c: &Rc<Ctx>, i: usize, mut s: State, k: K<()>) -> Obj {
    if i >= c.initial_mask.len() {
        return k(Ok(()), s);
    }
    if !c.initial_mask[i] {
        // `add i`.
        s.added.push(i);
        s.cur[i] = true;
    }
    let c2 = c.clone();
    try_cur(
        c,
        s,
        Rc::new(move |r, s| match r {
            Err(()) => k(Err(()), s),
            Ok(true) => k(Ok(()), s),
            Ok(false) => init(&c2, i + 1, s, k.clone()),
        }),
    )
}

/// `prune` from `k` down: each recorded parameter but the last, in reverse, erased and restored
/// unless `tryCur` still succeeds.
fn prune(c: &Rc<Ctx>, j: usize, s: State, k: K<()>) -> Obj {
    if j == 0 {
        return k(Ok(()), s);
    }
    let j = j - 1;
    let i = s.added[j];
    let mut s = s;
    // `erase i`.
    s.cur[i] = false;
    let c2 = c.clone();
    try_cur(
        c,
        s,
        Rc::new(move |r, mut s| match r {
            Err(()) => k(Err(()), s),
            Ok(ok) => {
                if !ok {
                    // `restore i`.
                    s.cur[i] = true;
                }
                prune(&c2, j, s, k.clone())
            }
        }),
    )
}

/// `Lean.Util.ParamMinimizer.search initialMask test maxCalls`: `.precise` when `initialMask`
/// passes; else `init` then `prune`, `.approx` when the budget ran out after a solution was
/// found and `.missing` when none was.
pub fn search(
    inst: Monad<Obj>,
    initial_mask: LArray<Boxed<bool>>,
    test: Obj,
    max_calls: Nat,
) -> Obj {
    let d = Rc::new(Dict::new(&inst));
    let c = Rc::new(Ctx {
        d: d.clone(),
        initial_mask: initial_mask.iter().map(|b| b.get()).collect(),
        test: Closure::from_obj(test),
        max_calls,
    });
    let t = c.test.apply1(initial_mask.clone().into_obj());
    d.bind(t, move |b| {
        if b.unbox() == Some(1) {
            return c.d.pure(
                PmResult::mk(Status::Precise, initial_mask.clone(), Nat::small(1)).into_obj(),
            );
        }
        let s0 = State {
            cur: c.initial_mask.clone(),
            added: Vec::new(),
            num_calls: Nat::small(1),
            found: false,
        };
        let c2 = c.clone();
        // `main`: `init`, then `prune` once a solution was found.
        let done: K<()> = Rc::new(move |r, s: State| {
            let status = if s.found {
                match r {
                    Ok(()) => Status::Precise,
                    Err(()) => Status::Approx,
                }
            } else {
                Status::Missing
            };
            c2.d.pure(PmResult::mk(status, mask(&s.cur), s.num_calls.clone()).into_obj())
        });
        let c3 = c.clone();
        init(
            &c,
            0,
            s0,
            Rc::new(move |r, s| match r {
                Err(()) => done(Err(()), s),
                Ok(()) if s.found => {
                    // `let mut k := added.size - 1` (natural subtraction).
                    let k0 = s.added.len().saturating_sub(1);
                    prune(&c3, k0, s, done.clone())
                }
                Ok(()) => done(Ok(()), s),
            }),
        )
    })
}
