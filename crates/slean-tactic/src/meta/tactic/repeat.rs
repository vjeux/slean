//! `Lean.Meta.Tactic.Repeat` (`Lean/Meta/Tactic/Repeat.lean`): `repeat'Core`, `repeat'` and
//! `repeat1'`, generic over `[Monad m] [MonadExcept ε m] [MonadBacktrack s m] [MonadMCtx m]`.
//!
//! Compiled code (Mathlib) calls the generic symbols with instance dictionaries, so the port
//! builds the computation as a value of `m` through them ([`crate::generic`]): each step after a
//! monadic call is a continuation (spec 022 FR10: the same binds in the same order as Lean's
//! compiled generic code). Lean's own callers (`Lean.Elab.Tactic.Repeat`,
//! `Lean.Meta.Tactic.SolveByElim`) get specialized copies, so they never reach this code; a
//! direct-style form for Rust callers comes with the first of their ports.
//!
//! The three calls into compiled generic code (`MVarId.isAssigned`, `observing?`, `throwError`)
//! are in [`glue`] until typed calls (`import!`) replace them.

pub mod glue;

use crate::generic::Monad;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::containers::ListView;
use lean_types::lean::expr::MVarId;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// The dictionaries `repeat'Core` takes, in its order (`MonadExcept`'s and `MonadBacktrack`'s are
/// only passed on to `observing?`).
#[derive(Clone)]
pub struct Dicts {
    pub monad: Monad,
    pub except: Obj,
    pub backtrack: Obj,
    pub mctx: Obj,
}

fn pair(a: Obj, b: Obj) -> Obj {
    Prod::<Obj, Obj>::new(a, b).into_obj()
}

fn boxed_bool(b: bool) -> Obj {
    Obj::boxed(b as usize)
}

/// A `Bool` value of the monad (`box(0)` or `box(1)`).
fn is_true(b: &Obj) -> bool {
    b.unbox() == Some(1)
}

/// `acc.appendList l`.
fn append_list(acc: LArray<MVarId>, l: &List<MVarId>) -> LArray<MVarId> {
    l.iter().fold(acc, |acc, g| acc.push(g.clone()))
}

/// `repeat'Core.go f n p goals stk acc : m (Bool × Array MVarId)`: `acc` are the goals not
/// revisited, `(goals :: stk).flatten` the goals still to do.
fn go(
    d: Dicts,
    f: Obj,
    n: Nat,
    p: bool,
    goals: List<MVarId>,
    stk: List<List<MVarId>>,
    acc: LArray<MVarId>,
) -> Obj {
    let (g, goals) = match goals.view() {
        ListView::Cons { head, tail } => (head.clone(), tail.clone()),
        ListView::Nil => {
            return match stk.view() {
                ListView::Nil => d.monad.pure(pair(boxed_bool(p), acc.into_obj())),
                ListView::Cons { head, tail } => {
                    let (goals, stk) = (head.clone(), tail.clone());
                    go(d, f, n, p, goals, stk, acc)
                }
            };
        }
    };
    let assigned = glue::is_assigned(&d, &g);
    let d2 = d.clone();
    d.monad.bind(assigned, move |assigned| {
        let (d, f, n, goals, stk, acc, g) = (
            d2.clone(),
            f.clone(),
            n.clone(),
            goals.clone(),
            stk.clone(),
            acc.clone(),
            g.clone(),
        );
        if is_true(&assigned) {
            return go(d, f, n, p, goals, stk, acc);
        }
        if n.is_zero() {
            let acc = append_list(acc.push(g), &goals);
            let acc = stk.iter().fold(acc, |acc, l| append_list(acc, l));
            return d.monad.pure(pair(boxed_bool(p), acc.into_obj()));
        }
        let n = n.sub(&Nat::small(1));
        let attempt = glue::observing(
            &d,
            Closure::from_obj(f.clone()).apply(vec![g.clone().into_obj()]),
        );
        let d2 = d.clone();
        d.monad.bind(attempt, move |r| {
            let (d, f, n, goals, stk, acc, g) = (
                d2.clone(),
                f.clone(),
                n.clone(),
                goals.clone(),
                stk.clone(),
                acc.clone(),
                g.clone(),
            );
            match LOption::<List<MVarId>>::from_obj(r).get() {
                None => go(d, f, n, p, goals, stk, acc.push(g)),
                Some(goals2) => go(d, f, n, true, goals2.clone(), List::cons(goals, stk), acc),
            }
        })
    })
}

/// `acc.filterM fun g => not <$> g.isAssigned`, with the binds `Array.filterM` runs: its
/// `foldlM` loop (`fold i stop b := if i == stop then pure b else fold (i+1) stop (← f b as[i])`)
/// over the step `fun out g => do if (← not <$> g.isAssigned) then return out.push g else
/// return out`. The same binds in the same order: a user monad can tell them apart.
fn filter_unassigned(d: Dicts, acc: LArray<MVarId>, i: usize, out: LArray<MVarId>) -> Obj {
    let Some(g) = acc.get(i).cloned() else {
        return d.monad.pure(out.into_obj());
    };
    let unassigned = d
        .monad
        .map(glue::is_assigned(&d, &g), |b| boxed_bool(!is_true(&b)));
    let d2 = d.clone();
    let step = d.monad.bind(unassigned, move |keep| {
        let out = if is_true(&keep) {
            out.clone().push(g.clone())
        } else {
            out.clone()
        };
        d2.monad.pure(out.into_obj())
    });
    let d3 = d.clone();
    d.monad.bind(step, move |out| {
        filter_unassigned(d3.clone(), acc.clone(), i + 1, LArray::from_obj(out))
    })
}

/// `repeat'Core f goals maxIters : m (Bool × List MVarId)`.
pub fn repeat_core_generic(d: Dicts, f: Obj, goals: List<MVarId>, max_iters: Nat) -> Obj {
    let run = go(
        d.clone(),
        f,
        max_iters,
        false,
        goals,
        List::nil(),
        LArray::new(),
    );
    let d2 = d.clone();
    d.monad.bind(run, move |r| {
        let r = Prod::<Obj, LArray<MVarId>>::from_obj(r);
        let progress = r.fst().clone();
        let filtered = filter_unassigned(d2.clone(), r.snd().clone(), 0, LArray::new());
        let d3 = d2.clone();
        d2.monad.bind(filtered, move |l| {
            let l = LArray::<MVarId>::from_obj(l);
            let list = List::from_vec(l.iter().cloned().collect());
            d3.monad.pure(pair(progress.clone(), list.into_obj()))
        })
    })
}

/// `repeat' f goals maxIters = repeat'Core f goals maxIters <&> (·.2)`.
pub fn repeat_generic(d: Dicts, f: Obj, goals: List<MVarId>, max_iters: Nat) -> Obj {
    let core = repeat_core_generic(d.clone(), f, goals, max_iters);
    d.monad
        .map(core, |r| Prod::<Obj, Obj>::from_obj(r).snd().clone())
}

/// `repeat1' f goals maxIters`: `repeat'Core`, failing with "`repeat1'` made no progress" when
/// `f` never succeeded.
pub fn repeat1_generic(d: Dicts, error: Obj, f: Obj, goals: List<MVarId>, max_iters: Nat) -> Obj {
    let core = repeat_core_generic(d.clone(), f, goals, max_iters);
    let d2 = d.clone();
    d.monad.bind(core, move |r| {
        let r = Prod::<Obj, Obj>::from_obj(r);
        if is_true(r.fst()) {
            d2.monad.pure(r.snd().clone())
        } else {
            glue::throw_error(&d2, &error, glue::no_progress_message())
        }
    })
}
