//! Port of `Lean.Util.MonadBacktrack` (`src/Lean/Util/MonadBacktrack.lean`, Copyright (c) 2021
//! Microsoft Corporation, Apache 2.0): running an action and restoring the monad's saved state
//! when it fails or answers `none`/`false`. Monad-generic: plain Rust over the
//! caller's `Monad`, `MonadBacktrack`, `MonadExcept` and `MonadFinally` dictionaries.
//!
//! A continuation's Lean values are its captures (the instances, the action, the saved state),
//! the dictionaries rebuilt from the captured instances (spec 003 FR13).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Monad, MonadExcept, MonadExceptApi};
use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi};
use lean_types::prelude::*;

/// A `MonadExcept ε m` instance's operations (`throw`, `tryCatch`, each over the erased type).
struct Except {
    throw: Closure,
    try_catch: Closure,
}

impl Except {
    fn of(inst: &Obj) -> Except {
        let inst = MonadExcept::<Obj>::cast_ref(inst);
        Except {
            throw: Closure::cast_ref(inst.throw()).clone(),
            try_catch: Closure::cast_ref(inst.try_catch()).clone(),
        }
    }

    fn throw(&self, e: Obj) -> Obj {
        self.throw.apply2(Obj::boxed(0), e)
    }

    /// `try x catch e => handler caps e`.
    fn try_catch(
        &self,
        x: Obj,
        caps: Vec<Obj>,
        handler: impl Fn(&[Obj], Obj) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        let h = Closure::from_fn_with(caps, 1, move |c, mut a| handler(c, a.remove(0)));
        self.try_catch.apply3(Obj::boxed(0), x, h.into_obj())
    }
}

/// A `MonadBacktrack s m` instance's operations.
struct Backtrack {
    restore_state: Closure,
}

impl Backtrack {
    fn of(inst: &Obj) -> Backtrack {
        let inst = MonadBacktrack::<Obj>::cast_ref(inst);
        Backtrack {
            restore_state: Closure::cast_ref(inst.restore_state()).clone(),
        }
    }

    fn restore_state(&self, s: Obj) -> Obj {
        self.restore_state.apply1(s)
    }
}

/// `x; k caps` with `x`'s result dropped.
fn seq(d: &Dict, x: Obj, caps: Vec<Obj>, k: impl Fn(&[Obj]) -> Obj + Send + Sync + 'static) -> Obj {
    d.bind_with(x, caps, move |c, _| k(c))
}

/// The handler `fun e => do restoreState s; throw e` over captures `[inst, backtrack, except,
/// s]`.
fn restore_and_rethrow(c: &[Obj], e: Obj) -> Obj {
    let d = Dict::of(&c[0]);
    let x = Backtrack::of(&c[1]).restore_state(c[3].clone());
    seq(&d, x, vec![c[2].clone(), e], |c| {
        Except::of(&c[0]).throw(c[1].clone())
    })
}

/// `do restoreState s; end a` over captures `[inst, backtrack, s]`; `end`: `pure`, or `return` inside of a `try`.
fn restore_then(c: &[Obj], end: fn(&Dict, Obj) -> Obj, a: Obj) -> Obj {
    let d = Dict::of(&c[0]);
    let x = Backtrack::of(&c[1]).restore_state(c[2].clone());
    seq(&d, x, vec![c[0].clone(), a], move |c| {
        end(&Dict::of(&c[0]), c[1].clone())
    })
}

fn none() -> Obj {
    lean_types::Option::<Obj>::none().into_obj()
}

/// `Lean.commitWhenSome? x?`: `x?`, restoring the saved state when it answers `none` or throws
/// (the exception rethrown). `try match (← x?) with | some a => return some a | none => …; return none catch ex => …; throw ex`.
#[lean_obj::lean_export("Lean.commitWhenSome?", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn commit_when_some_q(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let save = inst_backtrack.save_state().clone();
    let caps = vec![
        d.inst(),
        inst_backtrack.into_obj(),
        inst_except.into_obj(),
        x,
    ];
    d.bind_with(save, caps, |c, s| {
        let d = Dict::of(&c[0]);
        let body = d.bind_with(
            c[3].take(),
            vec![c[0].clone(), c[1].clone(), s.clone()],
            |c, r| match lean_types::Option::<Obj>::cast_ref(&r).get() {
                Some(_) => Dict::of(&c[0]).returns(r),
                None => restore_then(c, Dict::returns, none()),
            },
        );
        let caps = vec![c[0].clone(), c[1].clone(), c[2].clone(), s];
        let x = Except::of(&c[2]).try_catch(body, caps, |c, e| {
            let d = Dict::of(&c[0]);
            let x = Backtrack::of(&c[1]).restore_state(c[3].clone());
            seq(&d, x, vec![c[0].clone(), c[2].clone(), e], |c| {
                // (the handler goes on where the monad does, after a `throw`)
                let thrown = Except::of(&c[1]).throw(c[2].clone());
                Dict::of(&c[0]).bind_with(thrown, vec![c[0].clone()], |c, r| {
                    Dict::of(&c[0]).falls_through(r)
                })
            })
        });
        d.after_try(x)
    })
}

/// `Lean.commitWhenSomeNoEx? x?`: `try commitWhenSome? x? catch _ => return none`.
#[lean_obj::lean_export("Lean.commitWhenSomeNoEx?", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn commit_when_some_no_ex_q(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let ex = Except::of(inst_except.as_obj());
    let x = commit_when_some_q(inst_monad, inst_backtrack, inst_except, x);
    let body = d.bind_with(x, vec![d.inst()], |c, r| Dict::of(&c[0]).falls_through(r));
    let x = ex.try_catch(body, vec![d.inst()], |c, _| Dict::of(&c[0]).returns(none()));
    d.after_try(x)
}

/// `Lean.commitWhen x`: `x`, restoring the saved state when it answers `false` or throws (the
/// exception rethrown).
#[lean_obj::lean_export("Lean.commitWhen", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn commit_when(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let save = inst_backtrack.save_state().clone();
    let caps = vec![
        d.inst(),
        inst_backtrack.into_obj(),
        inst_except.into_obj(),
        x,
    ];
    d.bind_with(save, caps, |c, s| {
        let d = Dict::of(&c[0]);
        let body = d.bind_with(
            c[3].take(),
            vec![c[0].clone(), c[1].clone(), s.clone()],
            |c, b| {
                if b.unbox() == Some(1) {
                    Dict::of(&c[0]).pure(Obj::boxed(1))
                } else {
                    restore_then(c, Dict::pure, Obj::boxed(0))
                }
            },
        );
        let caps = vec![c[0].clone(), c[1].clone(), c[2].clone(), s];
        Except::of(&c[2]).try_catch(body, caps, restore_and_rethrow)
    })
}

/// `Lean.commitIfNoEx x`: `x`, restoring the saved state when it throws (the exception rethrown).
#[lean_obj::lean_export("Lean.commitIfNoEx", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn commit_if_no_ex(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let save = inst_backtrack.save_state().clone();
    let caps = vec![
        d.inst(),
        inst_backtrack.into_obj(),
        inst_except.into_obj(),
        x,
    ];
    d.bind_with(save, caps, |c, s| {
        let caps = vec![c[0].take(), c[1].take(), c[2].clone(), s];
        Except::of(&c[2]).try_catch(c[3].take(), caps, restore_and_rethrow)
    })
}

/// `Lean.withoutModifyingState x`: `x`, the saved state restored afterwards (`try x finally
/// restoreState s`).
#[lean_obj::lean_export("Lean.withoutModifyingState", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn without_modifying_state(
    inst_monad: Monad<Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    x: Obj,
) -> Obj {
    use lean_types::init::control::except::MonadFinallyApi as _;
    let d = Dict::new(&inst_monad);
    let save = inst_backtrack.save_state().clone();
    let try_finally = inst_finally.try_finally_prime().clone();
    let caps = vec![d.inst(), inst_backtrack.into_obj(), try_finally, x];
    d.bind_with(save, caps, |c, s| {
        // `tryFinally x f := (·.1) <$> tryFinally' x (fun _ => f)`.
        let f = Closure::from_fn_with(vec![c[1].take(), s], 1, |c, _| {
            Backtrack::of(&c[0]).restore_state(c[1].take())
        });
        let r = Closure::from_obj(c[2].take()).into_apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            c[3].take(),
            f.into_obj(),
        );
        let first = |p: Obj| lean_types::Prod::<Obj, Obj>::cast_ref(&p).fst().clone();
        Dict::of(&c[0]).map(first, r)
    })
}

/// `Lean.observing? x`: `some (← x)`, restoring the saved state and answering `none` when it
/// throws: `try x catch _ => restoreState s; return none`.
#[lean_obj::lean_export("Lean.observing?", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn observing_q(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let save = inst_backtrack.save_state().clone();
    let caps = vec![
        d.inst(),
        inst_backtrack.into_obj(),
        inst_except.into_obj(),
        x,
    ];
    d.bind_with(save, caps, |c, s| {
        let d = Dict::of(&c[0]);
        let some = d.bind_with(c[3].take(), vec![c[0].clone()], |c, a| {
            Dict::of(&c[0]).pure(lean_types::Option::some(a).into_obj())
        });
        let body = d.bind_with(some, vec![c[0].clone()], |c, r| {
            Dict::of(&c[0]).falls_through(r)
        });
        let caps = vec![c[0].clone(), c[1].take(), s];
        let x =
            Except::of(&c[2]).try_catch(body, caps, |c, _| restore_then(c, Dict::returns, none()));
        d.after_try(x)
    })
}

/// `ExceptT.lift x = Except.ok <$> x` with the functor's `map`.
fn except_t_lift(map: &Obj, x: Obj) -> Obj {
    let ok = Closure::from_fn_with(vec![], 1, |_, mut a| {
        lean_types::init::prelude::Except::<Obj, Obj>::ok(a.remove(0)).into_obj()
    });
    Closure::cast_ref(map).apply4(Obj::boxed(0), Obj::boxed(0), ok.into_obj(), x)
}

/// `Lean.instMonadBacktrackExceptTOfMonad`: `saveState` and `restoreState` lifted into
/// `ExceptT ε m` (`ExceptT.lift x = Except.ok <$> x`).
#[lean_obj::lean_export("Lean.instMonadBacktrackExceptTOfMonad", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn inst_monad_backtrack_except_t_of_monad(
    inst_backtrack: MonadBacktrack<Obj>,
    inst_monad: Monad<Obj>,
) -> MonadBacktrack<Obj> {
    use lean_types::lean::util::monad_backtrack::MonadBacktrackApi as _;
    let map = inst_monad.to_applicative().to_functor().map().clone();
    let save = except_t_lift(&map, inst_backtrack.save_state().clone());
    let restore = Closure::from_fn_with(vec![map, inst_backtrack.into_obj()], 1, |c, mut a| {
        except_t_lift(&c[0], Backtrack::of(&c[1]).restore_state(a.remove(0)))
    });
    MonadBacktrack::mk(save, restore.into_obj())
}
