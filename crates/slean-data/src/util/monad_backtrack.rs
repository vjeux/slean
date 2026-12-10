//! Port of `Lean.Util.MonadBacktrack` (`src/Lean/Util/MonadBacktrack.lean`, Copyright (c) 2021
//! Microsoft Corporation, Apache 2.0): running an action and restoring the monad's saved state
//! when it fails or answers `none`/`false`. Monad-generic (PORTING.md): plain Rust over the
//! caller's `Monad`, `MonadBacktrack`, `MonadExcept` and `MonadFinally` dictionaries.

use crate::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Monad, MonadExcept};
use lean_types::lean::util::monad_backtrack::MonadBacktrack;
use lean_types::prelude::*;
use std::rc::Rc;

/// A `MonadExcept ε m` instance's operations (`throw`, `tryCatch`, each over the erased type).
#[derive(Clone)]
struct Except {
    throw: Closure,
    try_catch: Closure,
}

impl Except {
    fn new(inst: &MonadExcept<Obj>) -> Except {
        Except {
            throw: Closure::cast_ref(inst.throw()).clone(),
            try_catch: Closure::cast_ref(inst.try_catch()).clone(),
        }
    }

    fn throw(&self, e: Obj) -> Obj {
        self.throw.apply2(Obj::boxed(0), e)
    }

    /// `try x catch e => handler e`.
    fn try_catch(&self, x: Obj, handler: impl Fn(Obj) -> Obj + 'static) -> Obj {
        let h = Closure::from_fn(1, move |mut a| handler(a.remove(0)));
        self.try_catch.apply3(Obj::boxed(0), x, h.into_obj())
    }
}

/// A `MonadBacktrack s m` instance's operations.
#[derive(Clone)]
struct Backtrack {
    save_state: Obj,
    restore_state: Closure,
}

impl Backtrack {
    fn new(inst: &MonadBacktrack<Obj>) -> Backtrack {
        Backtrack {
            save_state: inst.save_state().clone(),
            restore_state: Closure::cast_ref(inst.restore_state()).clone(),
        }
    }

    fn restore_state(&self, s: Obj) -> Obj {
        self.restore_state.apply1(s)
    }
}

/// `x; k` with `x`'s result dropped.
fn seq(d: &Rc<Dict>, x: Obj, k: impl Fn() -> Obj + 'static) -> Obj {
    d.bind(x, move |_| k())
}

/// `Lean.commitWhenSome? x?`: `x?`, restoring the saved state when it answers `none` or throws
/// (the exception rethrown).
pub fn commit_when_some_q(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Rc::new(Dict::new(&inst_monad));
    let (bt, ex) = (Backtrack::new(&inst_backtrack), Except::new(&inst_except));
    let d1 = d.clone();
    d.bind(bt.save_state.clone(), move |s| {
        let (d2, bt2, s2) = (d1.clone(), bt.clone(), s.clone());
        let body = d1.bind(
            x.clone(),
            move |r| match lean_types::Option::<Obj>::cast_ref(&r).get() {
                Some(a) => d2.pure(lean_types::Option::some(a.clone()).into_obj()),
                None => {
                    let d3 = d2.clone();
                    seq(&d2, bt2.restore_state(s2.clone()), move || {
                        d3.pure(lean_types::Option::<Obj>::none().into_obj())
                    })
                }
            },
        );
        let (d4, bt3, ex2) = (d1.clone(), bt.clone(), ex.clone());
        ex.try_catch(body, move |e| {
            let ex3 = ex2.clone();
            seq(&d4, bt3.restore_state(s.clone()), move || {
                ex3.throw(e.clone())
            })
        })
    })
}

/// `Lean.commitWhenSomeNoEx? x?`: `commitWhenSome? x?`, an exception answering `none`.
pub fn commit_when_some_no_ex_q(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Rc::new(Dict::new(&inst_monad));
    let ex = Except::new(&inst_except);
    let body = commit_when_some_q(inst_monad, inst_backtrack, inst_except, x);
    ex.try_catch(body, move |_| {
        d.pure(lean_types::Option::<Obj>::none().into_obj())
    })
}

/// `Lean.commitWhen x`: `x`, restoring the saved state when it answers `false` or throws (the
/// exception rethrown).
pub fn commit_when(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Rc::new(Dict::new(&inst_monad));
    let (bt, ex) = (Backtrack::new(&inst_backtrack), Except::new(&inst_except));
    let d1 = d.clone();
    d.bind(bt.save_state.clone(), move |s| {
        let (d2, bt2, s2) = (d1.clone(), bt.clone(), s.clone());
        let body = d1.bind(x.clone(), move |b| {
            if b.unbox() == Some(1) {
                d2.pure(Obj::boxed(1))
            } else {
                let d3 = d2.clone();
                seq(&d2, bt2.restore_state(s2.clone()), move || {
                    d3.pure(Obj::boxed(0))
                })
            }
        });
        let (d4, bt3, ex2) = (d1.clone(), bt.clone(), ex.clone());
        ex.try_catch(body, move |e| {
            let ex3 = ex2.clone();
            seq(&d4, bt3.restore_state(s.clone()), move || {
                ex3.throw(e.clone())
            })
        })
    })
}

/// `Lean.commitIfNoEx x`: `x`, restoring the saved state when it throws (the exception rethrown).
pub fn commit_if_no_ex(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Rc::new(Dict::new(&inst_monad));
    let (bt, ex) = (Backtrack::new(&inst_backtrack), Except::new(&inst_except));
    let d1 = d.clone();
    d.bind(bt.save_state.clone(), move |s| {
        let (d2, bt2, ex2) = (d1.clone(), bt.clone(), ex.clone());
        ex.try_catch(x.clone(), move |e| {
            let ex3 = ex2.clone();
            seq(&d2, bt2.restore_state(s.clone()), move || {
                ex3.throw(e.clone())
            })
        })
    })
}

/// `Lean.withoutModifyingState x`: `x`, the saved state restored afterwards (`try x finally
/// restoreState s`).
pub fn without_modifying_state(
    inst_monad: Monad<Obj>,
    inst_finally: lean_types::init::control::except::MonadFinally<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    x: Obj,
) -> Obj {
    use lean_types::init::control::except::MonadFinallyApi as _;
    let d = Rc::new(Dict::new(&inst_monad));
    let bt = Backtrack::new(&inst_backtrack);
    let try_finally = Closure::cast_ref(inst_finally.try_finally_prime()).clone();
    let d1 = d.clone();
    d.bind(bt.save_state.clone(), move |s| {
        // `tryFinally x f := do let (a, _) ← tryFinally' x (fun _ => f); pure a`.
        let bt2 = bt.clone();
        let f = Closure::from_fn(1, move |_| bt2.restore_state(s.clone()));
        let r = try_finally.apply4(Obj::boxed(0), Obj::boxed(0), x.clone(), f.into_obj());
        let d2 = d1.clone();
        d1.bind(r, move |p| {
            d2.pure(lean_types::Prod::<Obj, Obj>::cast_ref(&p).fst().clone())
        })
    })
}

/// `Lean.observing? x`: `some <$> x`, restoring the saved state and answering `none` when it
/// throws.
pub fn observing_q(
    inst_monad: Monad<Obj>,
    inst_backtrack: MonadBacktrack<Obj>,
    inst_except: MonadExcept<Obj>,
    x: Obj,
) -> Obj {
    let d = Rc::new(Dict::new(&inst_monad));
    let (bt, ex) = (Backtrack::new(&inst_backtrack), Except::new(&inst_except));
    let d1 = d.clone();
    d.bind(bt.save_state.clone(), move |s| {
        let d2 = d1.clone();
        let body = d1.bind(x.clone(), move |a| {
            d2.pure(lean_types::Option::some(a).into_obj())
        });
        let (d3, bt2) = (d1.clone(), bt.clone());
        ex.try_catch(body, move |_| {
            let d4 = d3.clone();
            seq(&d3, bt2.restore_state(s.clone()), move || {
                d4.pure(lean_types::Option::<Obj>::none().into_obj())
            })
        })
    })
}

/// `Lean.instMonadBacktrackExceptTOfMonad`: `saveState` and `restoreState` lifted into
/// `ExceptT ε m` (`ExceptT.lift x = Except.ok <$> x`).
pub fn inst_monad_backtrack_except_t_of_monad(
    inst_backtrack: MonadBacktrack<Obj>,
    inst_monad: Monad<Obj>,
) -> MonadBacktrack<Obj> {
    use lean_types::lean::util::monad_backtrack::MonadBacktrackApi as _;
    let map = Rc::new(Closure::cast_ref(inst_monad.to_applicative().to_functor().map()).clone());
    let ok = Closure::from_fn(1, |mut a| {
        lean_types::init::prelude::Except::<Obj, Obj>::ok(a.remove(0)).into_obj()
    });
    let lift = {
        let (map, ok) = (map.clone(), ok.clone());
        move |x: Obj| map.apply4(Obj::boxed(0), Obj::boxed(0), ok.clone().into_obj(), x)
    };
    let bt = Backtrack::new(&inst_backtrack);
    let save = lift(bt.save_state.clone());
    let restore = Closure::from_fn(1, move |mut a| lift(bt.restore_state(a.remove(0))));
    MonadBacktrack::mk(save, restore.into_obj())
}
