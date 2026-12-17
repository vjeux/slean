//! `Lean.Meta.Tactic.Repeat` (`Lean/Meta/Tactic/Repeat.lean`): `repeat'Core`, `repeat'` and
//! `repeat1'`, generic over `[Monad m] [MonadExcept ε m] [MonadBacktrack s m] [MonadMCtx m]`.
//!
//! Compiled code (Mathlib) calls the generic symbols with instance dictionaries, so the port
//! builds the computation as a value of `m` through them ([`crate::tactic::generic`]): each step after a
//! monadic call is a continuation (spec 022 FR10: the same binds in the same order as Lean's
//! compiled generic code). Lean's own callers (`Lean.Elab.Tactic.Repeat`,
//! `Lean.Meta.Tactic.SolveByElim`) get specialized copies, so they never reach this code; a
//! direct-style form for Rust callers comes with the first of their ports.
//!
//! The three calls into compiled generic code (`MVarId.isAssigned`, `observing?`, `throwError`)
//! go through lean-calls at the caller's dictionaries; the entries are generated `export!`
//! (`ports.txt`, `(unchecked)`: dictionary forms are checked by the differential test instead,
//! spec 022 DEC-1).

use crate::tactic::generic::Monad;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::MonadExcept;
use lean_types::lean::exception::MonadError;
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::MessageData;
use lean_types::lean::metavar_context::MonadMCtx;
use lean_types::lean::util::monad_backtrack::MonadBacktrack;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

/// Lean's closed term ``m!"`repeat1'` made no progress"``.
static NO_PROGRESS: LeanStatic<MessageData> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NO_PROGRESS.set(crate::tactic::calls::string_to_message_data(
        "`repeat1'` made no progress",
    ));
}

/// The dictionaries `repeat'Core` takes, in its order (`MonadExcept`'s and `MonadBacktrack`'s are
/// only passed on to `observing?`).
#[derive(Clone)]
pub struct Dicts {
    pub monad: Monad,
    pub except: MonadExcept<Obj>,
    pub backtrack: MonadBacktrack<Obj>,
    pub mctx: MonadMCtx<Obj>,
}

impl Dicts {
    /// The dictionaries as a continuation's first four captures, and back.
    fn caps(&self) -> Vec<Obj> {
        vec![
            self.monad.0.clone().into_obj(),
            self.except.clone().into_obj(),
            self.backtrack.clone().into_obj(),
            self.mctx.clone().into_obj(),
        ]
    }

    fn of_caps(c: &[Obj]) -> Dicts {
        Dicts {
            monad: Monad(lean_types::init::prelude::Monad::from_obj(c[0].clone())),
            except: MonadExcept::from_obj(c[1].clone()),
            backtrack: MonadBacktrack::from_obj(c[2].clone()),
            mctx: MonadMCtx::from_obj(c[3].clone()),
        }
    }
}

/// `g.isAssigned : m Bool`.
fn is_assigned(d: &Dicts, g: &MVarId) -> Obj {
    crate::data::vocab::metavar_context::mvar_id_is_assigned(
        d.monad.0.clone(),
        d.mctx.clone(),
        g.clone(),
    )
}

/// `observing? x : m (Option α)`.
fn observing(d: &Dicts, x: Obj) -> Obj {
    crate::data::util::monad_backtrack::observing_q(
        d.monad.0.clone(),
        d.backtrack.clone(),
        d.except.clone(),
        x,
    )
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
    let assigned = is_assigned(&d, &g);
    let st = GoState {
        d: d.clone(),
        f,
        n,
        goals,
        stk,
        acc,
        g,
    };
    d.monad.bind_with(assigned, st.caps(), move |c, assigned| {
        let GoState {
            d,
            f,
            n,
            goals,
            stk,
            acc,
            g,
        } = GoState::of_caps(c);
        if is_true(&assigned) {
            return go(d, f, n, p, goals, stk, acc);
        }
        if n.is_zero() {
            let acc = append_list(acc.push(g), &goals);
            let acc = stk.iter().fold(acc, |acc, l| append_list(acc, l));
            return d.monad.pure(pair(boxed_bool(p), acc.into_obj()));
        }
        let n = n.sub(&Nat::small(1));
        let attempt = observing(
            &d,
            Closure::from_obj(f.clone()).apply(vec![g.clone().into_obj()]),
        );
        let st = GoState {
            d: d.clone(),
            f,
            n,
            goals,
            stk,
            acc,
            g,
        };
        d.monad.bind_with(attempt, st.caps(), move |c, r| {
            let GoState {
                d,
                f,
                n,
                goals,
                stk,
                acc,
                g,
            } = GoState::of_caps(c);
            match LOption::<List<MVarId>>::from_obj(r).get() {
                None => go(d, f, n, p, goals, stk, acc.push(g)),
                Some(goals2) => go(d, f, n, true, goals2.clone(), List::cons(goals, stk), acc),
            }
        })
    })
}

/// `go`'s state between its binds, as the continuations' captures.
struct GoState {
    d: Dicts,
    f: Obj,
    n: Nat,
    goals: List<MVarId>,
    stk: List<List<MVarId>>,
    acc: LArray<MVarId>,
    g: MVarId,
}

impl GoState {
    fn caps(self) -> Vec<Obj> {
        let mut c = self.d.caps();
        c.extend([
            self.f,
            self.n.into_obj(),
            self.goals.into_obj(),
            self.stk.into_obj(),
            self.acc.into_obj(),
            self.g.into_obj(),
        ]);
        c
    }

    fn of_caps(c: &[Obj]) -> GoState {
        GoState {
            d: Dicts::of_caps(c),
            f: c[4].clone(),
            n: Nat::from_obj(c[5].clone()),
            goals: List::from_obj(c[6].clone()),
            stk: List::from_obj(c[7].clone()),
            acc: LArray::from_obj(c[8].clone()),
            g: MVarId::from_obj(c[9].clone()),
        }
    }
}

/// `acc.filterM fun g => not <$> g.isAssigned`, with the binds `Array.filterM` runs: its
/// `foldlM` loop (`fold i stop b := if i == stop then pure b else fold (i+1) stop (← f b as[i])`)
/// over the step `fun out g => do if (← not <$> g.isAssigned) then return out.push g else
/// return out`. The same binds in the same order: a user monad can tell them apart.
fn filter_unassigned(d: Dicts, acc: LArray<MVarId>, i: usize, out: LArray<MVarId>) -> Obj {
    let Some(g) = acc.get(i).cloned() else {
        return d.monad.pure(out.into_obj());
    };
    let unassigned = d.monad.map_with(is_assigned(&d, &g), Vec::new(), |_, b| {
        boxed_bool(!is_true(&b))
    });
    let mut caps = d.caps();
    caps.extend([out.into_obj(), g.into_obj()]);
    let step = d.monad.bind_with(unassigned, caps, |c, keep| {
        let (out, g) = (LArray::<MVarId>::cast_ref(&c[4]).clone(), &c[5]);
        let out = if is_true(&keep) {
            out.push(MVarId::cast_ref(g).clone())
        } else {
            out
        };
        Dicts::of_caps(c).monad.pure(out.into_obj())
    });
    let mut caps = d.caps();
    caps.push(acc.into_obj());
    d.monad.bind_with(step, caps, move |c, out| {
        let acc = LArray::<MVarId>::cast_ref(&c[4]).clone();
        filter_unassigned(Dicts::of_caps(c), acc, i + 1, LArray::from_obj(out))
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
    d.monad.bind_with(run, d.caps(), |c, r| {
        let r = Prod::<Obj, LArray<MVarId>>::from_obj(r);
        let progress = r.fst().clone();
        let d = Dicts::of_caps(c);
        let filtered = filter_unassigned(d.clone(), r.snd().clone(), 0, LArray::new());
        let mut caps = d.caps();
        caps.push(progress);
        d.monad.bind_with(filtered, caps, |c, l| {
            let l = LArray::<MVarId>::from_obj(l);
            let list = List::from_vec(l.iter().cloned().collect());
            Dicts::of_caps(c)
                .monad
                .pure(pair(c[4].clone(), list.into_obj()))
        })
    })
}

/// `repeat' f goals maxIters = repeat'Core f goals maxIters <&> (·.2)`.
pub fn repeat_generic(d: Dicts, f: Obj, goals: List<MVarId>, max_iters: Nat) -> Obj {
    let core = repeat_core_generic(d.clone(), f, goals, max_iters);
    d.monad.map_with(core, Vec::new(), |_, r| {
        Prod::<Obj, Obj>::from_obj(r).snd().clone()
    })
}

/// `repeat1' f goals maxIters`: `repeat'Core`, failing with "`repeat1'` made no progress" when
/// `f` never succeeded.
pub fn repeat1_generic(
    d: Dicts,
    error: MonadError<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    let core = repeat_core_generic(d.clone(), f, goals, max_iters);
    let mut caps = d.caps();
    caps.push(error.into_obj());
    d.monad.bind_with(core, caps, |c, r| {
        let r = Prod::<Obj, Obj>::from_obj(r);
        let d = Dicts::of_caps(c);
        if is_true(r.fst()) {
            d.monad.pure(r.snd().clone())
        } else {
            let error = MonadError::<Obj>::cast_ref(&c[4]).clone();
            crate::env::exception::throw_error(d.monad.0.clone(), error, NO_PROGRESS.get().clone())
        }
    })
}

// The generated entries' signatures (ports.txt; the erased type arguments are not passed on).

/// `repeat'Core` for compiled callers.
#[lean_obj::lean_export("Lean.Meta.repeat'Core", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7, x8, x9))]
pub fn repeat_core_export(
    monad: lean_types::init::prelude::Monad<Obj>,
    except: MonadExcept<Obj>,
    backtrack: MonadBacktrack<Obj>,
    mctx: MonadMCtx<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    let d = Dicts {
        monad: Monad(monad),
        except,
        backtrack,
        mctx,
    };
    repeat_core_generic(d, f, goals, max_iters)
}

/// `repeat'` for compiled callers.
#[lean_obj::lean_export("Lean.Meta.repeat'", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7, x8, x9))]
pub fn repeat_export(
    monad: lean_types::init::prelude::Monad<Obj>,
    except: MonadExcept<Obj>,
    backtrack: MonadBacktrack<Obj>,
    mctx: MonadMCtx<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    let d = Dicts {
        monad: Monad(monad),
        except,
        backtrack,
        mctx,
    };
    repeat_generic(d, f, goals, max_iters)
}

/// `repeat1'` for compiled callers (its closed term built first: the init hook is not wired yet).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.repeat1'", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7, x8, x9, x10))]
pub fn repeat1_export(
    monad: lean_types::init::prelude::Monad<Obj>,
    error: MonadError<Obj>,
    except: MonadExcept<Obj>,
    backtrack: MonadBacktrack<Obj>,
    mctx: MonadMCtx<Obj>,
    f: Obj,
    goals: List<MVarId>,
    max_iters: Nat,
) -> Obj {
    crate::tactic::init_ports();
    let d = Dicts {
        monad: Monad(monad),
        except,
        backtrack,
        mctx,
    };
    repeat1_generic(d, error, f, goals, max_iters)
}
