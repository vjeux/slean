//! `Lean.Meta.Tactic.Repeat` (`Lean/Meta/Tactic/Repeat.lean`): `repeat'Core`, `repeat'` and
//! `repeat1'`, generic over `[Monad m] [MonadExcept ε m] [MonadBacktrack s m] [MonadMCtx m]`.
//!
//! Compiled code (Mathlib) calls the generic symbols with instance dictionaries, so the port
//! builds the computation as a value of `m` through them ([`crate::generic`]): each step after a
//! monadic call is a continuation. Lean's own callers run it in `TacticM`
//! (`Lean.Elab.Tactic.Repeat`) and `MetaM` (`Lean.Meta.Tactic.SolveByElim`); their ports call the
//! direct-style [`repeat_core`] over [`RepeatM`].

use crate::generic::{Monad, app, erased, field};
use crate::runtime::TacticOps;
use lean_abi::lean::expr::MVarId;
use lean_abi::monad::{TacticM, TacticResult};
use lean_abi::{Array, Handle, List, Obj};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Tactic.Repeat";

unsafe extern "C" {
    fn l_Lean_MVarId_isAssigned___redArg(
        monad: *mut lean_object,
        mctx: *mut lean_object,
        g: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_observing_x3f___redArg(
        monad: *mut lean_object,
        backtrack: *mut lean_object,
        except: *mut lean_object,
        x: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_throwError___redArg(
        monad: *mut lean_object,
        error: *mut lean_object,
        msg: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_stringToMessageData(s: *mut lean_object) -> *mut lean_object;
}

/// The dictionaries `repeat'Core` takes, in its order.
#[derive(Clone)]
struct Dicts {
    monad: Monad,
    except: Obj,
    backtrack: Obj,
    mctx: Obj,
}

impl Dicts {
    /// `g.isAssigned : m Bool`.
    fn is_assigned(&self, g: &MVarId) -> Obj {
        unsafe {
            Obj::from_raw(l_Lean_MVarId_isAssigned___redArg(
                self.monad.0.clone().into_raw(),
                self.mctx.clone().into_raw(),
                g.clone().into_raw(),
            ))
        }
    }

    /// `observing? x : m (Option α)`.
    fn observing(&self, x: Obj) -> Obj {
        unsafe {
            Obj::from_raw(l_Lean_observing_x3f___redArg(
                self.monad.0.clone().into_raw(),
                self.backtrack.clone().into_raw(),
                self.except.clone().into_raw(),
                x.into_raw(),
            ))
        }
    }
}

fn prod(a: Obj, b: Obj) -> Obj {
    Obj::ctor(0, [a, b], 0)
}

fn boxed_bool(b: bool) -> Obj {
    Obj::boxed(b as usize)
}

/// `acc.appendList l`.
fn append_list(acc: Array<MVarId>, l: &List<MVarId>) -> Array<MVarId> {
    l.iter().fold(acc, |acc, g| acc.push(g.clone()))
}

/// `n = 0` for a `Nat` (small or big).
fn nat_is_zero(n: &Obj) -> bool {
    n.is_scalar() && n.unbox() == 0
}

/// `n - 1` for a positive `Nat`.
fn nat_pred(n: &Obj) -> Obj {
    unsafe { Obj::from_raw(lean_nat_sub(n.clone().into_raw(), lean_box(1))) }
}

/// `repeat'Core.go f n p goals stk acc : m (Bool × Array MVarId)`: `acc` are the goals not
/// revisited, `(goals :: stk).flatten` the goals still to do.
fn go(
    d: Dicts,
    f: Obj,
    n: Obj,
    p: bool,
    goals: List<MVarId>,
    stk: List<List<MVarId>>,
    acc: Array<MVarId>,
) -> Obj {
    let Some((g, goals)) = goals.view() else {
        return match stk.view() {
            None => d.monad.pure(prod(boxed_bool(p), acc.into_obj())),
            Some((goals, stk)) => go(d.clone(), f, n, p, goals.clone(), stk.clone(), acc),
        };
    };
    let (g, goals) = (g.clone(), goals.clone());
    let assigned = d.is_assigned(&g);
    let d2 = d.clone();
    d.monad.bind(assigned, move |assigned| {
        if assigned.unbox() != 0 {
            return go(
                d2.clone(),
                f.clone(),
                n.clone(),
                p,
                goals.clone(),
                stk.clone(),
                acc.clone(),
            );
        }
        if nat_is_zero(&n) {
            let acc = append_list(acc.clone().push(g.clone()), &goals);
            let acc = stk.iter().fold(acc, |acc, l| append_list(acc, l));
            return d2.monad.pure(prod(boxed_bool(p), acc.into_obj()));
        }
        let n = nat_pred(&n);
        let attempt = d2.observing(app(&f, [g.clone().into_obj()]));
        let (d3, f, goals, stk, acc, g) = (
            d2.clone(),
            f.clone(),
            goals.clone(),
            stk.clone(),
            acc.clone(),
            g.clone(),
        );
        d2.monad.bind(attempt, move |r| {
            if r.is_scalar() {
                // none
                go(
                    d3.clone(),
                    f.clone(),
                    n.clone(),
                    p,
                    goals.clone(),
                    stk.clone(),
                    acc.clone().push(g.clone()),
                )
            } else {
                let goals2 = unsafe { List::<MVarId>::from_raw(field(&r, 0).into_raw()) };
                go(
                    d3.clone(),
                    f.clone(),
                    n.clone(),
                    true,
                    goals2,
                    List::cons(goals.clone(), stk.clone()),
                    acc.clone(),
                )
            }
        })
    })
}

/// `acc.filterM fun g => not <$> g.isAssigned`, with the binds `Array.filterM` runs: its
/// `foldlM` loop (`fold i stop b := if i == stop then pure b else fold (i+1) stop (← f b as[i])`)
/// over the step `fun out g => do if (← not <$> g.isAssigned) then return out.push g else
/// return out`. The same binds in the same order: a user monad can tell them apart.
fn filter_unassigned(d: Dicts, acc: Array<MVarId>, i: usize, out: Array<MVarId>) -> Obj {
    let Some(g) = acc.get(i).cloned() else {
        return d.monad.pure(out.into_obj());
    };
    let unassigned = d
        .monad
        .map(d.is_assigned(&g), |b| boxed_bool(b.unbox() == 0));
    let d2 = d.clone();
    let step = d.monad.bind(unassigned, move |keep| {
        let out = if keep.unbox() != 0 {
            out.clone().push(g.clone())
        } else {
            out.clone()
        };
        d2.monad.pure(out.into_obj())
    });
    let d3 = d.clone();
    d.monad.bind(step, move |out| {
        let out = unsafe { Array::<MVarId>::from_raw(out.into_raw()) };
        filter_unassigned(d3.clone(), acc.clone(), i + 1, out)
    })
}

/// `repeat'Core f goals maxIters : m (Bool × List MVarId)`.
fn repeat_core_generic(d: Dicts, f: Obj, goals: List<MVarId>, max_iters: Obj) -> Obj {
    let run = go(
        d.clone(),
        f,
        max_iters,
        false,
        goals,
        List::nil(),
        Array::empty(),
    );
    let d2 = d.clone();
    d.monad.bind(run, move |r| {
        let progress = field(&r, 0);
        let acc = unsafe { Array::<MVarId>::from_raw(field(&r, 1).into_raw()) };
        let filtered = filter_unassigned(d2.clone(), acc, 0, Array::empty());
        let d3 = d2.clone();
        d2.monad.bind(filtered, move |l| {
            let l = unsafe { Array::<MVarId>::from_raw(l.into_raw()) };
            let list = List::from_vec(l.iter().cloned().collect());
            d3.monad.pure(prod(progress.clone(), list.into_obj()))
        })
    })
}

trait IntoObj {
    fn into_obj(self) -> Obj;
}

impl<T: Handle> IntoObj for T {
    fn into_obj(self) -> Obj {
        lean_abi::obj::into_obj(self)
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'Core._redArg",
fn l_Lean_Meta_repeat_x27Core___redArg(monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let d = Dicts {
        monad: Monad(Obj::from_raw(monad)),
        except: Obj::from_raw(except),
        backtrack: Obj::from_raw(backtrack),
        mctx: Obj::from_raw(mctx),
    };
    repeat_core_generic(d, Obj::from_raw(f), List::from_raw(goals), Obj::from_raw(max_iters))
        .into_raw()
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'Core",
fn l_Lean_Meta_repeat_x27Core(m: *mut lean_object, eps: *mut lean_object,
    s: *mut lean_object, monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let _ = (m, eps, s);
    l_Lean_Meta_repeat_x27Core___redArg(monad, except, backtrack, mctx, f, goals, max_iters)
});

/// `repeat' f goals maxIters = repeat'Core f goals maxIters <&> (·.2)`.
fn repeat_generic(d: Dicts, f: Obj, goals: List<MVarId>, max_iters: Obj) -> Obj {
    let core = repeat_core_generic(d.clone(), f, goals, max_iters);
    d.monad.map(core, |r| field(&r, 1))
}

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'._redArg",
fn l_Lean_Meta_repeat_x27___redArg(monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let d = Dicts {
        monad: Monad(Obj::from_raw(monad)),
        except: Obj::from_raw(except),
        backtrack: Obj::from_raw(backtrack),
        mctx: Obj::from_raw(mctx),
    };
    repeat_generic(d, Obj::from_raw(f), List::from_raw(goals), Obj::from_raw(max_iters))
        .into_raw()
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat'",
fn l_Lean_Meta_repeat_x27(m: *mut lean_object, eps: *mut lean_object,
    s: *mut lean_object, monad: *mut lean_object, except: *mut lean_object,
    backtrack: *mut lean_object, mctx: *mut lean_object, f: *mut lean_object,
    goals: *mut lean_object, max_iters: *mut lean_object) -> *mut lean_object,
unchecked,
{
    let _ = (m, eps, s);
    l_Lean_Meta_repeat_x27___redArg(monad, except, backtrack, mctx, f, goals, max_iters)
});

/// `repeat1' f goals maxIters`: `repeat'Core`, failing with "`repeat1'` made no progress" when
/// `f` never succeeded.
fn repeat1_generic(d: Dicts, error: Obj, f: Obj, goals: List<MVarId>, max_iters: Obj) -> Obj {
    let core = repeat_core_generic(d.clone(), f, goals, max_iters);
    let d2 = d.clone();
    d.monad.bind(core, move |r| {
        if field(&r, 0).unbox() != 0 {
            d2.monad.pure(field(&r, 1))
        } else {
            unsafe {
                let msg = l_Lean_stringToMessageData(
                    lean_abi::Str::new("`repeat1'` made no progress").into_raw(),
                );
                Obj::from_raw(l_Lean_throwError___redArg(
                    d2.monad.0.clone().into_raw(),
                    error.clone().into_raw(),
                    msg,
                ))
            }
        }
    })
}

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat1'._redArg",
fn l_Lean_Meta_repeat1_x27___redArg(monad: *mut lean_object, error: *mut lean_object,
    except: *mut lean_object, backtrack: *mut lean_object, mctx: *mut lean_object,
    f: *mut lean_object, goals: *mut lean_object, max_iters: *mut lean_object)
    -> *mut lean_object,
unchecked,
{
    let d = Dicts {
        monad: Monad(Obj::from_raw(monad)),
        except: Obj::from_raw(except),
        backtrack: Obj::from_raw(backtrack),
        mctx: Obj::from_raw(mctx),
    };
    repeat1_generic(d, Obj::from_raw(error), Obj::from_raw(f), List::from_raw(goals),
        Obj::from_raw(max_iters))
        .into_raw()
});

slean_leanobj::entry!(MODULE, "Lean.Meta.repeat1'",
fn l_Lean_Meta_repeat1_x27(m: *mut lean_object, eps: *mut lean_object,
    s: *mut lean_object, monad: *mut lean_object, error: *mut lean_object,
    except: *mut lean_object, backtrack: *mut lean_object, mctx: *mut lean_object,
    f: *mut lean_object, goals: *mut lean_object, max_iters: *mut lean_object)
    -> *mut lean_object,
unchecked,
{
    let _ = (m, eps, s);
    l_Lean_Meta_repeat1_x27___redArg(monad, error, except, backtrack, mctx, f, goals, max_iters)
});

/// The monad operations `repeat'Core` uses, for the direct-style form: whether a goal is
/// assigned, and `observing?` with the monad's backtracking.
pub trait RepeatM: Copy {
    /// `g.isAssigned`.
    fn is_assigned(self, g: &MVarId) -> TacticResult<bool>;
    /// `observing? x`.
    fn observing<T>(self, x: impl FnOnce(Self) -> TacticResult<T>) -> TacticResult<Option<T>>;
}

unsafe extern "C" {
    static l_Lean_Meta_instMonadMetaM: *mut lean_object;
    static l_Lean_Meta_instMonadMCtxMetaM: *mut lean_object;
}

/// `g.isAssigned` in `MetaM`: the generic definition at `MetaM`'s instances, run in `m`.
fn meta_is_assigned(m: lean_abi::monad::MetaM<'_>, g: &MVarId) -> TacticResult<bool> {
    let act = unsafe {
        Obj::from_raw(l_Lean_MVarId_isAssigned___redArg(
            inc(l_Lean_Meta_instMonadMetaM),
            inc(l_Lean_Meta_instMonadMCtxMetaM),
            g.clone().into_raw(),
        ))
    };
    let [a, b, c, d] = m.abi_args();
    let args = [a, b, c, d].map(|p| unsafe {
        lean_inc(p);
        Obj::from_raw(p)
    });
    let [a, b, c, d] = args;
    let r: TacticResult<Obj> =
        unsafe { lean_abi::monad::eio(app(&act, [a, b, c, d, erased()]).into_raw()) };
    r.map(|b| b.unbox() != 0)
}

/// A new reference to a borrowed object.
unsafe fn inc(p: *mut lean_object) -> *mut lean_object {
    unsafe { lean_inc(p) };
    p
}

impl<'a> RepeatM for TacticM<'a> {
    fn is_assigned(self, g: &MVarId) -> TacticResult<bool> {
        meta_is_assigned(self.term.meta, g)
    }

    fn observing<T>(self, x: impl FnOnce(Self) -> TacticResult<T>) -> TacticResult<Option<T>> {
        TacticOps::observing(self, x)
    }
}

/// `repeat'Core f goals maxIters` run in `M` (the port of the definition for Rust callers).
pub fn repeat_core<M: RepeatM>(
    m: M,
    mut f: impl FnMut(M, MVarId) -> TacticResult<List<MVarId>>,
    goals: List<MVarId>,
    max_iters: usize,
) -> TacticResult<(bool, List<MVarId>)> {
    // `go`, with the recursion as a loop over (n, p, goals, stk, acc).
    let (mut n, mut p) = (max_iters, false);
    let mut goals: Vec<MVarId> = goals.iter().cloned().collect();
    goals.reverse(); // a stack: the next goal is last
    let mut stk: Vec<Vec<MVarId>> = Vec::new();
    let mut acc: Vec<MVarId> = Vec::new();
    loop {
        let Some(g) = goals.pop() else {
            match stk.pop() {
                None => break,
                Some(next) => {
                    goals = next;
                    continue;
                }
            }
        };
        if m.is_assigned(&g)? {
            continue;
        }
        if n == 0 {
            acc.push(g);
            acc.extend(goals.drain(..).rev());
            while let Some(mut l) = stk.pop() {
                l.reverse();
                acc.extend(l);
            }
            break;
        }
        n -= 1;
        match m.observing(|m| f(m, g.clone()))? {
            Some(new_goals) => {
                p = true;
                stk.push(std::mem::take(&mut goals));
                goals = new_goals.iter().cloned().collect();
                goals.reverse();
            }
            None => acc.push(g),
        }
    }
    let mut kept = Vec::with_capacity(acc.len());
    for g in acc {
        if !m.is_assigned(&g)? {
            kept.push(g);
        }
    }
    Ok((p, List::from_vec(kept)))
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Repeat, meta_initialize_Lean_Meta_Tactic_Repeat,
        initialize_Lean_Meta_Tactic_Repeat;
    imports: [Lean_Meta_Basic: runtime_initialize_Lean_Meta_Basic, initialize_Lean_Meta_Basic,
        Init_Data_Nat_Internal_Linear: runtime_initialize_Init_Data_Nat_Internal_Linear,
        initialize_Init_Data_Nat_Internal_Linear,
        Init_Omega: runtime_initialize_Init_Omega, initialize_Init_Omega];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// The entry points, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_repeat_x27Core as *const (),
        l_Lean_Meta_repeat_x27Core___redArg as *const (),
        l_Lean_Meta_repeat_x27 as *const (),
        l_Lean_Meta_repeat_x27___redArg as *const (),
        l_Lean_Meta_repeat1_x27 as *const (),
        l_Lean_Meta_repeat1_x27___redArg as *const (),
        initialize_Lean_Meta_Tactic_Repeat as *const (),
        runtime_initialize_Lean_Meta_Tactic_Repeat as *const (),
        meta_initialize_Lean_Meta_Tactic_Repeat as *const (),
    ]
}
