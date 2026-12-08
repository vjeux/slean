//! The `TacticM` layer of the monad runtime (PORT-DESIGN.md §3, "Hand-written once, as the
//! runtime every porter uses"), from the monad parts of `Lean/Elab/Tactic/Basic.lean` and the
//! `Tactic` section of `Lean/Elab/Term/TermElabM.lean`.
//!
//! `TacticM := ReaderT Tactic.Context (StateRefT Tactic.State TermElabM)`. The handle
//! ([`TacticM`], plain data in `lean_abi::monad`) holds the tactic context and the goals cell over
//! `TermM`; [`TacticOps`] gives it the operations tactic code is written with:
//! - the context (`elaborator`, `recover`) and closure-scoped rebuilds of it, as `withReader` does;
//! - the goal list (`getGoals`, `setGoals`); `Tactic.State` has one field, so the cell holds the
//!   list itself;
//! - `saveState` and `SavedState.restore`;
//! - the four ways tactic code catches exceptions, each named after the Lean function it ports
//!   and used exactly where Lean uses it: [`TacticOps::try_catch`] (`Tactic.tryCatch`, and every
//!   `try ... catch` written in `Lean/Elab/Tactic/Basic.lean` before the `MonadExcept` instance),
//!   [`TacticOps::try_catch_restore`] (`Tactic.tryCatchRestore`, the instance: every later
//!   `try ... catch`, `<|>`, `first`, `observing?`, `catchInternalId`),
//!   [`TacticOps::try_catch_runtime_ex`] (`tryCatchRuntimeEx`) and [`TacticOps::try_finally`];
//! - calls of `Tactic` closures (tactic elaborators in `tacticElabAttribute`, Lean's or users').
//!
//! The handle never keeps the contents of a state cell across a call into Lean code: cells are
//! read as owned values and written whole.

use lean_abi::init::prelude::{Name, Syntax};
use lean_abi::lean::elab::tactic::basic::Context;
use lean_abi::lean::elab::term::term_elab_m::{TacticSavedState, TacticState, TermSavedState};
use lean_abi::lean::exception::{Exception, ExceptionView};
use lean_abi::lean::expr::MVarId;
use lean_abi::monad::{CoreM, MetaM, StateRef, TacticM, TacticResult, TermM};
use lean_abi::{Closure, Handle, List, Obj};
use slean_rt::lean::*;

/// `ST.Ref` cells: read as an owned value, written whole (never borrowed across a call into Lean).
pub trait Cell<S: Handle> {
    /// `ST.Ref.get`.
    fn get(&self) -> S;
    /// `ST.Ref.set`.
    fn set(&self, v: S);
    /// `ST.Ref.modify`: `f` sees the value exclusively when nothing else holds it.
    fn modify(&self, f: impl FnOnce(S) -> S);
}

impl<S: Handle> Cell<S> for StateRef<S> {
    fn get(&self) -> S {
        unsafe { S::from_raw(lean_st_ref_get(self.as_raw())) }
    }

    fn set(&self, v: S) {
        unsafe { lean_dec(lean_st_ref_put(self.as_raw(), v.into_raw())) }
    }

    fn modify(&self, f: impl FnOnce(S) -> S) {
        let v = unsafe { S::from_raw(lean_st_ref_take(self.as_raw())) };
        self.set(f(v));
    }
}

unsafe extern "C" {
    fn l_Lean_Exception_isInterrupt(e: *mut lean_object) -> u8;
    fn l_Lean_Exception_isRuntime(e: *mut lean_object) -> u8;
    fn l_Lean_Elab_isAbortTacticException(e: *mut lean_object) -> u8;
    fn l_Lean_Elab_Term_saveState(
        ctx: *mut lean_object,
        st: *mut lean_object,
        mctx: *mut lean_object,
        mst: *mut lean_object,
        cctx: *mut lean_object,
        cst: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_Elab_Term_SavedState_restore(
        s: *mut lean_object,
        restore_info: u8,
        ctx: *mut lean_object,
        st: *mut lean_object,
        mctx: *mut lean_object,
        mst: *mut lean_object,
        cctx: *mut lean_object,
        cst: *mut lean_object,
    ) -> *mut lean_object;
}

/// `Exception.isInterrupt`.
pub fn is_interrupt(e: &Exception) -> bool {
    unsafe { l_Lean_Exception_isInterrupt(e.as_raw()) != 0 }
}

/// `Exception.isRuntime`: a resource limit (heartbeats, recursion depth).
pub fn is_runtime(e: &Exception) -> bool {
    unsafe { l_Lean_Exception_isRuntime(e.clone().into_raw()) != 0 }
}

/// `isAbortTacticException`.
pub fn is_abort_tactic(e: &Exception) -> bool {
    unsafe { l_Lean_Elab_isAbortTacticException(e.as_raw()) != 0 }
}

/// Whether `e` is an internal exception (`Exception.internal`).
pub fn is_internal(e: &Exception) -> bool {
    matches!(e.view(), ExceptionView::Internal { .. })
}

/// `TermElabM`'s `saveState` and `SavedState.restore`, run by Lean's own code until elaborator
/// core ports them (their rules: traces always kept, the info state kept unless `restoreInfo`).
fn term_save_state(t: TermM<'_>) -> TacticResult<TermSavedState> {
    let [a, b, c, d, e, f] = t.abi_args();
    unsafe { lean_abi::monad::eio(l_Lean_Elab_Term_saveState(a, b, c, d, e, f)) }
}

fn term_restore(t: TermM<'_>, s: &TermSavedState, restore_info: bool) -> TacticResult<()> {
    let [a, b, c, d, e, f] = t.abi_args();
    let r: TacticResult<Obj> = unsafe {
        lean_abi::monad::eio(l_Lean_Elab_Term_SavedState_restore(
            s.clone().into_raw(),
            restore_info as u8,
            a,
            b,
            c,
            d,
            e,
            f,
        ))
    };
    r.map(drop)
}

/// The operations of the `TacticM` handle (an extension trait: the handle is plain data in
/// lean-abi). Closures receive the handle they run in, which differs from `self` when the method
/// rebuilds a context.
pub trait TacticOps<'a>: Copy {
    /// The `TermElabM` handle underneath.
    fn term(self) -> TermM<'a>;
    /// The `MetaM` handle underneath.
    fn meta(self) -> MetaM<'a>;
    /// The `CoreM` handle underneath.
    fn core(self) -> CoreM<'a>;

    /// `(← read).elaborator`: the declaration name of the running tactic elaborator.
    fn elaborator(self) -> Name;
    /// `(← read).recover`: whether error recovery is on.
    fn recover(self) -> bool;
    /// `withReader (fun _ => ctx) x`.
    fn with_tactic_context<T>(
        self,
        ctx: Context,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `withReader ({ · with elaborator := n }) x`.
    fn with_elaborator<T>(
        self,
        n: Name,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `withRecover recover x`.
    fn with_recover<T>(
        self,
        recover: bool,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `withoutRecover x`.
    fn without_recover<T>(self, x: impl FnOnce(TacticM<'_>) -> TacticResult<T>) -> TacticResult<T>;
    /// Runs `x` with another `TermElabM` handle underneath (a `TermElabM` context change lifted
    /// through `TacticM`, e.g. `Term.withoutErrToSorry`).
    fn with_term<T>(
        self,
        term: TermM<'_>,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// Runs `x` with another `MetaM` handle underneath (a `MetaM` context change lifted through
    /// `TacticM`, e.g. `withMainContext`'s `MVarId.withContext`, `withReducible`).
    fn with_meta<T>(
        self,
        meta: MetaM<'_>,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T>;

    /// `getGoals`: the goal list, assigned goals included.
    fn get_goals(self) -> List<MVarId>;
    /// `setGoals`.
    fn set_goals(self, goals: List<MVarId>);
    /// `modify fun s => { goals := f s.goals }`.
    fn modify_goals(self, f: impl FnOnce(List<MVarId>) -> List<MVarId>);

    /// `Tactic.saveState`: the `TermElabM` state and the goals.
    fn save_state(self) -> TacticResult<TacticSavedState>;
    /// `Tactic.SavedState.restore s restoreInfo`: `TermElabM`'s restore, then the goals.
    fn restore(self, s: &TacticSavedState, restore_info: bool) -> TacticResult<()>;

    /// `Tactic.tryCatch`: no restore. As `Core.tryCatch` underneath, interrupts and runtime
    /// exceptions (resource limits) are not caught.
    fn try_catch<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        h: impl FnOnce(TacticM<'a>, Exception) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `Tactic.tryCatchRestore`, the `MonadExcept Exception TacticM` instance: the state saved
    /// before `x` is restored (`restoreInfo := false`) before `h` runs.
    fn try_catch_restore<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        h: impl FnOnce(TacticM<'a>, Exception) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `tryCatchRuntimeEx`: also catches runtime exceptions, never interrupts. No restore.
    fn try_catch_runtime_ex<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        h: impl FnOnce(TacticM<'a>, Exception) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `tryFinally x f`: `f` runs whether `x` succeeds or throws; `f`'s exception wins.
    fn try_finally<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        f: impl FnOnce(TacticM<'a>) -> TacticResult<()>,
    ) -> TacticResult<T>;
    /// `Tactic.orElse x y` (`x <|> y`): `x` without recovery, backtracking to `y` on failure.
    fn or_else<T>(
        self,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
        y: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
    ) -> TacticResult<T>;
    /// `observing? x` with `TacticM`'s backtracking: `none` (and the state before `x`) when `x`
    /// fails.
    fn observing<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
    ) -> TacticResult<Option<T>>;

    /// Applies a `Tactic` closure (`Syntax → TacticM Unit`, e.g. an entry of
    /// `tacticElabAttribute`) to `stx` in this handle.
    fn call_tactic(self, f: &Closure, stx: Syntax) -> TacticResult<()>;
}

impl<'a> TacticOps<'a> for TacticM<'a> {
    fn term(self) -> TermM<'a> {
        self.term
    }

    fn meta(self) -> MetaM<'a> {
        self.term.meta
    }

    fn core(self) -> CoreM<'a> {
        self.term.meta.core
    }

    fn elaborator(self) -> Name {
        self.ctx.elaborator().clone()
    }

    fn recover(self) -> bool {
        self.ctx.recover()
    }

    fn with_tactic_context<T>(
        self,
        ctx: Context,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T> {
        x(TacticM {
            ctx: &ctx,
            st: self.st,
            term: self.term,
        })
    }

    fn with_elaborator<T>(
        self,
        n: Name,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T> {
        self.with_tactic_context(self.ctx.clone().with_elaborator(n), x)
    }

    fn with_recover<T>(
        self,
        recover: bool,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T> {
        self.with_tactic_context(self.ctx.clone().with_recover(recover), x)
    }

    fn without_recover<T>(self, x: impl FnOnce(TacticM<'_>) -> TacticResult<T>) -> TacticResult<T> {
        self.with_recover(false, x)
    }

    fn with_term<T>(
        self,
        term: TermM<'_>,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T> {
        x(TacticM {
            ctx: self.ctx,
            st: self.st,
            term,
        })
    }

    fn with_meta<T>(
        self,
        meta: MetaM<'_>,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
    ) -> TacticResult<T> {
        let term = TermM {
            ctx: self.term.ctx,
            st: self.term.st,
            meta,
        };
        self.with_term(term, x)
    }

    fn get_goals(self) -> List<MVarId> {
        self.st.get().0
    }

    fn set_goals(self, goals: List<MVarId>) {
        self.st.set(TacticState(goals));
    }

    fn modify_goals(self, f: impl FnOnce(List<MVarId>) -> List<MVarId>) {
        self.st.modify(|s| TacticState(f(s.0)));
    }

    fn save_state(self) -> TacticResult<TacticSavedState> {
        let term = term_save_state(self.term)?;
        Ok(TacticSavedState::mk(term, self.st.get()))
    }

    fn restore(self, s: &TacticSavedState, restore_info: bool) -> TacticResult<()> {
        term_restore(self.term, s.term(), restore_info)?;
        self.st.set(s.tactic().clone());
        Ok(())
    }

    fn try_catch<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        h: impl FnOnce(TacticM<'a>, Exception) -> TacticResult<T>,
    ) -> TacticResult<T> {
        match x(self) {
            Err(e) if !is_interrupt(&e) && !is_runtime(&e) => h(self, e),
            r => r,
        }
    }

    fn try_catch_restore<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        h: impl FnOnce(TacticM<'a>, Exception) -> TacticResult<T>,
    ) -> TacticResult<T> {
        let b = self.save_state()?;
        self.try_catch(x, |t, e| {
            t.restore(&b, false)?;
            h(t, e)
        })
    }

    fn try_catch_runtime_ex<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        h: impl FnOnce(TacticM<'a>, Exception) -> TacticResult<T>,
    ) -> TacticResult<T> {
        match x(self) {
            Err(e) if !is_interrupt(&e) => h(self, e),
            r => r,
        }
    }

    fn try_finally<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
        f: impl FnOnce(TacticM<'a>) -> TacticResult<()>,
    ) -> TacticResult<T> {
        let r = x(self);
        f(self)?;
        r
    }

    fn or_else<T>(
        self,
        x: impl FnOnce(TacticM<'_>) -> TacticResult<T>,
        y: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
    ) -> TacticResult<T> {
        self.try_catch_restore(|t| t.without_recover(x), |t, _| y(t))
    }

    fn observing<T>(
        self,
        x: impl FnOnce(TacticM<'a>) -> TacticResult<T>,
    ) -> TacticResult<Option<T>> {
        // `observing?` saves, then runs `x` under the restoring `try ... catch` (which saves and
        // restores once more) and restores its own save in the handler: both restores bring back
        // the same state, so one is done.
        let s = self.save_state()?;
        self.try_catch(
            |t| x(t).map(Some),
            |t, _| {
                t.restore(&s, false)?;
                Ok(None)
            },
        )
    }

    fn call_tactic(self, f: &Closure, stx: Syntax) -> TacticResult<()> {
        let args = self.abi_args();
        unsafe {
            let mut v: [*mut lean_object; 10] = [core::ptr::null_mut(); 10];
            v[0] = stx.into_raw();
            for (i, a) in args.into_iter().enumerate() {
                lean_inc(a);
                v[i + 1] = a;
            }
            v[9] = lean_box(0);
            let r: TacticResult<Obj> =
                lean_abi::monad::eio(lean_apply_m(f.clone().into_raw(), 10, v.as_mut_ptr()));
            r.map(drop)
        }
    }
}
