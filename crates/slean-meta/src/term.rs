//! `TermElabM`'s runtime operations (Lean/Elab/Term/TermElabM.lean), on lean_abi's handle
//! (PORT-DESIGN.md §4): the term context and state, lifting `MetaM` context changes, and
//! save/restore through Lean's code until `Term.SavedState.restore` is ported.

use crate::basic::MetaM;
use lean_abi::lean::elab::term::term_elab_m::{
    Context as TermContext, TermSavedState as SavedState, TermState,
};
use lean_abi::lean::expr::MVarId;
use lean_abi::{Handle, List};
use slean_rt::lean::*;

pub use lean_abi::monad::{TermM, TermResult};

unsafe extern "C" {
    fn l_Lean_Elab_Term_saveState(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
        e: *mut lean_object,
        f: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_Elab_Term_SavedState_restore(
        s: *mut lean_object,
        restore_info: u8,
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
        e: *mut lean_object,
        f: *mut lean_object,
    ) -> *mut lean_object;
}

/// `TermElabM`'s runtime operations.
pub trait TermOps<'a>: Copy {
    /// The handle.
    fn h(&self) -> TermM<'a>;

    fn context(&self) -> &'a TermContext {
        self.h().ctx
    }

    /// The state (a new reference: never kept across a call into Lean code).
    fn state(&self) -> TermState {
        unsafe { TermState::from_raw(lean_st_ref_get(self.h().st.as_raw())) }
    }

    /// `modify f` on the state: `f` must not call into Lean code.
    fn modify(&self, f: impl FnOnce(TermState) -> TermState) {
        unsafe {
            let s = TermState::from_raw(lean_st_ref_take(self.h().st.as_raw()));
            lean_dec(lean_st_ref_put(self.h().st.as_raw(), f(s).into_raw()));
        }
    }

    /// Runs `f` with the term context `ctx`.
    fn with_context<T>(
        &self,
        ctx: &TermContext,
        f: impl FnOnce(TermM<'_>) -> TermResult<T>,
    ) -> TermResult<T> {
        f(TermM { ctx, ..self.h() })
    }

    /// Runs `f` on the `MetaM` handle `meta` (a `MetaM` context change lifted to `TermElabM`).
    fn with_meta<T>(
        &self,
        meta: MetaM<'_>,
        f: impl FnOnce(TermM<'_>) -> TermResult<T>,
    ) -> TermResult<T> {
        f(TermM { meta, ..self.h() })
    }

    /// `withoutErrToSorry x`.
    fn without_err_to_sorry<T>(&self, f: impl FnOnce(TermM<'_>) -> TermResult<T>) -> TermResult<T> {
        let ctx = self.context().clone().with_err_to_sorry(false);
        self.with_context(&ctx, f)
    }

    /// `(← get).pendingMVars`.
    fn pending_mvars(&self) -> List<MVarId> {
        self.state().pending_m_vars().clone()
    }

    /// `modify fun s => { s with pendingMVars }`.
    fn set_pending_mvars(&self, v: List<MVarId>) {
        self.modify(|s| s.with_pending_m_vars(v));
    }

    /// `Term.saveState`.
    fn save_state(&self) -> TermResult<SavedState> {
        let [a, b, c, d, e, f] = self.h().abi_args();
        unsafe { lean_abi::monad::eio(l_Lean_Elab_Term_saveState(a, b, c, d, e, f)) }
    }

    /// `s.restore restoreInfo` (`Term.SavedState.restore`).
    fn restore(&self, s: &SavedState, restore_info: bool) -> TermResult<()> {
        let [a, b, c, d, e, f] = self.h().abi_args();
        let r: TermResult<lean_abi::Obj> = unsafe {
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
}

impl<'a> TermOps<'a> for TermM<'a> {
    fn h(&self) -> TermM<'a> {
        *self
    }
}
