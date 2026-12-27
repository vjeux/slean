//! `TermElabM`'s runtime operations (`src/Lean/Elab/Term/TermElabM.lean`) on lean-types'
//! `TermM` handle, a `ReaderT Term.Context (StateRefT Term.State MetaM)` layer (spec 023):
//! the term context and state, lifting `MetaM` context changes, and save/restore through Lean's
//! code until `Term.SavedState.restore` is ported.

use crate::core::rt::views::*;
use crate::meta::imports::{self as lean, MetaContext, MetaResult, TermSavedState};
use lean_types::lean::elab::term::term_elab_m::{Context as TermContext, TermState};
use lean_types::monad::MetaM;

pub use lean_types::monad::TermM;

/// The result of a `TermElabM` computation.
pub type TermResult<T> = MetaResult<T>;

/// `TermElabM`'s runtime operations.
pub trait TermOps<'a> {
    /// The term context, borrowed for the handle's lifetime.
    fn context(&self) -> &'a TermContext;
    /// The `MetaM` layer.
    fn meta(&self) -> &MetaM<'a>;
    fn meta_mut(&mut self) -> &mut MetaM<'a>;
    /// Runs `f` with the term context `ctx` (`withReader`).
    fn with_term_ctx<R>(&mut self, ctx: &TermContext, f: impl FnOnce(&mut TermM<'_>) -> R) -> R;
    /// A `MetaM` context change seen from `TermElabM` (`mapMetaM`, e.g. `withLCtx` or
    /// `withReducible`): `f` runs with the `MetaM` context replaced by `ctx`, the term context
    /// and every state cell unchanged.
    fn with_meta_ctx<R>(&mut self, ctx: &MetaContext, f: impl FnOnce(&mut TermM<'_>) -> R) -> R;
    /// `withoutErrToSorry x`.
    fn without_err_to_sorry<R>(&mut self, f: impl FnOnce(&mut TermM<'_>) -> R) -> R;
    /// `(← get).pendingMVars`.
    fn pending_mvars(&self) -> List<MVarId>;
    /// `modify fun s => { s with pendingMVars }`.
    fn set_pending_mvars(&mut self, v: List<MVarId>);
    /// `Term.saveState`.
    fn save_state(&mut self) -> TermResult<TermSavedState>;
    /// `s.restore restoreInfo` (`Term.SavedState.restore`).
    fn restore(&mut self, s: &TermSavedState, restore_info: bool) -> TermResult<()>;
}

impl<'a> TermOps<'a> for TermM<'a> {
    fn context(&self) -> &'a TermContext {
        self.ctx()
    }
    fn meta(&self) -> &MetaM<'a> {
        self.inner()
    }
    fn meta_mut(&mut self) -> &mut MetaM<'a> {
        self.inner_mut()
    }
    #[inline]
    fn with_term_ctx<R>(&mut self, ctx: &TermContext, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
        self.with_ctx(ctx, f)
    }
    #[inline]
    fn with_meta_ctx<R>(&mut self, ctx: &MetaContext, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
        self.with_inner(|m| m.rebind(ctx), f)
    }
    #[inline]
    fn without_err_to_sorry<R>(&mut self, f: impl FnOnce(&mut TermM<'_>) -> R) -> R {
        let ctx = crate::core::rt::core_m::copy_of(self.ctx()).with_err_to_sorry(false);
        self.with_ctx(&ctx, f)
    }
    fn pending_mvars(&self) -> List<MVarId> {
        self.with_state(|s: &TermState| s.pending_m_vars().clone())
    }
    fn set_pending_mvars(&mut self, v: List<MVarId>) {
        self.state().update(|s| s.with_pending_m_vars(v));
    }
    fn save_state(&mut self) -> TermResult<TermSavedState> {
        lean::term_save_state(self)
    }
    fn restore(&mut self, s: &TermSavedState, restore_info: bool) -> TermResult<()> {
        lean::term_saved_state_restore(self, s.clone(), restore_info)
    }
}
