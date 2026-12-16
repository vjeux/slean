//! The `TacticM` layer of the monad runtime (PORT-DESIGN.md §3, SAFETY.md §3, spec 021, spec 022),
//! from the monad parts of `Lean/Elab/Tactic/Basic.lean` and the `Tactic` section of
//! `Lean/Elab/Term/TermElabM.lean`, on `lean_types::monad::TacticM` (elaborator core's `Layer`:
//! `&mut` handles, state guards).
//!
//! `TacticM := ReaderT Tactic.Context (StateRefT Tactic.State TermElabM)`. `Tactic.State` has one
//! field, so its cell holds the goal list itself. [`TacticOps`] gives the handle:
//! - the context (`elaborator`, `recover`) and closure-scoped rebuilds of it, as `withReader`;
//! - the goal list (`getGoals`, `setGoals`), through the state guard;
//! - `saveState` and `SavedState.restore`;
//! - the restoring catch, `Tactic.tryCatchRestore` (the `MonadExcept Exception TacticM` instance:
//!   every `try … catch`, `<|>`, `first` and `observing?` Lean writes after that instance), and
//!   `orElse` and `observing?` on it. The other flavours are lean_obj's, whose rules are Lean's in
//!   every layer: `Tactic.tryCatch` (and every catch Lean writes in `Basic.lean` before the
//!   instance: `evalTactic`, `closeUsingOrAdmit`, `run`) is `lean_obj::except::try_catch`,
//!   `tryCatchRuntimeEx` is `try_catch_runtime` (spec 022 FR6);
//! - calls of `Tactic` closures (the entries of `tacticElabAttribute`, Lean's or users').

use crate::meta::basic::MetaOps;
use lean_obj::closure::Closure;
use lean_obj::except::try_catch;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::basic::{Context, ContextApi};
use lean_types::lean::elab::term::term_elab_m::{
    TacticSavedState, TacticSavedStateApi, TacticState, TacticStateApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::basic::{Context as MetaContext, ContextApi as MetaContextApi};
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::TacticM;

use crate::meta::term::TermOps;

/// The result of a `TacticM` computation.
pub type TacticResult<T> = Result<T, Exception>;

/// The operations of the `TacticM` handle (an extension trait over the generic `Layer`).
pub trait TacticOps {
    /// `(← read).elaborator`: the declaration name of the running tactic elaborator.
    fn elaborator(&self) -> &Name;
    /// `(← read).recover`: whether error recovery is on.
    fn recover(&self) -> bool;
    /// `withReader (fun _ => ctx) f`.
    fn with_tactic_context<R>(&mut self, ctx: Context, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R;
    /// `withReader ({ · with elaborator := n }) f`.
    fn with_elaborator<R>(&mut self, n: Name, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R;
    /// `withRecover recover f`.
    fn with_recover<R>(&mut self, recover: bool, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R;
    /// `withoutRecover f`.
    fn without_recover<R>(&mut self, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R;

    /// `getGoals`: the goal list, assigned goals included.
    fn get_goals(&self) -> List<MVarId>;
    /// `setGoals goals`.
    fn set_goals(&mut self, goals: List<MVarId>);
    /// `modify fun s => { goals := f s.goals }`, the list exclusive when nothing else holds it.
    fn modify_goals(&mut self, f: impl FnOnce(List<MVarId>) -> List<MVarId>);

    /// `Tactic.saveState`: the `TermElabM` state and the goals.
    fn save_state(&mut self) -> TacticResult<TacticSavedState>;
    /// `Tactic.SavedState.restore s restoreInfo`: `TermElabM`'s restore, then the goals
    /// (spec 022 FR7).
    fn restore(&mut self, s: &TacticSavedState, restore_info: bool) -> TacticResult<()>;

    /// `Tactic.tryCatchRestore x h`, the `MonadExcept Exception TacticM` instance: the state saved
    /// before `x` is restored without info before `h` runs; interrupts and runtime exceptions pass
    /// (spec 022 FR6).
    fn try_catch_restore<R>(
        &mut self,
        x: impl FnOnce(&mut Self) -> TacticResult<R>,
        h: impl FnOnce(&mut Self, Exception) -> TacticResult<R>,
    ) -> TacticResult<R>;
    /// `Tactic.orElse x y` (`x <|> y`): `x` without recovery, backtracking to `y` on failure.
    fn or_else<R>(
        &mut self,
        x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
        y: impl FnOnce(&mut Self) -> TacticResult<R>,
    ) -> TacticResult<R>;
    /// `observing? x` with `TacticM`'s backtracking: `none`, and the state before `x`, when `x`
    /// fails.
    ///
    /// Deliberate deviation, results-equal: Lean saves twice (in `observing?` and in the restoring
    /// `try … catch` it runs `x` under) and restores twice on failure, both times to the same
    /// state; this saves and restores once, so it charges fewer heartbeats than Lean, never more.
    /// Do not "fix" it into two saves.
    fn observing<R>(
        &mut self,
        x: impl FnOnce(&mut Self) -> TacticResult<R>,
    ) -> TacticResult<Option<R>>;

    /// Applies a `Tactic` closure (`Syntax → TacticM Unit`) to `stx` in this handle.
    fn call_tactic(&mut self, f: &Closure, stx: Syntax) -> TacticResult<()>;

    /// `withReader (fun ctx => { ctx with ... })` on the `MetaM` context, seen from `TacticM`
    /// (`withTheReader Meta.Context`).
    fn with_meta_ctx<R>(&mut self, ctx: &MetaContext, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R;
    /// `mvarId.withContext x` at `TacticM`: `x` in the goal's local context and instances.
    fn with_mvar_context_tactic<R>(
        &mut self,
        id: &MVarId,
        f: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
    ) -> TacticResult<R>;
}

impl<'a> TacticOps for TacticM<'a> {
    fn elaborator(&self) -> &Name {
        self.ctx().elaborator()
    }

    fn recover(&self) -> bool {
        self.ctx().recover()
    }

    fn with_tactic_context<R>(&mut self, ctx: Context, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
        self.with_ctx(&ctx, f)
    }

    fn with_elaborator<R>(&mut self, n: Name, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
        let ctx = self.ctx().clone().with_elaborator(n);
        self.with_tactic_context(ctx, f)
    }

    fn with_recover<R>(&mut self, recover: bool, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
        let ctx = self.ctx().clone().with_recover(recover);
        self.with_tactic_context(ctx, f)
    }

    fn without_recover<R>(&mut self, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
        self.with_recover(false, f)
    }

    fn get_goals(&self) -> List<MVarId> {
        self.with_state(|s| s.goals().clone())
    }

    fn set_goals(&mut self, goals: List<MVarId>) {
        self.state().set(TacticState::mk(goals));
    }

    fn modify_goals(&mut self, f: impl FnOnce(List<MVarId>) -> List<MVarId>) {
        self.state()
            .update(|s| TacticState::mk(f(List::from_obj(s.into_obj()))));
    }

    fn save_state(&mut self) -> TacticResult<TacticSavedState> {
        let term = self.inner_mut().save_state()?;
        Ok(TacticSavedState::mk(term, self.get_state()))
    }

    fn restore(&mut self, s: &TacticSavedState, restore_info: bool) -> TacticResult<()> {
        TermOps::restore(self.inner_mut(), s.term(), restore_info)?;
        self.state().set(s.tactic().clone());
        Ok(())
    }

    fn try_catch_restore<R>(
        &mut self,
        x: impl FnOnce(&mut Self) -> TacticResult<R>,
        h: impl FnOnce(&mut Self, Exception) -> TacticResult<R>,
    ) -> TacticResult<R> {
        let b = self.save_state()?;
        try_catch(self, x, |t, e| {
            t.restore(&b, false)?;
            h(t, e)
        })
    }

    fn or_else<R>(
        &mut self,
        x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
        y: impl FnOnce(&mut Self) -> TacticResult<R>,
    ) -> TacticResult<R> {
        self.try_catch_restore(|t| t.without_recover(x), |t, _| y(t))
    }

    fn observing<R>(
        &mut self,
        x: impl FnOnce(&mut Self) -> TacticResult<R>,
    ) -> TacticResult<Option<R>> {
        let s = self.save_state()?;
        try_catch(
            self,
            |t| x(t).map(Some),
            |t, _| {
                t.restore(&s, false)?;
                Ok(None)
            },
        )
    }

    fn call_tactic(&mut self, f: &Closure, stx: Syntax) -> TacticResult<()> {
        f.call(self, vec![stx.into_obj()])
            .map(drop)
            .map_err(Exception::from_obj)
    }

    fn with_meta_ctx<R>(&mut self, ctx: &MetaContext, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
        self.with_inner(|term| term.map_inner(|meta| meta.rebind(ctx)), f)
    }

    fn with_mvar_context_tactic<R>(
        &mut self,
        id: &MVarId,
        f: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
    ) -> TacticResult<R> {
        let meta = self.inner_mut().inner_mut();
        let d = meta.get_mvar_decl(id)?;
        let ctx = meta
            .ctx()
            .clone()
            .with_lctx(d.lctx().clone())
            .with_local_instances(d.local_instances().clone());
        self.with_meta_ctx(&ctx, f)
    }
}

/// Context changes of the inner layers seen from `TacticM` (`withTheReader Term.Context`,
/// `withRef`, `withTransparency`, ...).
pub trait TacticCtxOps {
    /// `withTheReader Term.Context (fun _ => ctx) f`.
    fn with_term_ctx_tactic<R>(
        &mut self,
        ctx: &lean_types::lean::elab::term::term_elab_m::Context,
        f: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R;
    /// `withTheReader Core.Context (fun _ => ctx) f`.
    fn with_core_ctx_tactic<R>(
        &mut self,
        ctx: &lean_types::lean::core_m::Context,
        f: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R;
    /// `withRef ref f`: the reference replaced when `ref` has a position (`replaceRef`).
    fn with_ref_tactic<R>(&mut self, r: &Syntax, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R;
    /// `withTransparency mode f` (the same context when the mode is already `mode`).
    fn with_transparency_tactic<R>(
        &mut self,
        mode: crate::meta::basic::TransparencyMode,
        f: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R;
}

impl<'a> TacticCtxOps for TacticM<'a> {
    fn with_term_ctx_tactic<R>(
        &mut self,
        ctx: &lean_types::lean::elab::term::term_elab_m::Context,
        f: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R {
        self.with_inner(|term| term.rebind(ctx), f)
    }

    fn with_core_ctx_tactic<R>(
        &mut self,
        ctx: &lean_types::lean::core_m::Context,
        f: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R {
        self.with_inner(
            |term| term.map_inner(|meta| meta.map_inner(|core| core.rebind(ctx))),
            f,
        )
    }

    fn with_ref_tactic<R>(&mut self, r: &Syntax, f: impl FnOnce(&mut TacticM<'_>) -> R) -> R {
        use lean_types::lean::core_m::ContextApi as CoreContextApi;
        let core = self.inner().inner().inner().ctx();
        let r = crate::tactic::syntax::replace_ref(r, core.r#ref());
        let ctx = core.clone().with_ref(r);
        self.with_core_ctx_tactic(&ctx, f)
    }

    fn with_transparency_tactic<R>(
        &mut self,
        mode: crate::meta::basic::TransparencyMode,
        f: impl FnOnce(&mut TacticM<'_>) -> R,
    ) -> R {
        let meta = self.inner().inner();
        if meta.transparency() == mode {
            return f(self);
        }
        let keyed = crate::meta::basic_state::exports::config_with_key_set_transparency(
            lean_types::init::meta_types::TransparencyMode::from_repr(mode as u8),
            meta.ctx().keyed_config().clone(),
        );
        let ctx = meta.ctx().clone().with_keyed_config(keyed);
        self.with_meta_ctx(&ctx, f)
    }
}
