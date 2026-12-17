//! `SimpM`'s runtime operations (`Lean/Meta/Tactic/Simp/Types.lean`): the handle's layers
//! (`ReaderT MethodsRef $ ReaderT Simp.Context $ StateRefT Simp.State MetaM`), reading the
//! context, updating the state, and running `MetaM` code inside `SimpM`.

pub use crate::meta::basic::{MetaM, MetaOps};
pub use crate::meta::imports::MetaResult;
pub use lean_types::init::meta_types::{SimpConfig, SimpConfigApi};
use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
pub use lean_types::lean::meta::tactic::simp::types::{
    Context, ContextApi, Methods, MethodsApi, Result as SimpResult, ResultApi, State, StateApi,
    Step, StepApi,
};

/// `Lean.Meta.Simp.SimpM`.
pub type SimpM<'a> = lean_types::monad::MetaSimpM<'a>;

/// The handle's own operations.
pub trait SimpOps<'a> {
    /// `getMethods` (`MethodsRef.toMethods (← read)`).
    fn methods(&self) -> &'a Methods;
    /// `getContext` (`readThe Context`).
    fn simp_ctx(&self) -> &'a Context;
    /// The `MetaM` layer, for running `MetaM` code (`liftM`).
    fn meta_m(&mut self) -> &mut MetaM<'a>;
    /// Reads `Simp.State` borrowed.
    fn with_simp_state<R>(&self, f: impl FnOnce(&State) -> R) -> R;
    /// `modify f` on `Simp.State`.
    fn modify_simp_state(&mut self, f: impl FnOnce(State) -> State);
    /// `withTheReader Context f x`.
    fn with_simp_ctx<R>(&mut self, ctx: &Context, f: impl FnOnce(&mut SimpM<'_>) -> R) -> R;
    /// `withReader (fun _ => methods.toMethodsRef) x`.
    fn with_methods<R>(&mut self, methods: &Methods, f: impl FnOnce(&mut SimpM<'_>) -> R) -> R;
    /// `withIncRecDepth x`.
    fn with_inc_rec_depth<T>(
        &mut self,
        f: impl FnOnce(&mut SimpM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T>;
    /// `withNewMCtxDepth x` (`withNewMCtxDepthImp`: the metavariable context and the postponed
    /// constraints put back afterwards, whatever happens).
    fn with_new_mctx_depth<T>(
        &mut self,
        allow_level_assignments: bool,
        f: impl FnOnce(&mut SimpM<'_>) -> T,
    ) -> T;
}

impl<'a> SimpOps<'a> for SimpM<'a> {
    fn methods(&self) -> &'a Methods {
        self.ctx()
    }
    fn simp_ctx(&self) -> &'a Context {
        self.inner().ctx()
    }
    fn meta_m(&mut self) -> &mut MetaM<'a> {
        self.inner_mut().inner_mut()
    }
    fn with_simp_state<R>(&self, f: impl FnOnce(&State) -> R) -> R {
        self.inner().with_state(f)
    }
    fn modify_simp_state(&mut self, f: impl FnOnce(State) -> State) {
        self.inner_mut().state().update(f)
    }
    fn with_simp_ctx<R>(&mut self, ctx: &Context, f: impl FnOnce(&mut SimpM<'_>) -> R) -> R {
        use lean_obj::monad::MonadHandle;
        let methods = self.ctx();
        let mut layer = self.inner_mut().rebind(ctx);
        let mut m = lean_obj::monad::ReaderLayer::new(methods, layer.reborrow());
        f(&mut m)
    }
    fn with_methods<R>(&mut self, methods: &Methods, f: impl FnOnce(&mut SimpM<'_>) -> R) -> R {
        use lean_obj::monad::MonadHandle;
        let mut m = lean_obj::monad::ReaderLayer::new(methods, self.inner_mut().reborrow());
        f(&mut m)
    }
    fn with_inc_rec_depth<T>(
        &mut self,
        f: impl FnOnce(&mut SimpM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        use crate::core::rt::core_m::CoreOps;
        let core = self.meta_m().inner();
        let ctx = core.ctx();
        let curr = ctx.curr_rec_depth().to_small().unwrap_or(usize::MAX);
        let max = ctx
            .to_cold()
            .max_rec_depth()
            .to_small()
            .unwrap_or(usize::MAX);
        // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
        if max != 0 && curr == max {
            return Err(crate::core::rt::core_m::max_rec_depth_error(core.ref_()));
        }
        let new_ctx = crate::core::rt::core_m::copy_of(ctx)
            .with_curr_rec_depth(lean_obj::Nat::small(curr + 1));
        let mut m =
            self.map_inner(|sl| sl.map_inner(|meta| meta.map_inner(|core| core.rebind(&new_ctx))));
        f(&mut m)
    }
    fn with_new_mctx_depth<T>(
        &mut self,
        allow_level_assignments: bool,
        f: impl FnOnce(&mut SimpM<'_>) -> T,
    ) -> T {
        use lean_types::lean::meta::basic::StateApi as _;
        let (saved_mctx, saved_postponed) = self
            .meta_m()
            .with_state(|s| (s.mctx().clone(), s.postponed().clone()));
        self.meta_m().state().update(|s| {
            let mctx = s.mctx().clone();
            s.with_mctx(crate::meta::imports::metavar_context_inc_depth(
                mctx,
                allow_level_assignments,
            ))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
        });
        let r = f(self);
        self.meta_m()
            .state()
            .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
        r
    }
}

/// `SimpM` as a traced monad (its `MetaM` layer's message context), for `withTraceNode`.
pub struct SimpTrace<'m, 'a>(pub &'m mut SimpM<'a>);

impl<'a> crate::core::rt::trace::TraceM<'a> for SimpTrace<'_, 'a> {
    fn trace_core(&self) -> &crate::core::rt::core_m::CoreM<'a> {
        self.0.inner().inner().inner()
    }
    fn trace_core_mut(&mut self) -> &mut crate::core::rt::core_m::CoreM<'a> {
        self.0.inner_mut().inner_mut().inner_mut()
    }
    fn add_message_context(
        &mut self,
        msg: lean_types::lean::message::MessageData,
    ) -> MetaResult<lean_types::lean::message::MessageData> {
        <MetaM<'a> as crate::core::rt::trace::TraceM<'a>>::add_message_context(self.0.meta_m(), msg)
    }
}
