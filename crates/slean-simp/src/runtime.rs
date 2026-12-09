//! `SimpM`'s runtime operations (`Lean/Meta/Tactic/Simp/Types.lean`): the handle's layers
//! (`ReaderT MethodsRef $ ReaderT Simp.Context $ StateRefT Simp.State MetaM`), reading the
//! context, updating the state, and running `MetaM` code inside `SimpM`.

pub use lean_types::init::meta_types::{SimpConfig, SimpConfigApi};
pub use lean_types::lean::meta::tactic::simp::types::{
    Context, ContextApi, Methods, MethodsApi, Result as SimpResult, ResultApi, State, StateApi,
    Step, StepApi,
};
pub use slean_meta::basic::{MetaM, MetaOps};
pub use slean_meta::imports::MetaResult;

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
}
