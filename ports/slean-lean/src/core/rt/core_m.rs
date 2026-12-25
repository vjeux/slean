//! `CoreM` (`src/Lean/CoreM.lean`): the runtime operations of lean-types' `CoreM` handle, a
//! `ReaderT Core.Context (StateRefT Core.State (EIO Exception))` layer (spec 023). Handles are
//! passed `&mut`; a context change runs its body on a reborrowed handle over the same state
//! cell; the state changes only through a guard.

use super::imports as lean;
use super::message::{self, MessageData};
use super::views::*;
pub use lean_types::monad::CoreM;

/// The result of a `CoreM` (or `MetaM`, ...) computation.
pub type CoreResult<T> = Result<T, Exception>;

/// `OptionFlags.diag` (Lean/CoreM.lean).
pub const OPTION_FLAG_DIAG: u16 = 0x200;

names! {
    RUNTIME_MAX_REC_DEPTH = "runtime.maxRecDepth";
}
/// `CoreM`'s runtime operations.
pub trait CoreOps<'a> {
    /// The context, borrowed for the handle's lifetime.
    fn context(&self) -> &'a CoreContext;
    /// `getOptions`.
    fn options(&self) -> &'a Options;
    /// `getRef`.
    fn ref_(&self) -> Syntax;
    /// `getEnv` (a new reference to the environment).
    fn env(&self) -> Environment;
    /// Reads the environment borrowed (no new reference: lookups are hot).
    fn with_env_ref<R>(&self, f: impl FnOnce(&Environment) -> R) -> R;
    /// `isDiagnosticsEnabled` (the `diag` option flag).
    fn is_diagnostics_enabled(&self) -> bool;
    /// `modifyEnv f`: also resets `Core.State.cache`.
    fn modify_env(&mut self, f: impl FnOnce(Environment) -> Environment);
    /// The name generator, for [`CoreOps::give_names_back`].
    fn names(&self) -> lean_types::init::meta_types::NameGenerator;
    /// Gives back every name made since `names` was asked for, all of them for work that Lean doesn't do and none of them kept: what
    /// follows gets the names that it gets in Lean. (The compiler orders variables by them.)
    fn give_names_back(&mut self, names: lean_types::init::meta_types::NameGenerator);
    /// `Core.checkSystem module`: interrupts and the heartbeat limit.
    fn check_system(&mut self, module: &str) -> CoreResult<()>;
    /// `Core.checkInterrupted`.
    fn check_interrupted(&mut self) -> CoreResult<()>;
    /// `withIncRecDepth x`: `throwMaxRecDepthAt` at the limit, else `x` one level deeper.
    fn with_inc_rec_depth<R>(
        &mut self,
        f: impl FnOnce(&mut CoreM<'_>) -> CoreResult<R>,
    ) -> CoreResult<R>;
    /// `withRef ref x` (`ref` replaces the context's reference when it has a position).
    fn with_ref<R>(&mut self, r: Syntax, f: impl FnOnce(&mut CoreM<'_>) -> R) -> R;
    /// `withCurrHeartbeats x`: `x` with the heartbeat budget counted from now.
    fn with_curr_heartbeats<R>(&mut self, f: impl FnOnce(&mut CoreM<'_>) -> R) -> R;
    /// `Core.withOptionsUnrestricted f x`: the options, their flags and `maxRecDepth` replaced,
    /// and the kernel's diagnostics switched to match.
    fn with_options_unrestricted<R>(
        &mut self,
        f: impl FnOnce(Options) -> Options,
        k: impl FnOnce(&mut CoreM<'_>) -> R,
    ) -> R;
}

impl<'a> CoreOps<'a> for CoreM<'a> {
    fn context(&self) -> &'a CoreContext {
        self.ctx()
    }

    fn options(&self) -> &'a Options {
        self.ctx().to_cold().options()
    }

    fn ref_(&self) -> Syntax {
        self.ctx().r#ref().clone()
    }

    fn env(&self) -> Environment {
        self.with_state(|s| s.env().clone())
    }

    fn with_env_ref<R>(&self, f: impl FnOnce(&Environment) -> R) -> R {
        self.with_state(|s| f(s.env()))
    }

    fn is_diagnostics_enabled(&self) -> bool {
        lean_types::lean::core_m::ContextApi::option_flags(self.ctx()) & OPTION_FLAG_DIAG != 0
    }

    fn modify_env(&mut self, f: impl FnOnce(Environment) -> Environment) {
        let cache = lean::core_cache_default();
        // `modify fun s => { s with env := f s.env, cache := {} }`: the environment moved out of
        // the state (field 0), so that `f` updates it in place when nothing else holds it (spec
        // 021 FR10).
        self.state().update(|s| {
            let mut o = s.into_obj();
            {
                let mut sm = o.make_mut().expect("Core.State: a constructor");
                let env = Environment::from_obj(sm.take(0));
                sm.set(0, f(env).into_obj());
            }
            lean_types::lean::core_m::State::from_obj(o).with_cache(cache)
        });
    }

    fn names(&self) -> lean_types::init::meta_types::NameGenerator {
        self.with_state(|s| s.ngen().clone())
    }

    fn give_names_back(&mut self, names: lean_types::init::meta_types::NameGenerator) {
        self.state().update(|s| s.with_ngen(names));
    }

    fn check_system(&mut self, module: &str) -> CoreResult<()> {
        lean::core_check_system(self, module)
    }

    fn check_interrupted(&mut self) -> CoreResult<()> {
        lean::core_check_interrupted(self)
    }

    fn with_inc_rec_depth<R>(
        &mut self,
        f: impl FnOnce(&mut CoreM<'_>) -> CoreResult<R>,
    ) -> CoreResult<R> {
        let ctx = self.ctx();
        let curr = ctx.curr_rec_depth().to_small().unwrap_or(usize::MAX);
        let max = ctx
            .to_cold()
            .max_rec_depth()
            .to_small()
            .unwrap_or(usize::MAX);
        // a maximum of `0` is no limit (Lean/Exception.lean's `withIncRecDepth`)
        if max != 0 && curr == max {
            return Err(max_rec_depth_error(self.ref_()));
        }
        let inner = copy_of(ctx).with_curr_rec_depth(Nat::small(curr + 1));
        self.with_ctx(&inner, f)
    }

    fn with_ref<R>(&mut self, r: Syntax, f: impl FnOnce(&mut CoreM<'_>) -> R) -> R {
        let r = lean::replace_ref(&r, self.ctx().r#ref());
        let inner = copy_of(self.ctx()).with_ref(r);
        self.with_ctx(&inner, f)
    }

    fn with_curr_heartbeats<R>(&mut self, f: impl FnOnce(&mut CoreM<'_>) -> R) -> R {
        let hb = lean::get_num_heartbeats();
        let ctx = self.ctx();
        let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
        let inner = copy_of(&ctx).with_to_cold(cold);
        self.with_ctx(&inner, f)
    }

    fn with_options_unrestricted<R>(
        &mut self,
        f: impl FnOnce(Options) -> Options,
        k: impl FnOnce(&mut CoreM<'_>) -> R,
    ) -> R {
        let options = f(self.options().clone());
        let flags = lean::option_flags_of_options(&options);
        let diag = flags & OPTION_FLAG_DIAG != 0;
        if lean::kernel_is_diagnostics_enabled(&self.env()) != diag {
            self.modify_env(|env| lean::kernel_enable_diag(env, diag));
        }
        let max_rec_depth = super::options::max_rec_depth(&options);
        let ctx = self.ctx().clone();
        let cold = ctx
            .to_cold()
            .clone()
            .with_options(options)
            .with_max_rec_depth(max_rec_depth);
        let ctx = lean_types::lean::core_m::ContextApi::with_option_flags(
            lean_types::lean::core_m::ContextApi::with_to_cold(ctx, cold),
            flags,
        );
        self.with_ctx(&ctx, k)
    }
}

/// `throwMaxRecDepthAt ref`'s exception: `.error ref (.tagged `runtime.maxRecDepth
/// (.ofFormat (.text maxRecDepthErrorMessage)))`.
pub fn max_rec_depth_error(r: Syntax) -> Exception {
    let msg = message::of_text_string(lean::max_rec_depth_error_message());
    Exception::error(
        r,
        MessageData::tagged(RUNTIME_MAX_REC_DEPTH.get().clone(), msg),
    )
}

/// `{ v with … }` on a borrowed object: the generated `with_*` setters applied to an exclusive
/// copy (`Obj::copy_ctor`), so the borrowed object is neither retained nor released (an atomic
/// pair when it is shared between threads, as contexts are).
pub fn copy_of<K: lean_obj::Kind>(v: &lean_obj::Lean<K>) -> lean_obj::Lean<K> {
    use lean_obj::Value;
    lean_obj::Lean::from_obj(v.as_obj().copy_ctor().expect("a constructor"))
}
