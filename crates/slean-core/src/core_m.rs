//! `CoreM` (`src/Lean/CoreM.lean`): `ReaderT Core.Context (StateRefT Core.State (EIO
//! Exception))`. Its handle borrows the context object and the state reference that compiled
//! code passes; [`CoreResult`] is its result.

use crate::exception::{Exception, ExceptionExt};
use crate::message::{self, MessageData};
use crate::views::{
    CoreContext, CoreState, Environment, Handle, Name, Nat, O, Obj, Options, Syntax, nat,
    nat_value, own, string,
};
use slean_rt::lean::*;

/// The result of a `CoreM` (or `MetaM`, ...) computation.
pub type CoreResult<T = Obj> = Result<T, Exception>;

pub use lean_abi::monad::{CoreM, StateRef};

unsafe extern "C" {
    fn l_Lean_Core_checkSystem(module: O, ctx: O, st: O) -> O;
    fn l_Lean_Core_checkInterrupted(ctx: O, st: O) -> O;
    fn l_Lean_Core_checkMaxHeartbeatsCore(module: O, option: O, max: O, ctx: O, st: O) -> O;
    fn l_Lean_replaceRef(r: O, old: O) -> O;
    fn lean_io_get_num_heartbeats() -> O;
    static l_Lean_maxRecDepthErrorMessage: O;
}

slean_leanobj::static_name!(N_RUNTIME_MAX_REC_DEPTH = "runtime.maxRecDepth");

/// Takes an `EStateM` result (owned) of a compiled monadic function apart.
pub fn result_of(r: Obj) -> CoreResult {
    let ok = r.tag() == 0;
    let v: Obj = unsafe { r.field::<Obj>(0) }.clone();
    drop(r);
    if ok {
        Ok(v)
    } else {
        Err(unsafe { own(v.into_raw()) })
    }
}

/// The `EStateM` result (owned) of a port's entry point.
pub fn into_result(r: CoreResult<impl Handle>) -> O {
    match r {
        Ok(v) => Obj::ctor(0, [lean_abi::obj::into_obj(v)], 0).into_raw(),
        Err(e) => Obj::ctor(1, [lean_abi::obj::into_obj(e)], 0).into_raw(),
    }
}

/// `CoreM`'s runtime operations, on lean_abi's handle (PORT-DESIGN.md §4).
pub trait CoreOps<'a>: Copy {
    /// The handle.
    fn h(&self) -> CoreM<'a>;

    /// Calls a compiled `CoreM` function, `f(ctx, st)` with both borrowed.
    fn run(&self, f: impl FnOnce(O, O) -> O) -> CoreResult {
        result_of(unsafe { own(f(self.h().ctx.as_raw(), self.h().st.as_raw())) })
    }

    /// The context, borrowed.
    fn context(&self) -> &'a CoreContext {
        self.h().ctx
    }

    /// `getOptions`.
    fn options(&self) -> &'a Options {
        self.context().to_cold().options()
    }

    /// `getRef`.
    fn ref_(&self) -> Syntax {
        self.context().r#ref().clone()
    }

    /// The state (a new reference: never kept across a call into Lean code).
    fn state(&self) -> CoreState {
        unsafe { own(lean_st_ref_get(self.h().st.as_raw())) }
    }

    /// `getEnv`.
    fn env(&self) -> Environment {
        self.state().env().clone()
    }

    /// `modify f` on the state: takes it out of its reference (so `f` can update it in place
    /// when nobody else holds it) and puts back what `f` returns.
    fn modify(&self, f: impl FnOnce(CoreState) -> CoreState) {
        unsafe {
            let s: CoreState = own(lean_st_ref_take(self.h().st.as_raw()));
            lean_dec(lean_st_ref_put(self.h().st.as_raw(), f(s).into_raw()));
        }
    }

    /// `Core.checkSystem module`: interrupts and the heartbeat limit.
    fn check_system(&self, module: &str) -> CoreResult<()> {
        self.run(|c, s| unsafe { l_Lean_Core_checkSystem(string(module).into_raw(), c, s) })
            .map(drop)
    }

    /// `Core.checkInterrupted`.
    fn check_interrupted(&self) -> CoreResult<()> {
        self.run(|c, s| unsafe { l_Lean_Core_checkInterrupted(c, s) })
            .map(drop)
    }

    /// `Core.checkMaxHeartbeatsCore module option max`.
    fn check_max_heartbeats_core(&self, module: &str, option: &Name, max: &Nat) -> CoreResult<()> {
        self.run(|c, s| unsafe {
            l_Lean_Core_checkMaxHeartbeatsCore(
                string(module).into_raw(),
                option.clone().into_raw(),
                max.as_raw(),
                c,
                s,
            )
        })
        .map(drop)
    }

    /// Runs `f` with the context `ctx`.
    fn with_context<T>(
        &self,
        ctx: &CoreContext,
        f: impl FnOnce(CoreM<'_>) -> CoreResult<T>,
    ) -> CoreResult<T> {
        f(CoreM {
            ctx,
            st: self.h().st,
        })
    }

    /// `withIncRecDepth x`: `throwMaxRecDepthAt` at the limit, otherwise `x` one level deeper.
    fn with_inc_rec_depth<T>(&self, f: impl FnOnce(CoreM<'_>) -> CoreResult<T>) -> CoreResult<T> {
        let ctx = self.context();
        let curr = nat_value(ctx.curr_rec_depth());
        if curr == nat_value(ctx.to_cold().max_rec_depth()) {
            return Err(max_rec_depth_error(self.ref_()));
        }
        let inner = ctx.clone().with_curr_rec_depth(nat(curr + 1));
        self.with_context(&inner, f)
    }

    /// `withRef ref x` (`ref` replaces the context's reference when it has a position).
    fn with_ref<T>(&self, r: Syntax, f: impl FnOnce(CoreM<'_>) -> CoreResult<T>) -> CoreResult<T> {
        let r = replace_ref(&r, self.context().r#ref());
        let inner = self.context().clone().with_ref(r);
        self.with_context(&inner, f)
    }

    /// `withCurrHeartbeats x`: `x` with the heartbeat budget counted from now.
    fn with_curr_heartbeats<T>(&self, f: impl FnOnce(CoreM<'_>) -> CoreResult<T>) -> CoreResult<T> {
        let hb: Nat = unsafe { own(lean_io_get_num_heartbeats()) };
        let ctx = self.context();
        let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
        let inner = ctx.clone().with_to_cold(cold);
        self.with_context(&inner, f)
    }

    /// `try x catch ex => h ex` (`Core.tryCatch`): interrupts and runtime exceptions (heartbeats,
    /// recursion depth) are not caught.
    fn try_catch<T>(
        &self,
        x: CoreResult<T>,
        h: impl FnOnce(Exception) -> CoreResult<T>,
    ) -> CoreResult<T> {
        match x {
            Err(ex) if !(ex.is_interrupt() || ex.is_runtime()) => h(ex),
            r => r,
        }
    }

    /// `tryCatchRuntimeEx x h`: also catches runtime exceptions, but not interrupts.
    fn try_catch_runtime<T>(
        &self,
        x: CoreResult<T>,
        h: impl FnOnce(Exception) -> CoreResult<T>,
    ) -> CoreResult<T> {
        match x {
            Err(ex) if !ex.is_interrupt() => h(ex),
            r => r,
        }
    }

    /// `isDiagnosticsEnabled` (the `diag` bit of the context's option flags).
    fn is_diagnostics_enabled(&self) -> bool {
        self.context().option_flags() & 0x200 != 0
    }
    /// `modifyEnv f` (Lean/CoreM.lean): also resets `Core.State.cache`.
    fn modify_env(&self, f: impl FnOnce(Environment) -> Environment) {
        self.modify(|s| {
            let env = f(s.env().clone());
            let cache = unsafe {
                let p = l_Lean_Core_instInhabitedCache_default;
                lean_inc(p);
                own(p)
            };
            s.with_env(env).with_cache(cache)
        });
    }

    /// `Core.withOptionsUnrestricted f x` (Lean/CoreM.lean).
    fn with_options_unrestricted<T>(
        &self,
        f: impl FnOnce(Options) -> Options,
        k: impl FnOnce(CoreM<'_>) -> CoreResult<T>,
    ) -> CoreResult<T> {
        let options = f(self.options().clone());
        let flags = unsafe {
            lean_unbox(l_Lean_OptionFlags_ofOptions___boxed(
                options.clone().into_raw(),
            ))
        } as u16;
        let diag = flags & OPTION_FLAG_DIAG != 0;
        let env_diag = unsafe {
            lean_unbox(l_Lean_Kernel_isDiagnosticsEnabled___boxed(
                self.env().into_raw(),
            ))
        } != 0;
        if env_diag != diag {
            self.modify_env(|env| unsafe {
                own(l_Lean_Kernel_enableDiag___boxed(
                    env.into_raw(),
                    lean_box(diag as usize),
                ))
            });
        }
        let (name, default) = unsafe {
            let opt = l_Lean_maxRecDepth;
            let d = lean_ctor_get(opt, 1);
            lean_inc(d);
            (
                lean_ctor_get(opt, 0),
                crate::views::nat_value(&own::<Nat>(d)),
            )
        };
        let max_rec_depth = crate::trace::get_nat(&options, name, default);
        let ctx = self.context().clone();
        let cold = ctx
            .to_cold()
            .clone()
            .with_options(options)
            .with_max_rec_depth(nat(max_rec_depth));
        let ctx = ctx.with_to_cold(cold).with_option_flags(flags);
        self.with_context(&ctx, k)
    }
}

impl<'a> CoreOps<'a> for CoreM<'a> {
    fn h(&self) -> CoreM<'a> {
        *self
    }
}

/// `replaceRef ref oldRef`: `ref` unless it has no position.
pub fn replace_ref(r: &Syntax, old: &Syntax) -> Syntax {
    unsafe { own(l_Lean_replaceRef(r.as_raw(), old.as_raw())) }
}

/// `throwMaxRecDepthAt ref`'s exception: `.error ref (.tagged `runtime.maxRecDepth
/// (.ofFormat (.text maxRecDepthErrorMessage)))`.
pub fn max_rec_depth_error(r: Syntax) -> Exception {
    let text: Obj = unsafe {
        lean_inc(l_Lean_maxRecDepthErrorMessage);
        own(l_Lean_maxRecDepthErrorMessage)
    };
    let msg = message::of_format(Obj::ctor(3, [text], 0));
    let name: Name = unsafe {
        lean_inc(N_RUNTIME_MAX_REC_DEPTH.get());
        own(N_RUNTIME_MAX_REC_DEPTH.get())
    };
    Exception::error(r, MessageData::tagged(name, msg))
}

unsafe extern "C" {
    fn l_Lean_OptionFlags_ofOptions___boxed(opts: O) -> O;
    fn l_Lean_Kernel_isDiagnosticsEnabled___boxed(env: O) -> O;
    fn l_Lean_Kernel_enableDiag___boxed(env: O, flag: O) -> O;
    static l_Lean_maxRecDepth: O;
    static l_Lean_Core_instInhabitedCache_default: O;
}

/// `OptionFlags.diag` (Lean/CoreM.lean).
pub const OPTION_FLAG_DIAG: u16 = 0x200;
