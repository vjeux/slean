//! `MetaM` as Lean's compiled code runs it (`ReaderT Meta.Context (StateRefT Meta.State CoreM)`
//! over `EIO Exception`): every `MetaM` function takes, after its own arguments, the
//! `Meta.Context`, the `Meta.State` reference, the `Core.Context` and the `Core.State` reference
//! (borrowed, except by `@[extern]` functions), and returns an `EStateM` result.
//!
//! The calls below mirror how compiled code makes them, results included: a callee's result
//! cell comes back in a [`Got`] so the port can build its own result in it where the compiled
//! code does (allocations are heartbeats; `Lean.Meta` runs under heartbeat budgets).

use crate::compiled::{self as obj, Got, M, O, Thrown};
use crate::obj::ObjRef;
use slean_rt::lean::*;

/// A `MetaM` computation's implicit arguments (borrowed).
#[derive(Clone, Copy)]
pub struct Meta {
    pub ctx: O,
    pub st: O,
    pub cctx: O,
    pub cst: O,
}

unsafe extern "C" {
    fn l_Lean_Meta_Context_config(ctx: O) -> O;
    fn l_Lean_Meta_ConfigWithKey_setTransparency(mode: u8, cfg: O) -> O;
    fn lean_whnf(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_whnfCore(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_unfoldDefinition_x3f(e: O, ignore: u8, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_isType(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_isProof(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_getFunInfoNArgs(f: O, n: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(m: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_throwIsDefEqStuck___redArg(ctx: O, st: O, cctx: O, cst: O) -> O;
}

/// `TransparencyMode.reducible`.
pub const REDUCIBLE: u8 = 2;

fn own(o: O) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

impl Meta {
    /// Runs a compiled `MetaM` function's call `f(ctx, st, cctx, cst)` (the context borrowed).
    fn call(&self, f: impl FnOnce(O, O, O, O) -> O) -> M<Got> {
        obj::io_get(own(f(self.ctx, self.st, self.cctx, self.cst)))
    }

    /// `getEnv`: the environment in `Core.State`.
    pub fn env(&self) -> ObjRef {
        unsafe {
            let st = own(lean_st_ref_get(self.cst));
            st.field(0).clone()
        }
    }

    /// `(← getConfig)`: `Meta.Context.config`.
    pub fn config(&self) -> ObjRef {
        own(unsafe { l_Lean_Meta_Context_config(self.ctx) })
    }

    /// `(← getConfig).transparency`.
    pub fn transparency(&self) -> u8 {
        unsafe { lean_ctor_get_uint8(self.config().raw(), 9) }
    }

    /// `withReducible x`, as compiled where it is inlined: when the transparency is not already
    /// `reducible`, `x` runs in a new `Meta.Context` whose keyed configuration has it.
    pub fn with_reducible<T>(&self, x: impl FnOnce(&Meta) -> M<T>) -> M<T> {
        if self.transparency() == REDUCIBLE {
            return x(self);
        }
        let ctx = with_transparency(self.ctx, REDUCIBLE);
        x(&Meta {
            ctx: ctx.raw(),
            ..*self
        })
    }

    /// `whnf e` (`@[extern "lean_whnf"]`: the context is passed owned).
    pub fn whnf(&self, e: ObjRef) -> M<Got> {
        unsafe {
            for o in [self.ctx, self.st, self.cctx, self.cst] {
                lean_inc(o);
            }
        }
        self.call(|c, s, cc, cs| unsafe { lean_whnf(e.into_raw(), c, s, cc, cs) })
    }

    /// `whnfCore e`.
    pub fn whnf_core(&self, e: ObjRef) -> M<Got> {
        self.call(|c, s, cc, cs| unsafe { l_Lean_Meta_whnfCore(e.into_raw(), c, s, cc, cs) })
    }

    /// `unfoldDefinition? e` (`ignoreTransparency := false`).
    pub fn unfold_definition(&self, e: ObjRef) -> M<Got> {
        self.call(|c, s, cc, cs| unsafe {
            l_Lean_Meta_unfoldDefinition_x3f(e.into_raw(), 0, c, s, cc, cs)
        })
    }

    /// `isType e`.
    pub fn is_type(&self, e: ObjRef) -> M<Got> {
        self.call(|c, s, cc, cs| unsafe { l_Lean_Meta_isType(e.into_raw(), c, s, cc, cs) })
    }

    /// `isProof e`.
    pub fn is_proof(&self, e: ObjRef) -> M<Got> {
        self.call(|c, s, cc, cs| unsafe { l_Lean_Meta_isProof(e.into_raw(), c, s, cc, cs) })
    }

    /// `getFunInfoNArgs f n`.
    pub fn get_fun_info_nargs(&self, f: ObjRef, n: ObjRef) -> M<Got> {
        self.call(|c, s, cc, cs| unsafe {
            l_Lean_Meta_getFunInfoNArgs(f.into_raw(), n.into_raw(), c, s, cc, cs)
        })
    }

    /// `mvarId.isReadOnlyOrSyntheticOpaque`.
    pub fn is_read_only_or_synthetic_opaque(&self, mvar_id: ObjRef) -> M<Got> {
        self.call(|c, s, cc, cs| unsafe {
            l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(mvar_id.into_raw(), c, s, cc, cs)
        })
    }

    /// `Meta.throwIsDefEqStuck`.
    pub fn throw_is_def_eq_stuck<T>(&self) -> M<T> {
        match self
            .call(|c, s, cc, cs| unsafe { l_Lean_Meta_throwIsDefEqStuck___redArg(c, s, cc, cs) })
        {
            Ok(_) => unreachable!("throwIsDefEqStuck returned"),
            Err(t) => Err(t),
        }
    }
}

/// A `Meta.Context` like `ctx` (borrowed) with the transparency `mode`: `{ ctx with keyedConfig
/// := ctx.keyedConfig.setTransparency mode }`, a new context as compiled.
pub fn with_transparency(ctx: O, mode: u8) -> ObjRef {
    unsafe {
        let field = |i| ObjRef::from_borrowed(lean_ctor_get(ctx, i));
        let keyed = own(l_Lean_Meta_ConfigWithKey_setTransparency(
            mode,
            field(0).into_raw(),
        ));
        let fields = [
            keyed,
            field(1),
            field(2),
            field(3),
            field(4),
            field(5),
            field(6),
        ];
        let c = obj::ctor(0, fields, 4);
        for b in 0..4 {
            lean_ctor_set_uint8(c.raw(), 7 * 8 + b, lean_ctor_get_uint8(ctx, 7 * 8 + b));
        }
        c
    }
}

/// A monadic entry point's result (owned): `ok` in the value's cell, or the exception's error
/// result in its own.
pub fn result(r: M<Got>) -> O {
    obj::io_result_of(r).into_raw()
}

/// An exception as a [`Thrown`] (for the port's own `throw`s).
pub fn thrown(e: ObjRef) -> Thrown {
    Thrown::new(e)
}

/// A `CoreM` computation's implicit arguments (borrowed): `Core.Context` and the `Core.State`
/// reference.
#[derive(Clone, Copy)]
pub struct Core {
    pub cctx: O,
    pub cst: O,
}

impl Meta {
    /// The `CoreM` arguments under this `MetaM` computation.
    pub fn core(&self) -> Core {
        Core {
            cctx: self.cctx,
            cst: self.cst,
        }
    }
}

impl Core {
    /// `getEnv`.
    pub fn env(&self) -> ObjRef {
        unsafe {
            let st = own(lean_st_ref_get(self.cst));
            st.field(0).clone()
        }
    }
}

/// The state in the reference `r` taken out to be updated, as the compiled code inlines
/// `modify`/`modifyGet` on a `StateRefT` state (`modifyMCtx`, `MVarId.assign`, ...): the `N`
/// object fields of the state, owned, and its cell when nobody else holds the state (built
/// again by [`st_set`]). The reference holds `()` meanwhile.
pub fn st_take<const N: usize>(r: O) -> ([ObjRef; N], Option<obj::Cell>) {
    let s = own(unsafe { lean_st_ref_take(r) });
    obj::take_ref::<N>(s)
}

/// Puts the state `fields` back into the reference `r`, built in `cell` (from [`st_take`]) when
/// there is one, with constructor `tag` and the scalar bytes `scalars` of the original state.
pub fn st_set<const N: usize>(r: O, cell: Option<obj::Cell>, tag: u8, fields: [ObjRef; N]) {
    let s = obj::build_ref(cell, tag, fields);
    unsafe { lean_dec(lean_st_ref_put(r, s.into_raw())) }
}

/// Defines a `MetaM` entry point (`entry!` for the `MetaM` calling convention): the C function
/// `$sym` with its own arguments followed by the four implicit ones, running `$body` (an
/// expression of type `M<Got>` that may use `$m: Meta`) and returning its `EStateM` result. It
/// forwards to the original when `SLEAN_RUST` disables `$module` and, under
/// `SLEAN_RUST_CHECK`, runs through `crosscheck_m` on the `Meta.State` and `Core.State`
/// references (both runs from the same state, results and final states compared, heartbeat
/// differences confirmed by a warm rerun). `owned` lists the arguments the function consumes.
#[macro_export]
macro_rules! meta_entry {
    ($module:expr, $name:literal, fn $sym:ident($($a:ident : $t:ty),* $(,)?), $m:ident,
     owned [$($o:ident),* $(,)?], $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $sym(
            $($a: $t,)*
            ctx: $crate::compiled::O,
            st: $crate::compiled::O,
            cctx: $crate::compiled::O,
            cst: $crate::compiled::O,
        ) -> $crate::compiled::O {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($t,)* $crate::compiled::O, $crate::compiled::O,
                $crate::compiled::O, $crate::compiled::O) -> $crate::compiled::O;
            let lean = move || unsafe {
                $crate::port::original_cached::<F>(&ORIGINAL, stringify!($sym))($($a,)* ctx, st, cctx, cst)
            };
            if !$crate::__port_enabled!($module) {
                return lean();
            }
            let $m = $crate::meta_m::Meta { ctx, st, cctx, cst };
            let rust = move || $crate::meta_m::result(unsafe { $body });
            unsafe { $crate::crosscheck_m::monadic($module, $name, &[st, cst], &[$($o),*], rust, lean) }
        }
    };
}
