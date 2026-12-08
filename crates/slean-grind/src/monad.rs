//! The monads of `grind` as compiled code runs them:
//! `GrindM := ReaderT MethodsRef (ReaderT Grind.Context (StateRefT Grind.State SymM))` and
//! `GoalM := StateRefT Goal GrindM` (`Lean/Meta/Tactic/Grind/Types.lean`), over slean-sym's
//! [`SymM`].
//!
//! A compiled function in one of them takes, after its own arguments: the goal cell (`GoalM`),
//! the methods, the grind context and the grind state cell, then `SymM`'s six, all borrowed, and
//! returns an `EST.Out`. The handles hold them as lean-abi views; `grind_call!`/`goal_call!` call
//! a compiled function on them and [`goal_entry!`] defines a ported one.

use lean_abi::lean::meta::tactic::grind::types::Goal;
use lean_abi::{Handle, lean_object};
use slean_rt::lean::*;
use slean_sym::monad::{SymM, sym_m, view};

type O = *mut lean_object;

pub use lean_abi::monad::{GoalM, GrindM};

/// `GoalM`'s operations on the goal.
pub trait GoalOps<'a> {
    fn sym(&self) -> SymM<'a>;
    fn get(&self) -> Goal;
    fn modify(&self, f: impl FnOnce(Goal) -> Goal);
}

impl<'a> GoalOps<'a> for GoalM<'a> {
    fn sym(&self) -> SymM<'a> {
        self.grind.sym
    }

    /// `get`: the goal (owned).
    fn get(&self) -> Goal {
        unsafe { Goal::from_raw(lean_st_ref_get(self.goal.as_raw())) }
    }

    /// `modify f` on the goal, `f` seeing it exclusively when nothing else holds it.
    fn modify(&self, f: impl FnOnce(Goal) -> Goal) {
        unsafe {
            let g = Goal::from_raw(lean_st_ref_take(self.goal.as_raw()));
            lean_dec(lean_st_ref_put(self.goal.as_raw(), f(g).into_raw()));
        }
    }
}

/// The `GrindM` handle over the raw arguments `[methods, gctx, gst, sctx, sst, ctx, st, cctx,
/// cst]`.
///
/// # Safety
/// The arguments must be a `GrindM` computation's, as compiled code passes them.
pub unsafe fn grind_m(a: &[O; 9]) -> GrindM<'_> {
    unsafe {
        GrindM {
            methods: view(&a[0]),
            ctx: view(&a[1]),
            st: view(&a[2]),
            sym: sym_m(a[3..].try_into().unwrap()),
        }
    }
}

/// The `GoalM` handle over the raw arguments `[goal, methods, ..., cst]`.
///
/// # Safety
/// As [`grind_m`].
pub unsafe fn goal_m(a: &[O; 10]) -> GoalM<'_> {
    unsafe {
        GoalM {
            goal: view(&a[0]),
            grind: grind_m(a[1..].try_into().unwrap()),
        }
    }
}

/// Calls a compiled `GrindM` function (see `slean_sym::sym_call!`).
#[macro_export]
macro_rules! grind_call {
    ($s:expr, $f:ident($($a:expr),* $(,)?)) => {{
        let i = $s.abi_args();
        unsafe { slean_sym::monad::eio($f($($a,)* i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7], i[8])) }
    }};
}

/// Calls a compiled `GoalM` function (see `slean_sym::sym_call!`).
#[macro_export]
macro_rules! goal_call {
    ($s:expr, $f:ident($($a:expr),* $(,)?)) => {{
        let i = $s.abi_args();
        unsafe { slean_sym::monad::eio($f($($a,)* i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7], i[8], i[9])) }
    }};
}

#[doc(hidden)]
#[macro_export]
macro_rules! __grind_o {
    ($x:ident) => {
        *mut lean_abi::lean_object
    };
}

/// Defines a `GoalM` function with the compiled calling convention: `$sym` takes its own
/// arguments, then the ten implicit ones, runs `$body` (a `SymResult<O>` that may use
/// `$g: GoalM`) and returns its `EST.Out`. Disabled by `SLEAN_RUST`, it forwards to the original;
/// under `SLEAN_RUST_CHECK` it is compared with it (`slean_sym::monad::check`). `owned` lists its
/// own arguments it consumes, `borrowed` the others; `$boxed` is the `_boxed` form (every argument
/// owned, and the world token, which boxed calls still pass).
#[macro_export]
macro_rules! goal_entry {
    ($module:expr, $name:literal, fn $sym:ident($($a:ident),* $(,)?), boxed $boxed:ident, $g:ident,
     owned [$($o:ident),* $(,)?], borrowed [$($b:ident),* $(,)?], $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe, clippy::too_many_arguments)]
        pub unsafe extern "C" fn $sym(
            $($a: *mut lean_abi::lean_object,)*
            goal: *mut lean_abi::lean_object,
            methods: *mut lean_abi::lean_object,
            gctx: *mut lean_abi::lean_object,
            gst: *mut lean_abi::lean_object,
            sctx: *mut lean_abi::lean_object,
            sst: *mut lean_abi::lean_object,
            ctx: *mut lean_abi::lean_object,
            st: *mut lean_abi::lean_object,
            cctx: *mut lean_abi::lean_object,
            cst: *mut lean_abi::lean_object,
        ) -> *mut lean_abi::lean_object {
            type O = *mut lean_abi::lean_object;
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($crate::__grind_o!($a),)* O, O, O, O, O, O, O, O, O, O) -> O;
            let lean = move || unsafe {
                slean_leanobj::port::original_cached::<F>(&ORIGINAL, stringify!($sym))(
                    $($a,)* goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst)
            };
            if !slean_leanobj::port::enabled($module) {
                return lean();
            }
            let args = [goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst];
            let rust = move || {
                let $g = unsafe { $crate::monad::goal_m(&args) };
                slean_sym::monad::est_out(unsafe { $body })
            };
            unsafe {
                slean_sym::monad::check($module, $name, &[st, cst], &[goal, gst, sst], &[$($o),*], rust, lean)
            }
        }

        #[unsafe(no_mangle)]
        #[allow(clippy::too_many_arguments)]
        pub unsafe extern "C" fn $boxed(
            $($a: *mut lean_abi::lean_object,)*
            goal: *mut lean_abi::lean_object,
            methods: *mut lean_abi::lean_object,
            gctx: *mut lean_abi::lean_object,
            gst: *mut lean_abi::lean_object,
            sctx: *mut lean_abi::lean_object,
            sst: *mut lean_abi::lean_object,
            ctx: *mut lean_abi::lean_object,
            st: *mut lean_abi::lean_object,
            cctx: *mut lean_abi::lean_object,
            cst: *mut lean_abi::lean_object,
            _world: *mut lean_abi::lean_object,
        ) -> *mut lean_abi::lean_object {
            unsafe {
                let r = $sym($($a,)* goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst);
                for o in [$($b,)* goal, methods, gctx, gst, sctx, sst, ctx, st, cctx, cst] {
                    slean_rt::lean::lean_dec(o);
                }
                r
            }
        }
    };
}
