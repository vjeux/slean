//! `SymM := ReaderT Sym.Context (StateRefT Sym.State MetaM)` (`Lean/Meta/Sym/SymM.lean`) as
//! compiled code runs it: a function takes, after its own arguments, the sym context and the sym
//! state cell, then `MetaM`'s four (lean-abi's [`MetaM`] handle), all borrowed, and returns an
//! `EST.Out` (`ok [value]`, tag 0, or `error [exception]`, tag 1).
//!
//! [`SymM`] holds them as lean-abi views; [`sym_call!`] calls a compiled `SymM` function on them,
//! [`sym_entry!`] defines a ported one. Results are `Result<_, Exception>` (the plain style of
//! lean-abi's monad handles).

use lean_abi::lean::exception::Exception;
use lean_abi::monad::{CoreM, MetaM};
use lean_abi::{Handle, lean_object};
use slean_rt::lean::*;

type O = *mut lean_object;

/// The result of a `SymM` (or `GrindM`, `GoalM`) computation.
pub type SymResult<T> = Result<T, Exception>;

pub use lean_abi::monad::SymM;

/// A borrowed raw argument as a view, pointing at the caller's variable.
///
/// # Safety
/// `*p` must be a valid object of type `T`.
pub unsafe fn view<T: Handle>(p: &O) -> &T {
    // SAFETY: views are `#[repr(transparent)]` over one object pointer.
    unsafe { &*(p as *const O as *const T) }
}

/// The `MetaM` handle over the raw arguments `[ctx, st, cctx, cst]`.
///
/// # Safety
/// The arguments must be a `MetaM` computation's, as compiled code passes them.
pub unsafe fn meta_m(a: &[O; 4]) -> MetaM<'_> {
    unsafe {
        MetaM {
            ctx: view(&a[0]),
            st: view(&a[1]),
            core: CoreM {
                ctx: view(&a[2]),
                st: view(&a[3]),
            },
        }
    }
}

/// The `SymM` handle over the raw arguments `[sctx, sst, ctx, st, cctx, cst]`.
///
/// # Safety
/// As [`meta_m`].
pub unsafe fn sym_m(a: &[O; 6]) -> SymM<'_> {
    unsafe {
        SymM {
            ctx: view(&a[0]),
            st: view(&a[1]),
            meta: meta_m(a[2..].try_into().unwrap()),
        }
    }
}

/// The `EST.Out` an entry point returns for `r` (owned).
pub fn est_out(r: SymResult<O>) -> O {
    let (tag, v) = match r {
        Ok(v) => (0, v),
        Err(e) => (1, e.into_raw()),
    };
    unsafe {
        let o = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(o, 0, v);
        o
    }
}

/// The value of a compiled monadic call's `EST.Out` result `r` (owned), or its exception.
///
/// # Safety
/// `r` must be an owned `EST.Out`.
pub unsafe fn eio(r: O) -> SymResult<lean_abi::Obj> {
    unsafe { lean_abi::monad::eio(r) }
}

/// A `Bool` value of a monadic call.
pub fn to_bool(v: &lean_abi::Obj) -> bool {
    v.unbox() != 0
}

/// Calls a compiled `SymM` function: `sym_call!(s, f(a, b))` passes `a`, `b` and the six
/// implicit arguments, and reads the result ([`eio`]).
#[macro_export]
macro_rules! sym_call {
    ($s:expr, $f:ident($($a:expr),* $(,)?)) => {{
        let i = $s.abi_args();
        unsafe { $crate::monad::eio($f($($a,)* i[0], i[1], i[2], i[3], i[4], i[5])) }
    }};
}

/// [`slean_leanobj::crosscheck_m::monadic`] for `grind` and `sym` functions: the `MetaM` and
/// `CoreM` states in `compared` are compared as usual; the states in `restored` (goal, grind and
/// sym states) are put back between the two runs and end as Lean's run left them, but are not
/// compared, since their address-keyed maps (`ExprPtr`, crates/slean-grind/ADDRESS-KEYS.md) are
/// laid out by the addresses of the objects each run allocates. A call whose Lean run ends
/// interrupted is not compared ([`is_interrupted`]).
///
/// # Safety
/// As for `crosscheck_m::monadic`.
pub unsafe fn check(
    module: &str,
    function: &str,
    compared: &[O],
    restored: &[O],
    owned: &[O],
    port: impl Fn() -> O,
    lean: impl FnOnce() -> O,
) -> O {
    if !slean_leanobj::port::checked(module) {
        return port();
    }
    unsafe {
        let snapshot: Vec<O> = restored.iter().map(|&r| lean_st_ref_get(r)).collect();
        let lean_final = std::cell::RefCell::new(Vec::new());
        let lean = || {
            for (&r, &s) in restored.iter().zip(&snapshot) {
                lean_inc(s);
                lean_dec(lean_st_ref_put(r, s));
            }
            let res = lean();
            *lean_final.borrow_mut() = restored.iter().map(|&r| lean_st_ref_get(r)).collect();
            res
        };
        let res = slean_leanobj::crosscheck_m::monadic_unless(
            module,
            function,
            compared,
            owned,
            port,
            lean,
            |r| is_interrupted(r),
        );
        for (&r, s) in restored.iter().zip(lean_final.into_inner()) {
            lean_dec(lean_st_ref_put(r, s));
        }
        for s in snapshot {
            lean_dec(s);
        }
        res
    }
}

unsafe extern "C" {
    static l_Lean_interruptExceptionId: O;
}

/// Whether `r`, a monadic result (borrowed), is the error `Exception.internal interruptExceptionId`:
/// `Core.checkInterrupted` saw the context's cancel token set by another thread, as `first_par`
/// does to the jobs that lose, and the run stopped wherever the cancellation found it. Check
/// mode then has no single result to compare: the port's run, which goes first, may have
/// finished or stopped elsewhere (tests/elab/try_library_suggestions.lean under load).
pub fn is_interrupted(r: O) -> bool {
    is_internal_error(r, unsafe { l_Lean_interruptExceptionId })
}

/// Whether `r`, a monadic result (borrowed), is the error `Exception.internal id _`.
fn is_internal_error(r: O, id: O) -> bool {
    unsafe {
        if lean_is_scalar(r) || lean_obj_tag(r) != 1 {
            return false;
        }
        let e = lean_ctor_get(r, 0);
        // `Exception.internal` is constructor 1, its `InternalExceptionId` a `Nat`.
        if lean_is_scalar(e) || lean_obj_tag(e) != 1 || lean_ctor_num_objs(e) == 0 {
            return false;
        }
        let i = lean_ctor_get(e, 0);
        lean_is_scalar(i) && std::ptr::eq(i, id)
    }
}

#[doc(hidden)]
#[macro_export]
macro_rules! __o {
    ($x:ident) => {
        *mut lean_abi::lean_object
    };
}

/// Defines a `SymM` function with the compiled calling convention: `$sym` takes its own
/// arguments, then the six implicit ones, runs `$body` (a `SymResult<O>` that may use
/// `$s: SymM`) and returns its `EST.Out`. Disabled by `SLEAN_RUST`, it forwards to the original;
/// under `SLEAN_RUST_CHECK` it is compared with it ([`check`]). `owned` lists its own arguments it
/// consumes, `borrowed` the others; `$boxed` is the `_boxed` form (every argument owned).
#[macro_export]
macro_rules! sym_entry {
    ($module:expr, $name:literal, fn $sym:ident($($a:ident),* $(,)?), boxed $boxed:ident, $s:ident,
     owned [$($o:ident),* $(,)?], borrowed [$($b:ident),* $(,)?], $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe, clippy::too_many_arguments)]
        pub unsafe extern "C" fn $sym(
            $($a: *mut lean_abi::lean_object,)*
            sctx: *mut lean_abi::lean_object,
            sst: *mut lean_abi::lean_object,
            ctx: *mut lean_abi::lean_object,
            st: *mut lean_abi::lean_object,
            cctx: *mut lean_abi::lean_object,
            cst: *mut lean_abi::lean_object,
        ) -> *mut lean_abi::lean_object {
            type O = *mut lean_abi::lean_object;
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($crate::__o!($a),)* O, O, O, O, O, O) -> O;
            let lean = move || unsafe {
                slean_leanobj::port::original_cached::<F>(&ORIGINAL, stringify!($sym))(
                    $($a,)* sctx, sst, ctx, st, cctx, cst)
            };
            if !slean_leanobj::port::enabled($module) {
                return lean();
            }
            let args = [sctx, sst, ctx, st, cctx, cst];
            let rust = move || {
                let $s = unsafe { $crate::monad::sym_m(&args) };
                $crate::monad::est_out(unsafe { $body })
            };
            unsafe { $crate::monad::check($module, $name, &[st, cst], &[sst], &[$($o),*], rust, lean) }
        }

        #[unsafe(no_mangle)]
        #[allow(clippy::too_many_arguments)]
        pub unsafe extern "C" fn $boxed(
            $($a: *mut lean_abi::lean_object,)*
            sctx: *mut lean_abi::lean_object,
            sst: *mut lean_abi::lean_object,
            ctx: *mut lean_abi::lean_object,
            st: *mut lean_abi::lean_object,
            cctx: *mut lean_abi::lean_object,
            cst: *mut lean_abi::lean_object,
            _world: *mut lean_abi::lean_object,
        ) -> *mut lean_abi::lean_object {
            unsafe {
                let r = $sym($($a,)* sctx, sst, ctx, st, cctx, cst);
                for o in [$($b,)* sctx, sst, ctx, st, cctx, cst] {
                    slean_rt::lean::lean_dec(o);
                }
                r
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Defined by Lean's `Init`, which unit tests do not link; slean-rt's references to it are
    /// never reached here.
    #[unsafe(no_mangle)]
    extern "C-unwind" fn lean_io_eprintln(_: O) -> O {
        panic!("lean_io_eprintln is defined by Lean's Init, not linked into unit tests")
    }

    fn ctor(tag: u32, fields: &[O]) -> O {
        unsafe {
            let o = lean_alloc_ctor(tag, fields.len() as u32, 0);
            for (i, &f) in fields.iter().enumerate() {
                lean_ctor_set(o, i as u32, f);
            }
            o
        }
    }

    /// spec 025 FR6: check mode recognizes an interrupted Lean run (`Exception.internal` with the
    /// interrupt id in an `EStateM` error) and nothing else.
    #[test]
    fn interrupted_results_are_recognized() {
        let id = lean_box(7);
        let interrupted = ctor(1, &[ctor(1, &[id, lean_box(0)])]);
        assert!(is_internal_error(interrupted, id));
        assert!(!is_internal_error(interrupted, lean_box(8)));
        // `Exception.error ref msg` (constructor 0), an `ok` result, a scalar.
        let error = ctor(1, &[ctor(0, &[lean_box(0), lean_box(7)])]);
        assert!(!is_internal_error(error, id));
        let ok = ctor(0, &[ctor(1, &[id, lean_box(0)])]);
        assert!(!is_internal_error(ok, id));
        assert!(!is_internal_error(lean_box(1), id));
        unsafe {
            for o in [interrupted, error, ok] {
                lean_dec(o);
            }
        }
    }
}
