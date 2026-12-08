//! Calls between Rust and Lean closures. A Lean closure is applied with its own arguments
//! followed by a monad's implicit arguments ([`apply_m`]); a Rust closure handed to Lean code
//! becomes a Lean closure object whose function is a fixed trampoline ([`rust_closure`]).

use crate::core_m::{CoreResult, result_of};
use crate::views::{Obj, own};
use slean_rt::lean::*;
use std::sync::OnceLock;

type O = *mut lean_object;

/// Applies the closure `f` to `args` and then to the monad's implicit arguments `implicit`
/// (borrowed: each gets a reference for the call), and takes the `EStateM` result apart.
pub fn apply_m(f: &Obj, args: Vec<Obj>, implicit: &[O]) -> CoreResult {
    let mut all: Vec<O> = args.into_iter().map(Obj::into_raw).collect();
    for &o in implicit {
        unsafe { lean_inc(o) };
        all.push(o);
    }
    unsafe {
        lean_inc(f.as_raw());
        result_of(own(lean_apply_n(
            f.as_raw(),
            all.len() as u32,
            all.as_mut_ptr(),
        )))
    }
}

/// A Rust closure for Lean code: called with its arguments borrowed, it returns an owned object.
pub type RustFn = Box<dyn FnMut(&[O]) -> O>;

fn external_class() -> *mut lean_external_class {
    struct Class(*mut lean_external_class);
    unsafe impl Send for Class {}
    unsafe impl Sync for Class {}
    static CLASS: OnceLock<Class> = OnceLock::new();
    unsafe extern "C-unwind" fn finalize(p: *mut std::ffi::c_void) {
        drop(unsafe { Box::from_raw(p as *mut RustFn) });
    }
    unsafe extern "C-unwind" fn foreach(_: *mut std::ffi::c_void, _: O) {}
    CLASS
        .get_or_init(|| Class(lean_register_external_class(Some(finalize), Some(foreach))))
        .0
}

fn call(ext: O, args: &[O]) -> O {
    unsafe {
        let f = &mut *(lean_get_external_data(ext) as *mut RustFn);
        let r = f(args);
        for &a in args {
            lean_dec(a);
        }
        lean_dec(ext);
        r
    }
}

macro_rules! trampolines {
    ($($name:ident($($a:ident),*);)*) => {$(
        unsafe extern "C" fn $name(ext: O, $($a: O),*) -> O {
            call(ext, &[$($a),*])
        }
    )*};
}

trampolines! {
    tramp1(a0);
    tramp2(a0, a1);
    tramp3(a0, a1, a2);
    tramp4(a0, a1, a2, a3);
    tramp5(a0, a1, a2, a3, a4);
    tramp6(a0, a1, a2, a3, a4, a5);
    tramp7(a0, a1, a2, a3, a4, a5, a6);
    tramp8(a0, a1, a2, a3, a4, a5, a6, a7);
    tramp9(a0, a1, a2, a3, a4, a5, a6, a7, a8);
    tramp10(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9);
    tramp11(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
    tramp12(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
}

/// A Lean closure of `arity` arguments (at most 12, as Lean code calls it: the monad's implicit
/// arguments included) running `f`.
pub fn rust_closure(arity: u32, f: RustFn) -> Obj {
    let fun: *const std::ffi::c_void = match arity {
        1 => tramp1 as *const _,
        2 => tramp2 as *const _,
        3 => tramp3 as *const _,
        4 => tramp4 as *const _,
        5 => tramp5 as *const _,
        6 => tramp6 as *const _,
        7 => tramp7 as *const _,
        8 => tramp8 as *const _,
        9 => tramp9 as *const _,
        10 => tramp10 as *const _,
        11 => tramp11 as *const _,
        12 => tramp12 as *const _,
        _ => panic!("rust_closure: arity {arity} unsupported"),
    };
    unsafe {
        let ext = lean_alloc_external(
            external_class(),
            Box::into_raw(Box::new(f)) as *mut std::ffi::c_void,
        );
        let c = lean_alloc_closure(fun as *mut std::ffi::c_void, arity + 1, 1);
        lean_closure_set(c, 0, ext);
        own(c)
    }
}

/// `ST.mkRef v`.
pub fn st_mk_ref(v: Obj) -> Obj {
    unsafe { own(lean_st_mk_ref(v.into_raw())) }
}
