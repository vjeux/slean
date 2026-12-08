//! Helpers over Lean's objects shared by slean-core's ports (the skeleton generator's runtime will
//! provide these).

use lean_abi::init::prelude::Name;
use lean_abi::init::system::io_error::Error as IOError;
use lean_abi::{Closure, Handle, Obj};
use slean_rt::lean::*;

pub type O = *mut lean_object;

/// `o` as a view of another type (the same object).
pub fn cast<T: Handle>(o: impl Handle) -> T {
    unsafe { T::from_raw(o.into_raw()) }
}

/// A new reference to a borrowed view, as another type.
pub fn share<T: Handle>(o: &impl Handle) -> T {
    unsafe {
        lean_inc(o.as_raw());
        T::from_raw(o.as_raw())
    }
}

/// `f a`, `f` borrowed, `a` consumed.
pub fn app1(f: &Closure, a: impl Handle) -> Obj {
    unsafe {
        lean_inc(f.as_raw());
        Obj::from_raw(lean_apply_1(f.as_raw(), a.into_raw()))
    }
}

/// `f a b`, `f` borrowed.
pub fn app2(f: &Closure, a: impl Handle, b: impl Handle) -> Obj {
    unsafe {
        lean_inc(f.as_raw());
        Obj::from_raw(lean_apply_2(f.as_raw(), a.into_raw(), b.into_raw()))
    }
}

/// A closure of `f` (a function of object parameters only) with `fixed` arguments.
pub fn closure<const N: usize>(f: *const (), arity: u32, fixed: [Obj; N]) -> Closure {
    unsafe {
        let c = lean_alloc_closure(f as *mut _, arity, N as u32);
        for (i, a) in fixed.into_iter().enumerate() {
            lean_closure_set(c, i as u32, a.into_raw());
        }
        Closure::from_raw(c)
    }
}

/// Runs the `IO α` action `act` (borrowed): its value, or the error result.
pub fn run_io(act: &Obj) -> Result<Obj, O> {
    unsafe {
        lean_inc(act.as_raw());
        let r = lean_apply_1(act.as_raw(), lean_box(0));
        io_value(r)
    }
}

/// An IO result's value (consumed), or the result itself when it is an error.
pub fn io_value(r: O) -> Result<Obj, O> {
    unsafe {
        if lean_io_result_is_error(r) {
            return Err(r);
        }
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        Ok(Obj::from_raw(v))
    }
}

pub fn io_ok(v: impl Handle) -> O {
    unsafe { lean_io_result_mk_ok(v.into_raw()) }
}

pub fn io_error(e: IOError) -> O {
    unsafe { lean_io_result_mk_error(e.into_raw()) }
}

pub fn anonymous() -> Name {
    cast(Obj::boxed(0))
}

/// `throw (IO.userError msg)` as an IO result.
pub fn io_user_error(msg: &str) -> O {
    io_error(IOError::user_error(lean_abi::Str::new(msg)))
}

/// A `Name` of dotted components (`Name.str` all the way down).
pub fn name_of(s: &str) -> Name {
    let mut n = anonymous();
    for c in s.split('.') {
        n = Name::str(n, lean_abi::Str::new(c));
    }
    n
}

static EMPTY_ARRAY: slean_leanobj::statics::ObjOnce = slean_leanobj::statics::ObjOnce::new();

/// A closed term (persistent, as the compiled code's: owning it costs nothing, and allocations
/// count as heartbeats).
pub fn closed<T: Handle>(
    c: &'static slean_leanobj::statics::ObjOnce,
    init: unsafe extern "C-unwind" fn() -> O,
) -> T {
    unsafe { T::from_raw(c.get(init)) }
}

/// `#[]`
pub fn empty_array<T: Handle>() -> lean_abi::Array<T> {
    unsafe extern "C-unwind" fn init() -> O {
        unsafe { lean_mk_empty_array() }
    }
    closed(&EMPTY_ARRAY, init)
}

/// A view as a plain object (the same object).
pub trait IntoObj {
    fn into_obj(self) -> Obj;
}

impl<T: Handle> IntoObj for T {
    fn into_obj(self) -> Obj {
        cast(self)
    }
}
