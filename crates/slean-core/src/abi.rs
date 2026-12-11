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

// ---------------------------------------------------------------------------------------------
// Monad dictionaries (the elaborator core's monad runtime will provide these)
// ---------------------------------------------------------------------------------------------

/// `x >>= k` with the `Monad m` dictionary `monad` (borrowed): `Bind.bind` is field 1.
pub fn bind(monad: &Obj, x: Obj, k: lean_abi::Closure) -> Obj {
    unsafe {
        let b = monad.field::<lean_abi::Closure>(1);
        lean_inc(b.as_raw());
        Obj::from_raw(lean_apply_4(
            b.as_raw(),
            lean_box(0),
            lean_box(0),
            x.into_raw(),
            k.into_raw(),
        ))
    }
}

/// `pure v`: `Applicative` is field 0 of `Monad`, `Pure.pure` field 1 of `Applicative`.
pub fn pure(monad: &Obj, v: Obj) -> Obj {
    unsafe {
        let p = monad.field::<Obj>(0).field::<lean_abi::Closure>(1);
        lean_inc(p.as_raw());
        Obj::from_raw(lean_apply_2(p.as_raw(), lean_box(0), v.into_raw()))
    }
}

/// `f <$> x`: `Functor` is field 0 of `Applicative`, `Functor.map` its field 0.
pub fn map(monad: &Obj, f: lean_abi::Closure, x: Obj) -> Obj {
    unsafe {
        let m = monad
            .field::<Obj>(0)
            .field::<Obj>(0)
            .field::<lean_abi::Closure>(0);
        lean_inc(m.as_raw());
        Obj::from_raw(lean_apply_4(
            m.as_raw(),
            lean_box(0),
            lean_box(0),
            f.into_raw(),
            x.into_raw(),
        ))
    }
}

/// `getEnv` with the `MonadEnv m` dictionary (field 0).
pub fn get_env(monad_env: &Obj) -> Obj {
    unsafe { monad_env.field::<Obj>(0).clone() }
}

/// `modifyEnv f` with the `MonadEnv m` dictionary (field 1).
pub fn modify_env(monad_env: &Obj, f: lean_abi::Closure) -> Obj {
    unsafe { app1(monad_env.field::<lean_abi::Closure>(1), f) }
}

unsafe extern "C" {
    /// `NameSet.insert` (Lean/Data/NameMap/Basic.lean), Lean's compiled code: the twin in
    /// `std_data::tree_map` does not yet allocate as it does.
    pub fn l_Lean_NameSet_insert(s: O, n: O) -> O;
    /// `NameMap.insert` (Lean/Data/NameMap/Basic.lean), Lean's compiled code (see above).
    pub fn l_Lean_NameMap_insert___redArg(m: O, n: O, a: O) -> O;
}

/// Lean's `reset` on a constructor `o` (owned) with `N` object fields: the fields, each now an
/// owned reference, and `o`'s cell for reuse when `o` was exclusive (`None`: shared, so its
/// fields were retained and `o` released; the caller allocates a new cell). With [`reuse`], this
/// allocates exactly as Lean's compiled reset/reuse does.
///
/// # Safety
/// `o` is a constructor object with at least `N` object fields.
pub unsafe fn reset<const N: usize>(o: O) -> ([O; N], Option<O>) {
    // SAFETY: the caller's contract; an exclusive `o` keeps its slots, which `reuse` overwrites
    // without releasing (their references moved into the result).
    unsafe {
        let mut f = [std::ptr::null_mut(); N];
        for (i, x) in f.iter_mut().enumerate() {
            *x = lean_ctor_get(o, i as u32);
        }
        if lean_is_exclusive(o) {
            (f, Some(o))
        } else {
            for &x in &f {
                lean_inc(x);
            }
            lean_dec(o);
            (f, None)
        }
    }
}

/// Lean's `reuse`: `cell` (from [`reset`]) with `fields` stored, or a new constructor with tag
/// `tag`, `N` object fields and `scalar_sz` scalar bytes when there is no cell. The caller then
/// sets every scalar field.
///
/// # Safety
/// `cell` comes from [`reset`] of an object of this shape; `fields` are owned references.
pub unsafe fn reuse<const N: usize>(
    cell: Option<O>,
    tag: u32,
    fields: [O; N],
    scalar_sz: u32,
) -> O {
    // SAFETY: the caller's contract; a new cell has room for the fields and scalars.
    unsafe {
        let c = match cell {
            Some(c) => c,
            None => lean_alloc_ctor(tag, N as u32, scalar_sz),
        };
        for (i, x) in fields.into_iter().enumerate() {
            lean_ctor_set(c, i as u32, x);
        }
        c
    }
}
