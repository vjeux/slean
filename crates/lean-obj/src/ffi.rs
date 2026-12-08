//! The doors of the tier-2 FFI glue: raw-pointer conversions that only the glue macros
//! (`export!`, `import!`, `global!`, `trampoline!`, written with IR) use. Ports never call
//! these: they are `unsafe`, and tier-3 crates forbid `unsafe` code.

use crate::obj::{Obj, Value};
use slean_rt::lean::lean_object;

/// Takes ownership of one reference to `p` as a `T`.
///
/// # Safety
/// `p` is a valid Lean object or boxed scalar whose reference the caller gives up.
#[doc(hidden)]
pub unsafe fn from_raw<T: Value>(p: *mut lean_object) -> T {
    // SAFETY: the caller's contract.
    T::from_obj(unsafe { Obj::from_raw(p) })
}

/// A borrowed `p` as `&T` for the duration of the borrow of `slot`.
///
/// # Safety
/// `*slot` is a valid Lean object or boxed scalar that stays alive while the result is used.
#[doc(hidden)]
pub unsafe fn borrow<T: Value>(slot: &*mut lean_object) -> &T {
    // SAFETY: `Obj` is `repr(transparent)` over the pointer; the caller keeps it alive.
    T::cast_ref(unsafe { &*(slot as *const *mut lean_object as *const Obj) })
}

/// Gives up ownership of `v`'s reference, as a raw pointer for C.
#[doc(hidden)]
pub fn into_raw<T: Value>(v: T) -> *mut lean_object {
    v.into_obj().into_raw()
}

/// The raw pointer of a borrowed value, for passing it borrowed to C.
#[doc(hidden)]
pub fn as_raw<T: Value>(v: &T) -> *mut lean_object {
    v.as_obj().as_raw()
}
