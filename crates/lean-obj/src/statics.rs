//! [`LeanStatic`]: a global that compiled C reads by symbol.

use crate::obj::{Obj, Value};
use slean_rt::lean::lean_object;
use std::cell::UnsafeCell;
use std::marker::PhantomData;

/// A global holding a Lean value, laid out as the `lean_object*` global compiled C reads by
/// symbol (`repr(transparent)` over the pointer), so the tier-2 `global!` macro can export it as
/// `l_<symbol>`. Set once, in module-initialization order, and read as `&T`.
#[repr(transparent)]
pub struct LeanStatic<T: Value> {
    cell: UnsafeCell<*mut lean_object>,
    _t: PhantomData<fn() -> T>,
}

// SAFETY: the value is set once during module initialization (single-threaded, before any
// reader) and marked persistent, so readers on any thread only read an immutable object whose
// reference counts are never touched.
unsafe impl<T: Value> Sync for LeanStatic<T> {}

impl<T: Value> LeanStatic<T> {
    pub const fn new() -> Self {
        LeanStatic {
            cell: UnsafeCell::new(std::ptr::null_mut()),
            _t: PhantomData,
        }
    }

    /// Sets the value (once; marks it persistent, as Lean's initializer does).
    pub fn set(&self, v: T) {
        let p = v.into_obj().into_raw();
        // SAFETY: initialization is single-threaded and happens before any read; the previous
        // value must be unset (checked), so no reader holds it; marking persistent makes later
        // reads from any thread reference-count free.
        unsafe {
            assert!((*self.cell.get()).is_null(), "a LeanStatic is set twice");
            slean_rt::lean::lean_mark_persistent(p);
            *self.cell.get() = p;
        }
    }

    /// The value. Panics when it is not set yet.
    pub fn get(&self) -> &T {
        // SAFETY: after `set`, the cell holds a valid persistent object that is never replaced;
        // `T` is `repr(transparent)` over `Obj`, which is `repr(transparent)` over the pointer.
        unsafe {
            let p = self.cell.get();
            assert!(
                !(*p).is_null(),
                "a LeanStatic is read before its module's initializer ran"
            );
            T::cast_ref(&*(p as *const Obj))
        }
    }

    /// Whether the value is set.
    pub fn is_set(&self) -> bool {
        // SAFETY: reading the pointer itself (written once during initialization).
        unsafe { !(*self.cell.get()).is_null() }
    }
}

impl<T: Value> Default for LeanStatic<T> {
    fn default() -> Self {
        Self::new()
    }
}
