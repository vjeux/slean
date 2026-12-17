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

/// A constant Lean value Rust code builds once, on first use (a trace class's name, an option's
/// name): the Rust counterpart of a compiled module's closed term. Built under a heartbeat
/// save/restore, since Lean builds its closed terms at initialization, outside any budget (a
/// first use charging the allocation would make heartbeats depend on which computation came
/// first), and marked persistent, so reads from any thread touch no reference count.
pub struct LeanLazy<T: Value> {
    cell: std::sync::OnceLock<PersistentObj>,
    init: fn() -> T,
}

/// A persistent object: never freed, its reference count never touched.
struct PersistentObj(Obj);
// SAFETY: a persistent object is immutable and reference-count free, so any thread may read it.
unsafe impl Send for PersistentObj {}
// SAFETY: as above.
unsafe impl Sync for PersistentObj {}

impl<T: Value> LeanLazy<T> {
    pub const fn new(init: fn() -> T) -> Self {
        LeanLazy {
            cell: std::sync::OnceLock::new(),
            init,
        }
    }

    /// The value, built on first use.
    pub fn get(&'static self) -> &'static T {
        let p = self
            .cell
            .get_or_init(|| build_persistent(|| (self.init)().into_obj()));
        T::cast_ref(&p.0)
    }
}

/// [`LeanLazy`] whose builder takes an argument: `init(arg)`. Generated code passes one shared
/// builder (`LString::new`, a name's, a static formatter's) and its data, where a closure per
/// static compiled to a function of its own (5,102 in slean-grammar's formatters).
pub struct LeanLazyWith<A: Copy + 'static, T: Value> {
    cell: std::sync::OnceLock<PersistentObj>,
    init: fn(A) -> T,
    arg: A,
}

impl<A: Copy + 'static, T: Value> LeanLazyWith<A, T> {
    pub const fn new(init: fn(A) -> T, arg: A) -> Self {
        LeanLazyWith {
            cell: std::sync::OnceLock::new(),
            init,
            arg,
        }
    }

    /// The value, built on first use (as [`LeanLazy::get`]).
    pub fn get(&'static self) -> &'static T {
        let p = self
            .cell
            .get_or_init(|| build_persistent(|| (self.init)(self.arg).into_obj()));
        T::cast_ref(&p.0)
    }
}

/// A lazy static's value: built by `init` under a heartbeat save/restore and marked persistent
/// (see [`LeanLazy`]).
fn build_persistent(init: impl FnOnce() -> Obj) -> PersistentObj {
    unsafe extern "C" {
        fn lean_io_get_num_heartbeats() -> *mut lean_object;
        fn lean_io_set_heartbeats(n: *mut lean_object) -> *mut lean_object;
    }
    // SAFETY: the heartbeat counter of this thread, read as a `Nat` before `init` runs and set
    // back after (`IO.getNumHeartbeats`, `IO.setHeartbeats`, no world argument); marking the
    // object we own persistent makes it immortal.
    unsafe {
        let hb = lean_io_get_num_heartbeats();
        let v = init();
        slean_rt::lean::lean_mark_persistent(v.as_raw());
        slean_rt::lean::lean_dec(lean_io_set_heartbeats(hb));
        PersistentObj(v)
    }
}
