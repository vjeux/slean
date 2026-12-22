//! [`LeanStatic`]: a global that compiled C reads by symbol.

use crate::obj::{Obj, Value};
use crate::threads::Persistent;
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
            // spec 031 FR85: a module a program deferred, whose initializers then run.
            if (*p).is_null() {
                crate::ffi::run_unset_hook();
            }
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
    cell: slean_base::sync::OnceLock<Persistent<T>>,
    init: fn() -> T,
}

impl<T: Value> LeanLazy<T> {
    pub const fn new(init: fn() -> T) -> Self {
        LeanLazy {
            cell: slean_base::sync::OnceLock::new(),
            init,
        }
    }

    /// The value, built on first use.
    pub fn get(&'static self) -> &'static T {
        self.cell.get_or_init(|| build_persistent(self.init)).get()
    }
}

/// [`LeanLazy`] whose builder takes an argument: `init(arg)`. Generated code passes one shared
/// builder (`LString::new`, a name's, a static formatter's) and its data, where a closure per
/// static compiled to a function of its own (5,102 in slean-grammar's formatters).
pub struct LeanLazyWith<A: Copy + 'static, T: Value> {
    cell: slean_base::sync::OnceLock<Persistent<T>>,
    init: fn(A) -> T,
    arg: A,
}

impl<A: Copy + 'static, T: Value> LeanLazyWith<A, T> {
    pub const fn new(init: fn(A) -> T, arg: A) -> Self {
        LeanLazyWith {
            cell: slean_base::sync::OnceLock::new(),
            init,
            arg,
        }
    }

    /// The value, built on first use (as [`LeanLazy::get`]).
    pub fn get(&'static self) -> &'static T {
        self.cell
            .get_or_init(|| build_persistent(|| (self.init)(self.arg)))
            .get()
    }
}

/// A value for the rest of the process (a lazy static's): built by `init` under a heartbeat save/restore and
/// marked persistent (see [`LeanLazy`]), apart from the memory of the session it is first built in (spec 044
/// FR51).
pub fn build_persistent<T: Value>(init: impl FnOnce() -> T) -> Persistent<T> {
    unsafe extern "C" {
        fn lean_io_get_num_heartbeats() -> *mut lean_object;
        fn lean_io_set_heartbeats(n: *mut lean_object) -> *mut lean_object;
    }
    // SAFETY: the heartbeat counter of this thread, read as a `Nat` before `init` runs and set
    // back after (`IO.getNumHeartbeats`, `IO.setHeartbeats`, no world argument).
    let v = unsafe {
        let hb = lean_io_get_num_heartbeats();
        let v = slean_rt::alloc::persistent(init);
        // Other threads may hold `v`, or part of it: `init` can return a value something else keeps
        // (a name out of `names::name`'s cache, which a term given to a task holds too).
        v.as_obj().mark_persistent();
        slean_rt::lean::lean_dec(lean_io_set_heartbeats(hb));
        v
    };
    // spec 003 FR21: the value crosses threads as a `Persistent`, not a raw object.
    Persistent::of(&v).expect("a value just marked persistent")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LString, Shared};
    use slean_base::sync::Mutex;
    use std::sync::{Arc, Barrier};

    /// A name something else holds too, as one out of `names::name`'s cache may be.
    static CACHED: Mutex<Option<Shared<LString>>> = Mutex::new(None);

    /// spec 010 FR26: a constant whose builder returns a value other threads hold is never freed,
    /// however they take and drop their references while it is built. (Its count was set to 0 with a
    /// plain store: a reference dropped at that moment left it at 1, "a value just marked persistent"
    /// panicked, or the constant was freed while in use.)
    #[test]
    fn a_constant_over_a_value_other_threads_hold_is_never_freed() {
        for i in 0..2000 {
            let text = format!("name {i}");
            let name = Shared::new(LString::new(&text));
            *CACHED.lock().unwrap() = Some(name.clone());
            let go = Arc::new(Barrier::new(2));
            let other = {
                let (name, go) = (name.clone(), go.clone());
                std::thread::spawn(move || {
                    go.wait();
                    for _ in 0..200 {
                        drop(name.clone());
                    }
                })
            };
            let constant: &'static LeanLazy<LString> = Box::leak(Box::new(LeanLazy::new(|| {
                let name = CACHED.lock().unwrap().clone();
                name.expect("the cached name").into_inner()
            })));
            go.wait();
            let v = constant.get();
            other.join().unwrap();
            drop(name);
            *CACHED.lock().unwrap() = None;
            // Nothing else holds it now. Its count stays one that frees nothing, and its place is
            // not another string's.
            let others: Vec<LString> = (0..4).map(|_| LString::new("another")).collect();
            for _ in 0..3 {
                drop(v.clone());
            }
            assert!(
                Persistent::of(v).is_some(),
                "its count is {}",
                v.as_obj().rc()
            );
            assert_eq!(v.as_str(), text);
            drop(others);
        }
    }
}
