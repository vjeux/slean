//! External objects owning a Rust value (spec 003 FR15): a Lean object of kind `LeanExternal`
//! whose data is a boxed `T`, dropped by its class's finalizer when the object is freed.
//!
//! - One class per Rust type, registered once per process ([`ExternalClass::of`]) in a registry
//!   keyed by `TypeId`; a caller keeps its class in a static, so that reading a value
//!   ([`ExternalClass::get`]) is a comparison of the object's class with it, without a lock. An
//!   external of any other class (another type's, or one the runtime or a C library made) reads
//!   as `None`.
//! - `T: Send + Sync + 'static`: an external object may be marked multi-threaded and reached from
//!   any thread, and its finalizer runs on whichever thread frees it. A plain [`Obj`] is not
//!   `Send`, so `T` can hold Lean values only as [`crate::Shared`] or [`crate::Persistent`] ones,
//!   which are multi-threaded or persistent from the moment they are made. That is why the class's
//!   `foreach` does nothing: `lean_mark_mt` and `lean_mark_persistent` never traverse into `T`,
//!   and nothing in `T` needs them to. `T`'s `Drop` must not panic: the finalizer runs inside the
//!   runtime's free path, and a panic would unwind through its frames.
//! - Compaction: a compactor (slean-olean-abi's, for `.olean` files, incremental snapshots and
//!   import images) writes an external only as the Lean object its value's
//!   [`ExternalValue::compact_as`] gives, in the external's place ([`compact_as_raw`]); a value
//!   without one cannot be compacted, as any external.

use crate::obj::Obj;
use slean_rt::lean::{
    LeanExternal, lean_alloc_external, lean_external_class, lean_get_external_class,
    lean_get_external_data, lean_is_scalar, lean_object, lean_ptr_tag,
    lean_register_external_class,
};
use std::any::TypeId;
use std::ffi::c_void;
use std::marker::PhantomData;
use std::sync::{Mutex, PoisonError};

/// A Rust value an external object can own (see the module documentation for the bounds).
pub trait ExternalValue: Send + Sync + 'static {
    /// The Lean object a compactor writes in this value's place, or `None` when the value cannot
    /// be compacted (the compactor then refuses it, as any external).
    fn compact_as(&self) -> Option<Obj> {
        None
    }
}

/// A registered class: its type, the runtime's class (an address: classes live for the whole
/// process) and the compaction of its values.
struct Registered {
    type_id: TypeId,
    class: usize,
    compact: unsafe fn(*mut c_void) -> Option<Obj>,
}

static CLASSES: Mutex<Vec<Registered>> = Mutex::new(Vec::new());

/// The class of the external objects owning a `T`.
pub struct ExternalClass<T: ExternalValue> {
    class: usize,
    _t: PhantomData<fn() -> T>,
}

impl<T: ExternalValue> Clone for ExternalClass<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ExternalValue> Copy for ExternalClass<T> {}

/// Frees the value of an external of `T`'s class.
///
/// # Safety
/// `data` is the data of an external object of `T`'s class, which is being freed.
unsafe extern "C-unwind" fn finalize<T: ExternalValue>(data: *mut c_void) {
    // SAFETY: the data of an external of `T`'s class is the pointer `Box::into_raw` gave in
    // `ExternalClass::wrap`, and the runtime calls the finalizer once, when the object is freed.
    drop(unsafe { Box::from_raw(data as *mut T) });
}

/// The class's `foreach`: nothing to visit (see the module documentation).
unsafe extern "C-unwind" fn foreach_nothing(_: *mut c_void, _: *mut lean_object) {}

/// [`ExternalValue::compact_as`] of the value of an external of `T`'s class.
///
/// # Safety
/// `data` is the data of a live external object of `T`'s class.
unsafe fn compact<T: ExternalValue>(data: *mut c_void) -> Option<Obj> {
    // SAFETY: by the contract, `data` is a live `Box<T>`'s pointer (freed only with its object).
    let v = unsafe { &*(data as *const T) };
    v.compact_as()
}

impl<T: ExternalValue> ExternalClass<T> {
    /// `T`'s class, registered on its first use (one class per type, for the whole process).
    pub fn of() -> Self {
        let id = TypeId::of::<T>();
        let mut classes = CLASSES.lock().unwrap_or_else(PoisonError::into_inner);
        let class = match classes.iter().find(|c| c.type_id == id) {
            Some(c) => c.class,
            None => {
                let class = lean_register_external_class(Some(finalize::<T>), Some(foreach_nothing))
                    as usize;
                classes.push(Registered {
                    type_id: id,
                    class,
                    compact: compact::<T>,
                });
                class
            }
        };
        ExternalClass {
            class,
            _t: PhantomData,
        }
    }

    /// A new external object owning `v`.
    pub fn wrap(&self, v: T) -> Obj {
        let data = Box::into_raw(Box::new(v)) as *mut c_void;
        // SAFETY: `class` is the registered class of `T`, whose finalizer frees a `Box<T>` and
        // whose `foreach` visits nothing, and `data` is such a box; the new object is owned.
        unsafe {
            Obj::from_raw(lean_alloc_external(
                self.class as *mut lean_external_class,
                data,
            ))
        }
    }

    /// The value `o` owns, if `o` is an external object of this class.
    pub fn get<'a>(&self, o: &'a Obj) -> Option<&'a T> {
        if o.tag() != Some(LeanExternal) {
            return None;
        }
        // SAFETY: `o` is an external object (checked), whose class and data fields are readable;
        // an external of this class owns the `Box<T>` `wrap` made at its data, freed only by the
        // finalizer when the object is freed, which the borrowed `o` prevents for `'a`; the value
        // is only read (`T: Sync`).
        unsafe {
            if lean_get_external_class(o.as_raw()) as usize != self.class {
                return None;
            }
            Some(&*(lean_get_external_data(o.as_raw()) as *const T))
        }
    }
}

/// What a compactor writes in place of the object `o`: for an external object of a class
/// registered here whose value has a [`ExternalValue::compact_as`], that object; `None` for any
/// other object.
///
/// # Safety
/// `o` is a live Lean object (or a boxed scalar), kept alive during the call.
pub unsafe fn compact_as_raw(o: *mut lean_object) -> Option<Obj> {
    if lean_is_scalar(o) {
        return None;
    }
    // SAFETY: `o` is a live object (the contract), whose header is readable, and an external
    // one's class and data fields too.
    let (class, data) = unsafe {
        if lean_ptr_tag(o) != LeanExternal {
            return None;
        }
        (
            lean_get_external_class(o) as usize,
            lean_get_external_data(o),
        )
    };
    let compact = {
        let classes = CLASSES.lock().unwrap_or_else(PoisonError::into_inner);
        classes.iter().find(|c| c.class == class)?.compact
    };
    // SAFETY: `o` is a live external of the class `compact` was registered with, so `data` is
    // its value (kept alive by the contract).
    unsafe { compact(data) }
}

/// [`compact_as_raw`] for a held object.
pub fn compact_as(o: &Obj) -> Option<Obj> {
    // SAFETY: `o` is held for the call.
    unsafe { compact_as_raw(o.as_raw()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LString, Value};
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Counted {
        n: u64,
        drops: &'static AtomicUsize,
    }

    impl Drop for Counted {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
        }
    }

    impl ExternalValue for Counted {}

    struct Other(#[allow(dead_code)] u64);

    impl ExternalValue for Other {}

    struct Replaced(crate::Shared<LString>);

    impl ExternalValue for Replaced {
        fn compact_as(&self) -> Option<Obj> {
            Some(Obj::new_ctor(1, [self.0.get().clone().into_obj(), Obj::boxed(7)], 0).finish())
        }
    }

    /// spec 003 FR15: an external's value reads back through its class.
    #[test]
    fn external_values_round_trip() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        let class = ExternalClass::<Counted>::of();
        let o = class.wrap(Counted {
            n: 42,
            drops: &DROPS,
        });
        assert_eq!(class.get(&o).map(|c| c.n), Some(42));
        let held = o.clone();
        assert_eq!(class.get(&held).map(|c| c.n), Some(42));
        assert!(
            ExternalClass::<Counted>::of().get(&o).is_some(),
            "one class per type"
        );
    }

    /// spec 003 FR15: an external of another class, and any other object, read as nothing.
    #[test]
    fn external_of_another_type_reads_nothing() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        let o = ExternalClass::<Counted>::of().wrap(Counted {
            n: 1,
            drops: &DROPS,
        });
        assert!(ExternalClass::<Other>::of().get(&o).is_none());
        let other = ExternalClass::<Other>::of().wrap(Other(2));
        assert!(ExternalClass::<Counted>::of().get(&other).is_none());
        assert!(ExternalClass::<Counted>::of().get(&Obj::boxed(3)).is_none());
        let s = LString::new("not external").into_obj();
        assert!(ExternalClass::<Counted>::of().get(&s).is_none());
    }

    /// spec 003 FR15: the value is dropped exactly once, when its last reference goes.
    #[test]
    fn external_values_drop_once() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        let o = ExternalClass::<Counted>::of().wrap(Counted {
            n: 5,
            drops: &DROPS,
        });
        let o2 = o.clone();
        drop(o);
        assert_eq!(DROPS.load(Ordering::SeqCst), 0, "still referenced");
        drop(o2);
        assert_eq!(DROPS.load(Ordering::SeqCst), 1);
        let shared = crate::Shared::new(ExternalClass::<Counted>::of().wrap(Counted {
            n: 6,
            drops: &DROPS,
        }));
        let threads: Vec<_> = (0..4)
            .map(|_| {
                let s = shared.clone();
                std::thread::spawn(move || drop(s))
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        assert_eq!(
            DROPS.load(Ordering::SeqCst),
            1,
            "the shared value is still held"
        );
        drop(shared);
        assert_eq!(DROPS.load(Ordering::SeqCst), 2);
    }

    /// spec 003 FR15: a compactor writes an external only as its value's replacement.
    #[test]
    fn external_compacts_as_its_replacement() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        let r = ExternalClass::<Replaced>::of()
            .wrap(Replaced(crate::Shared::new(LString::new("inside"))));
        let c = compact_as(&r).expect("a replacement");
        let ctor = c.ctor().expect("a constructor");
        assert_eq!(c.tag(), Some(1));
        assert_eq!(
            LString::cast_ref(ctor.field(0)).as_str(),
            "inside",
            "the replacement's fields"
        );
        assert_eq!(ctor.field(1).unbox(), Some(7));
        let plain = ExternalClass::<Counted>::of().wrap(Counted {
            n: 0,
            drops: &DROPS,
        });
        assert!(compact_as(&plain).is_none(), "no replacement: refused");
        assert!(compact_as(&Obj::boxed(1)).is_none());
        assert!(compact_as(&LString::new("s").into_obj()).is_none());
    }
}
