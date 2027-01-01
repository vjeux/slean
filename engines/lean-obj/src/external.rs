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
//!   without one cannot be compacted, as any external. A value that slean keeps behind the fields of an object's type
//!   ([`ManagedValue::IS_BEHIND`]) isn't written at all.

use crate::obj::Obj;
use slean_base::sync::{Mutex, PoisonError};
use slean_rt::lean::{
    LeanExternal, lean_alloc_external, lean_apply_1, lean_dec, lean_external_class,
    lean_get_external_class, lean_get_external_data, lean_inc, lean_is_scalar, lean_object,
    lean_ptr_tag, lean_register_external_class,
};
use std::any::TypeId;
use std::ffi::c_void;
use std::marker::PhantomData;

/// A Rust value an external object can own (see the module documentation for the bounds).
pub trait ExternalValue: Send + Sync + 'static {
    /// Whether all that such a value holds is what it was asked before and the answers, which any other one would give, too: no two objects differ by what it holds
    /// ([`crate::graph::Walk::differ`]).
    const ONLY_REMEMBERS: bool = false;

    /// The Lean object a compactor writes in this value's place, or `None` when the value cannot
    /// be compacted (the compactor then refuses it, as any external).
    fn compact_as(&self) -> Option<Obj> {
        None
    }
}

/// A registered class: its type, the runtime's class (an address: classes live for the whole
/// process), the compaction of its values and whether they only remember
/// ([`ExternalValue::ONLY_REMEMBERS`]).
struct Registered {
    type_id: TypeId,
    class: usize,
    compact: unsafe fn(*mut c_void) -> Option<Obj>,
    only_remembers: bool,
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
                    only_remembers: T::ONLY_REMEMBERS,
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

/// Whether `a` and `b` are external objects of one class, whose values only remember ([`ExternalValue::ONLY_REMEMBERS`]).
pub(crate) fn only_remember(a: &Obj, b: &Obj) -> bool {
    let class = |o: &Obj| {
        // SAFETY: an external object (checked), whose class is readable.
        (o.tag() == Some(LeanExternal))
            .then(|| unsafe { lean_get_external_class(o.as_raw()) as usize })
    };
    let (Some(of), Some(other)) = (class(a), class(b)) else {
        return false;
    };
    let classes = CLASSES.lock().unwrap_or_else(PoisonError::into_inner);
    of == other && classes.iter().any(|c| c.class == of && c.only_remembers)
}

/// [`compact_as_raw`] for a held object.
pub fn compact_as(o: &Obj) -> Option<Obj> {
    // SAFETY: `o` is held for the call.
    unsafe { compact_as_raw(o.as_raw()) }
}

// ---------------------------------------------------------------------------------------------
// Managed external objects holding plain Lean `Obj`s (spec 003 FR22)
// ---------------------------------------------------------------------------------------------

/// A Rust container owned directly by a `LeanExternal` object that MAY hold plain single-threaded
/// Lean [`Obj`] handles (`spec 003 FR22`).
///
/// Unlike [`ExternalValue`] (which requires `Send + Sync`, holds Lean values only as `Shared` or
/// `Persistent`, and registers a no-op `foreach`), a `ManagedValue` exposes every Lean [`Obj`] it
/// holds through [`ManagedValue::visit_objs`] so Lean's `m_foreach` marks the entire reachable
/// graph multi-threaded (`lean_mark_mt`) or persistent
/// (`lean_mark_persistent`) before the external object can cross threads.
///
/// Contract:
/// - `visit_objs` MUST visit every Lean [`Obj`] stored anywhere inside `self`; missing one would
///   leave a single-threaded `Obj` inside a multi-threaded external.
/// - `T` MUST NOT use non-thread-safe interior mutability (`Cell` / `RefCell`); mutations happen
///   exclusively through [`ManagedClass::make_mut`], which mutates in place ONLY while the
///   external is single-threaded and uniquely owned (`o.is_exclusive()`, i.e. `rc == 1`), and
///   copy-on-write clones into a fresh single-threaded external whenever shared (`rc > 1`) or
///   already multi-threaded / persistent (`rc <= 0`). Once marked MT or persistent, a managed
///   external is strictly immutable forever.
/// - `Drop` MUST NOT panic (finalizers run inside Lean's free path, spec 003 FR15).
pub trait ManagedValue: Clone + 'static {
    /// Whether slean keeps such a value behind the fields that an object's type has (spec 016 FR18): it's no part of the object where that
    /// is written to a file, copied or compared ([`slean_rt::object::own_fields`]).
    const IS_BEHIND: bool = false;

    /// Visits every Lean [`Obj`] held inside `self` for Lean's `m_foreach` traversal.
    fn visit_objs(&self, f: &mut dyn FnMut(&Obj));

    /// [`ExternalValue::compact_as`]: what a compactor writes in this value's place.
    fn compact_as(&self) -> Option<Obj> {
        None
    }
}

/// The class of managed external objects owning a `T: ManagedValue` (spec 003 FR22).
pub struct ManagedClass<T: ManagedValue> {
    class: usize,
    _t: PhantomData<fn() -> T>,
}

impl<T: ManagedValue> Clone for ManagedClass<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ManagedValue> Copy for ManagedClass<T> {}

/// Frees the value of a managed external of `T`'s class.
///
/// # Safety
/// `data` is the data of an external object of `T`'s class, which is being freed.
unsafe extern "C-unwind" fn finalize_managed<T: ManagedValue>(data: *mut c_void) {
    // SAFETY: the data of a managed external of `T`'s class is the pointer `Box::into_raw` gave
    // in `ManagedClass::wrap`, and the runtime calls the finalizer once when the object is freed.
    // If the external crossed threads, `foreach_managed` already marked all held `Obj`s MT.
    drop(unsafe { Box::from_raw(data as *mut T) });
}

/// Lean `m_foreach` callback for `ManagedClass<T>`: invokes `f` on every `Obj` visited by
/// [`ManagedValue::visit_objs`].
///
/// # Safety
/// `data` is a live `Box<T>` owned by the external object, and `f` is a borrowed 1-argument
/// closure passed by `lean_mark_mt` / `lean_mark_persistent`.
unsafe extern "C-unwind" fn foreach_managed<T: ManagedValue>(
    data: *mut c_void,
    f: *mut lean_object,
) {
    // SAFETY: by contract, `data` points to a live `T` and `f` is a live borrowed 1-arg closure.
    // Lean's `lean_external_foreach_proc` contract passes owned references to `lean_apply_1(f, c)`
    // (`lean_inc` on both `f` and `child`, and `lean_dec` on the unit return).
    unsafe {
        let v = &*(data as *const T);
        v.visit_objs(&mut |o| {
            let child = o.as_raw();
            if !lean_is_scalar(child) {
                lean_inc(f);
                lean_inc(child);
                lean_dec(lean_apply_1(f, child));
            }
        });
    }
}

/// [`ManagedValue::compact_as`] of the value of a managed external of `T`'s class.
///
/// # Safety
/// `data` is the data of a live external object of `T`'s class.
unsafe fn compact_managed<T: ManagedValue>(data: *mut c_void) -> Option<Obj> {
    // SAFETY: the data of a managed external of `T`'s class points to a live `T` (`ManagedClass::wrap`).
    let v = unsafe { &*(data as *const T) };
    v.compact_as()
}

impl<T: ManagedValue> ManagedClass<T> {
    /// `T`'s managed external class, registered once per process.
    pub fn of() -> Self {
        let id = TypeId::of::<T>();
        let mut classes = CLASSES.lock().unwrap_or_else(PoisonError::into_inner);
        let class = match classes.iter().find(|c| c.type_id == id) {
            Some(c) => c.class,
            None => {
                let class = lean_register_external_class(
                    Some(finalize_managed::<T>),
                    Some(foreach_managed::<T>),
                );
                if T::IS_BEHIND {
                    slean_rt::object::keep_behind(class);
                }
                let class = class as usize;
                classes.push(Registered {
                    type_id: id,
                    class,
                    compact: compact_managed::<T>,
                    only_remembers: false,
                });
                class
            }
        };
        ManagedClass {
            class,
            _t: PhantomData,
        }
    }

    /// A new single-threaded external object owning `v`.
    pub fn wrap(&self, v: T) -> Obj {
        let data = Box::into_raw(Box::new(v)) as *mut c_void;
        // SAFETY: `class` is the registered managed class of `T` whose finalizer frees `Box<T>`
        // and whose `foreach` traverses `T::visit_objs`; the new object is owned (`rc == 1`).
        unsafe {
            Obj::from_raw(lean_alloc_external(
                self.class as *mut lean_external_class,
                data,
            ))
        }
    }

    /// spec 044 FR61: what an object of this class holds is the same for all sessions of a process.
    pub fn is_everyones(&self) {
        slean_rt::session::is_everyones(self.class as *mut lean_external_class);
    }

    /// An object with the constructor's number `tag` and three fields, the last of which owns `v`: it stays for good, and the two others are numbers until
    /// [`ManagedClass::fill_two`] gives them something else (`slean_rt::given`).
    pub fn three_for_good(&self, tag: u8, fields: [usize; 2], v: T) -> Obj {
        let data = Box::into_raw(Box::new(v)) as *mut c_void;
        let fields = fields.map(slean_rt::lean::lean_box);
        // SAFETY: as [`ManagedClass::wrap`]'s; a new object, which is never freed.
        unsafe {
            Obj::from_raw(slean_rt::given::three(
                tag,
                fields,
                self.class as *mut lean_external_class,
                data,
            ))
        }
    }

    /// The first two fields of `o`, one of [`ManagedClass::three_for_good`]'s whose first two are numbers still, once.
    pub(crate) fn fill_two(&self, o: &Obj, fields: [crate::Persistent<Obj>; 2]) {
        // SAFETY: it's such an object (whoever calls has asked for what's behind it), and what it gets is never freed.
        unsafe { slean_rt::given::fill_two(o.as_raw(), fields.map(|x| x.get().as_raw())) }
    }

    /// The value `o` owns, if `o` is a managed external of this class. Safe to read on any thread
    /// because MT / persistent managed externals are strictly immutable.
    #[inline]
    pub fn get<'a>(&self, o: &'a Obj) -> Option<&'a T> {
        if o.tag() != Some(LeanExternal) {
            return None;
        }
        // SAFETY: `o` is an external object (checked) of this class, keeping its `Box<T>` alive
        // for `'a`; no `&mut T` can exist while `&Obj` is borrowed or on any other thread once MT.
        unsafe {
            if lean_get_external_class(o.as_raw()) as usize != self.class {
                return None;
            }
            Some(&*(lean_get_external_data(o.as_raw()) as *const T))
        }
    }

    /// Mutable access to the value `o` owns, if `o` is a managed external of this class:
    /// - Mutates in place when `o.is_exclusive()` (`rc == 1`, single-threaded and uniquely owned).
    /// - Copy-on-write clones `T` into a fresh single-threaded (`rc == 1`) external when shared
    ///   (`rc > 1`) or already multi-threaded / persistent (`rc <= 0`), preserving strict
    ///   immutability of MT externals and guaranteeing any future `lean_mark_mt` traverses newly
    ///   inserted single-threaded `Obj`s.
    #[inline]
    pub fn make_mut<'a>(&self, o: &'a mut Obj) -> Option<&'a mut T> {
        if o.tag() != Some(LeanExternal) {
            return None;
        }
        // SAFETY: `o` is a live external object (checked) whose class matches `self.class`.
        unsafe {
            if lean_get_external_class(o.as_raw()) as usize != self.class {
                return None;
            }
            if !o.is_exclusive() {
                let cloned = (&*(lean_get_external_data(o.as_raw()) as *const T)).clone();
                *o = self.wrap(cloned);
            }
            // Now `o.is_exclusive()` (`rc == 1`): sole owner on this thread, safe to borrow `&mut`.
            Some(&mut *(lean_get_external_data(o.as_raw()) as *mut T))
        }
    }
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
                slean_base::thread::spawn(move || drop(s))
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

    #[derive(Clone)]
    struct ManagedBag {
        items: Vec<Obj>,
        drops: &'static AtomicUsize,
    }

    impl Drop for ManagedBag {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
        }
    }

    impl ManagedValue for ManagedBag {
        fn visit_objs(&self, f: &mut dyn FnMut(&Obj)) {
            for o in &self.items {
                f(o);
            }
        }
    }

    /// spec 003 FR22: a managed external marked multi-threaded (`lean_mark_mt` via `Shared::new`)
    /// marks every `Obj` it holds multi-threaded through `m_foreach`, remains immutable across
    /// threads, copy-on-write clones into a fresh single-threaded external on `make_mut`, and
    /// drops cleanly on any thread.
    #[test]
    fn managed_external_marks_every_held_obj_mt_and_cows_after_crossing_threads() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        let class = ManagedClass::<ManagedBag>::of();

        let s1 = LString::new("alpha").into_obj();
        let s2 = Obj::new_ctor(0, [LString::new("beta").into_obj()], 0).finish();
        assert!(s1.rc() > 0 && s2.rc() > 0, "fresh objects start ST");

        let mut ext = class.wrap(ManagedBag {
            items: vec![s1.clone(), s2.clone()],
            drops: &DROPS,
        });
        // Exclusive ST mutation happens in place (no clone, no extra drop).
        let ptr_before = ext.addr();
        let s3 = LString::new("gamma").into_obj();
        class.make_mut(&mut ext).unwrap().items.push(s3.clone());
        assert_eq!(ext.addr(), ptr_before, "ST exclusive make_mut is in-place");
        assert_eq!(DROPS.load(Ordering::SeqCst), 0);
        assert!(
            compact_as(&ext).is_none(),
            "compaction refuses managed externals"
        );

        // Marking MT traverses `m_foreach` -> every held `Obj` becomes MT (`rc < 0`).
        let shared = crate::Shared::new(ext);
        assert!(shared.get().rc() < 0, "external itself is MT");
        assert!(s1.rc() < 0, "held string s1 marked MT by m_foreach");
        assert!(s2.rc() < 0, "held ctor s2 marked MT by m_foreach");
        assert!(
            s2.ctor().unwrap().field(0).rc() < 0,
            "nested child of s2 marked MT by m_foreach"
        );
        assert!(s3.rc() < 0, "in-place pushed s3 marked MT by m_foreach");

        // Send across threads: read safely, COW on `make_mut` (creating a fresh ST external), and
        // drop cleanly on the remote thread.
        let remote = shared.clone();
        let remote_len = slean_base::thread::spawn(move || {
            let mut local = remote.into_inner();
            let orig_addr = local.addr();
            assert_eq!(class.get(&local).unwrap().items.len(), 3);
            let s4 = LString::new("delta").into_obj();
            assert!(s4.rc() > 0, "fresh object on remote thread is ST");
            class.make_mut(&mut local).unwrap().items.push(s4);
            assert_ne!(
                local.addr(),
                orig_addr,
                "MT external must COW-clone on make_mut"
            );
            assert_eq!(local.rc(), 1, "COW clone is fresh ST exclusive");
            let len = class.get(&local).unwrap().items.len();
            drop(local);
            len
        })
        .join()
        .unwrap();
        assert_eq!(remote_len, 4);
        assert_eq!(
            class.get(shared.get()).unwrap().items.len(),
            3,
            "original MT external stays untouched"
        );
        assert_eq!(DROPS.load(Ordering::SeqCst), 1, "remote COW clone dropped");
        drop(shared);
        assert_eq!(
            DROPS.load(Ordering::SeqCst),
            2,
            "original MT external dropped"
        );
    }

    /// spec 003 FR22: `lean_mark_persistent` traverses a managed external through `m_foreach` so
    /// every held `Obj` becomes persistent (`rc == 0`).
    #[test]
    fn managed_external_marks_every_held_obj_persistent() {
        static DROPS: AtomicUsize = AtomicUsize::new(0);
        let class = ManagedClass::<ManagedBag>::of();
        let s1 = LString::new("persist-a").into_obj();
        let s2 = LString::new("persist-b").into_obj();
        assert!(s1.rc() > 0 && s2.rc() > 0);
        let ext = class.wrap(ManagedBag {
            items: vec![s1.clone(), s2.clone()],
            drops: &DROPS,
        });
        ext.mark_persistent();
        assert_eq!(ext.rc(), 0, "external is persistent");
        assert_eq!(s1.rc(), 0, "held s1 marked persistent by m_foreach");
        assert_eq!(s2.rc(), 0, "held s2 marked persistent by m_foreach");
        drop(ext);
        assert_eq!(
            DROPS.load(Ordering::SeqCst),
            0,
            "persistent external never drops"
        );
    }
}
