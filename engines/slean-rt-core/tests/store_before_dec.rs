//! spec 010 FR59: a slot of an object holds its new value before the value it held is released.
//! An external object's finalizer, which that release runs, reads the slot: it finds the new
//! value, never the object being freed (store after `lean_dec`, the order of Lean's `lean.h`,
//! left the freed object in the slot while the finalizer ran, which a finalizer that unwinds or
//! reads the slot turns into a double free or a use after free).
#![cfg(feature = "abi")]

use core::ffi::c_void;
use core::sync::atomic::{AtomicUsize, Ordering};
use slean_rt_core::lean::*;

/// The address of the slot the finalizer reads.
static SLOT: AtomicUsize = AtomicUsize::new(0);
/// What the slot held when the finalizer ran (0 until it ran).
static SEEN: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C-unwind" fn finalize(_data: *mut c_void) {
    let slot = SLOT.load(Ordering::SeqCst) as *const *mut lean_object;
    // SAFETY: the test points `SLOT` at a slot of an object that outlives the release running
    // this finalizer.
    let held = unsafe { *slot };
    SEEN.store(held as usize, Ordering::SeqCst);
}

unsafe extern "C-unwind" fn foreach(_data: *mut c_void, _f: b_lean_obj_arg) {}

/// A new external object whose finalizer records what [`SLOT`] holds.
fn external(class: *mut lean_external_class) -> *mut lean_object {
    // SAFETY: a registered class, which lives for the process; its finalizer takes any data.
    unsafe { lean_alloc_external(class, core::ptr::null_mut()) }
}

/// The value the finalizer saw, once the release below `slot`'s update ran it.
fn seen_after(slot: *mut *mut lean_object, update: impl FnOnce()) -> *mut lean_object {
    SLOT.store(slot as usize, Ordering::SeqCst);
    SEEN.store(0, Ordering::SeqCst);
    update();
    SEEN.load(Ordering::SeqCst) as *mut lean_object
}

#[test]
fn a_finalizer_finds_the_new_value_in_the_slot_it_was_released_from() {
    let class = lean_register_external_class(Some(finalize), Some(foreach));
    // SAFETY: each object is built here with one reference, owned by the test, and released once.
    unsafe {
        // An array's element (`Array.uset`).
        let arr = lean_alloc_array(1, 1);
        *lean_array_cptr(arr) = external(class);
        let arr = {
            let mut out = core::ptr::null_mut();
            let seen = seen_after(lean_array_cptr(arr), || {
                out = lean_array_uset(arr, 0, lean_box(7));
            });
            assert_eq!(
                seen,
                lean_box(7),
                "array element: the freed object was still there"
            );
            out
        };
        lean_dec(arr);

        // A constructor's field (`reset`'s `lean_ctor_release`).
        let ctor = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(ctor, 0, external(class));
        let seen = seen_after(lean_ctor_obj_cptr(ctor), || lean_ctor_release(ctor, 0));
        assert_eq!(
            seen,
            lean_box(0),
            "constructor field: the freed object was still there"
        );
        lean_dec(ctor);

        // A thread-local reference (`ST.Ref.set`).
        let r = lean_st_mk_ref(external(class));
        let value = core::ptr::addr_of_mut!((*(r as *mut lean_ref_object)).m_value);
        let seen = seen_after(value, || {
            assert_eq!(lean_st_ref_put(r, lean_box(9)), lean_box(0));
        });
        assert_eq!(
            seen,
            lean_box(9),
            "reference: the freed object was still there"
        );
        lean_dec(r);
    }
}
