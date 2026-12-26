//! spec 043 FR19: `Runtime.deepCopy` (Lean 4.37) of what has no value yet.
#![allow(clippy::missing_safety_doc)]

mod frame_stubs;

use slean_rt_core::lean::*;
use slean_rt_core::observe::{Reads, set_reads_hook};
use std::sync::atomic::{AtomicUsize, Ordering};

static TOLD: AtomicUsize = AtomicUsize::new(0);

fn told(what: Reads) {
    assert_eq!(what, Reads::Unseen);
    TOLD.fetch_add(1, Ordering::SeqCst);
}

unsafe extern "C-unwind" fn seven(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(7)
}

/// spec 043 FR19: a copy that's refused since a thunk has no value yet is told of, wherever that one is in the object; one that's refused
/// for good (a reference) isn't, nor one that's made.
#[test]
fn a_copy_refused_for_now_is_told_of() {
    set_reads_hook(told);
    let asked = || TOLD.load(Ordering::SeqCst);
    // SAFETY: fresh objects, each released once.
    unsafe {
        let copies = |o: *mut lean_object| {
            let r = slean_rt_core::io::deep_copy(o);
            let is = lean_io_result_is_ok(r);
            lean_dec(r);
            is
        };
        let code = seven as unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object;
        let thunk = lean_mk_thunk(lean_alloc_closure(code as *mut std::ffi::c_void, 1, 0));
        let pair = lean_alloc_ctor(0, 2, 0);
        lean_inc(thunk);
        lean_ctor_set(pair, 0, mk_string("beside"));
        lean_ctor_set(pair, 1, thunk);
        assert!(!copies(pair));
        assert_eq!(asked(), 1, "a thunk that nobody asked");
        assert_eq!(lean_thunk_get(thunk), lean_box(7));
        assert!(copies(pair), "with its value");
        let cell = slean_rt_core::object::lean_st_mk_ref(lean_box(0));
        assert!(!copies(cell), "a reference");
        assert_eq!(asked(), 1);
        for o in [pair, thunk, cell] {
            lean_dec(o);
        }
    }
}
