//! Marking a value persistent goes into each object once (spec 010 FR26, FR39, `proofs/MarkedOnce.lean`). A binary of its own: it counts the memory that its thread asks for.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// The system's memory, with the bytes that each thread asked for.
struct Counting;

thread_local! {
    static ASKED: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: the system's allocator, asked as it's asked.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let _ = ASKED.try_with(|n| n.set(n.get() + l.size()));
        // SAFETY: as asked.
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: as asked.
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// The objects that wait to be gone into are on a list, the first 32 of them without any memory. An import's environment has a million fields with the one empty array, an array that isn't
/// marked yet: so it was on the list as often. Whether it's this thread's own or shared by several.
#[test]
fn what_many_hold_is_gone_into_once() {
    const FIELDS: usize = 100_000;
    for shared in [false, true] {
        // SAFETY: objects built and owned here, by this thread alone until they're marked.
        let asked = unsafe {
            let one = lean_alloc_array(1, 1);
            lean_array_set_core(one, 0, lean_box(7));
            let many = lean_alloc_array(FIELDS, FIELDS);
            lean_inc_n(one, FIELDS);
            (0..FIELDS).for_each(|i| lean_array_set_core(many, i, one));
            if shared {
                lean_mark_mt(many);
            }
            let before = ASKED.get();
            lean_mark_persistent(many);
            let asked = ASKED.get() - before;
            for o in [one, many] {
                assert!(slean_rt_core::object::is_kept(o));
            }
            asked
        };
        assert_eq!(asked, 0, "shared: {shared}: one of them waits at a time");
    }
}
