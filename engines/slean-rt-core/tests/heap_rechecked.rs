//! spec 003 FR33: `SLEAN_DEBUG=recheck` looks at what's about to be made read-only. A process of its own: the switch is read once.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{close, lean_alloc_object, persistent};
use slean_rt_core::lean::{
    LeanArray, LeanExternal, LeanPromise, LeanRef, LeanThunk, lean_set_non_heap_header,
};
use slean_rt_core::making::Of;

/// Whether a thread can close memory that has an object of the kind `tag`, among others.
fn closes(tag: u8) -> bool {
    let make = move || {
        persistent(Of::file(0), || {
            for tag in [0, LeanArray, tag, LeanThunk] {
                // SAFETY: a fresh object of the header's size, which nobody reads or frees.
                unsafe { lean_set_non_heap_header(lean_alloc_object(24), 24, tag.into(), 0) }
            }
        });
        close();
    };
    std::thread::spawn(make).join().is_ok()
}

/// spec 003 FR33: a cell, a promise and an external object are refused there; what a pack's reader makes isn't.
#[test]
fn no_cell_is_made_read_only() {
    // SAFETY: before anything asks for the switch, in a process with one test.
    unsafe { std::env::set_var("SLEAN_DEBUG", "recheck") };
    assert!(closes(3));
    assert!(![LeanRef, LeanPromise, LeanExternal].into_iter().any(closes));
}
