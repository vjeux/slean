//! spec 014 FR8: a store takes memory only for the pages its writes reach, whatever its allocator
//! does with zeroed blocks: the chunks and chunk tables are mapped, not allocated.
#![cfg(target_os = "linux")]

use std::alloc::{GlobalAlloc, Layout, System};

/// An allocator that clears the zeroed blocks it hands out by writing them, as one that recycles
/// its memory does (glibc's arenas under a fixed mmap threshold, spec 010 FR38): every page of
/// such a block is resident.
struct Clearing;

// SAFETY: every call is passed on to the system allocator, `alloc_zeroed` clearing what it got.
unsafe impl GlobalAlloc for Clearing {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc`, passed on.
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: the caller's guarantees for `dealloc`, passed on.
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc_zeroed`; the block is `l.size()` bytes.
        unsafe {
            let p = System.alloc(l);
            if !p.is_null() {
                std::ptr::write_bytes(p, 0, l.size());
            }
            p
        }
    }
}

#[global_allocator]
static ALLOC: Clearing = Clearing;

/// The process's resident bytes.
fn resident() -> usize {
    let statm = std::fs::read_to_string("/proc/self/statm").expect("/proc/self/statm");
    let pages: usize = statm
        .split_whitespace()
        .nth(1)
        .and_then(|p| p.parse().ok())
        .expect("statm's resident pages");
    pages * 4096
}

/// spec 014 FR8: 32 new stores (each writes the first entry of four kinds) take a few MiB, not
/// the ~8 MB of tables and first chunks each would hold were they cleared by writing (positive
/// control: with the chunks and tables allocated zeroed, they took 269 MiB here; mapped but backed
/// by transparent huge pages, 43 MiB).
#[test]
fn a_small_store_holds_only_the_pages_it_writes() {
    let before = resident();
    let stores: Vec<slean_term::Store> = (0..32).map(|_| slean_term::Store::new()).collect();
    let grown = resident().saturating_sub(before);
    assert!(grown < 16 << 20, "32 new stores took {} MiB", grown >> 20);
    drop(stores);
}
