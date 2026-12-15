//! A global allocator for the plain `slean` build (no Lean runtime linked): the system
//! allocator, asking for transparent huge pages on every large block.
//!
//! Checking a large export reads gigabytes at random: terms, values, the workers' tables.
//! With 4 KB pages most of those reads also miss the TLB. On systems whose transparent
//! huge pages are left to `madvise` (as on many Linux distributions), only memory that
//! asks for them gets them. With them, LTS checked in 18.5 s instead of 23.5 s.

use std::alloc::{GlobalAlloc, Layout, System};

/// Blocks at least this large ask for huge pages.
#[cfg(target_os = "linux")]
const HUGE_MIN: usize = 4 << 20;
/// The huge page size the hint is aligned to.
#[cfg(target_os = "linux")]
const HUGE_PAGE: usize = 2 << 20;

/// The system allocator, with `MADV_HUGEPAGE` on the whole huge pages inside every block
/// of at least 4 MB (Linux; elsewhere, the system allocator alone).
pub struct HugePageAlloc;

/// Asks for huge pages on the whole huge pages of `size` bytes at `p`.
#[inline]
fn hint(p: *mut u8, size: usize) {
    #[cfg(target_os = "linux")]
    if !p.is_null() && size >= HUGE_MIN {
        let start = (p as usize).next_multiple_of(HUGE_PAGE);
        let end = (p as usize + size) & !(HUGE_PAGE - 1);
        if end > start {
            // SAFETY: `start..end` lies inside the block just allocated. `MADV_HUGEPAGE`
            // only changes how the kernel backs its pages: no memory is read, written or
            // unmapped, and a failure (ignored) leaves the block as it was.
            unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_HUGEPAGE) };
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (p, size);
}

// SAFETY: every method passes its arguments on to the system allocator unchanged, so the
// `GlobalAlloc` contract holds as it does for `System`; `hint` reads and writes no memory.
unsafe impl GlobalAlloc for HugePageAlloc {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc`, passed on.
        let p = unsafe { System.alloc(l) };
        hint(p, l.size());
        p
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc_zeroed`, passed on.
        let p = unsafe { System.alloc_zeroed(l) };
        hint(p, l.size());
        p
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's guarantees for `realloc` (`p` came from this allocator,
        // which is `System`'s), passed on.
        let q = unsafe { System.realloc(p, l, new_size) };
        hint(q, new_size);
        q
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: the caller's guarantees for `dealloc` (`p` came from `System`), passed on.
        unsafe { System.dealloc(p, l) }
    }
}
