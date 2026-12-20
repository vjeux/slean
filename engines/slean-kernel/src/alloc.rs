//! A global allocator for the plain `slean` build (no Lean runtime linked): small blocks from
//! slean-rt's heap, large ones from the system allocator, asking for transparent huge pages on
//! every large block.
//!
//! Checking a large export reads gigabytes at random: terms, values, the workers' tables.
//! With 4 KB pages most of those reads also miss the TLB. On systems whose transparent
//! huge pages are left to `madvise` (as on many Linux distributions), only memory that
//! asks for them gets them. With them, LTS checked in 18.5 s instead of 23.5 s.
//!
//! spec 014 FR51: on Linux the blocks of up to 32 KB come from slean-rt's heap (a small-object
//! allocator after mimalloc, [`slean_rt_core::alloc::RustAlloc`], which hands larger ones to the
//! C library): the C library's `malloc`, `free` and `realloc` were 1.5% of a Mathlib check's
//! instructions.

use std::alloc::{GlobalAlloc, Layout};

/// The allocator the blocks come from.
#[cfg(target_os = "linux")]
const INNER: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;
/// The allocator the blocks come from.
#[cfg(not(target_os = "linux"))]
const INNER: std::alloc::System = std::alloc::System;

/// Blocks at least this large ask for huge pages.
#[cfg(target_os = "linux")]
const HUGE_MIN: usize = 4 << 20;
/// The huge page size the hint is aligned to.
#[cfg(target_os = "linux")]
const HUGE_PAGE: usize = 2 << 20;

/// slean-rt's heap for small blocks and the system allocator for large ones, with
/// `MADV_HUGEPAGE` on the whole huge pages inside every block of at least 4 MB (Linux; elsewhere,
/// the system allocator alone).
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

// SAFETY: every method passes its arguments on to `INNER` unchanged, so the `GlobalAlloc`
// contract holds as it does for `INNER` (which routes each block back by its layout); `hint`
// reads and writes no memory.
unsafe impl GlobalAlloc for HugePageAlloc {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc`, passed on.
        let p = unsafe { INNER.alloc(l) };
        hint(p, l.size());
        p
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        // SAFETY: the caller's guarantees for `alloc_zeroed`, passed on.
        let p = unsafe { INNER.alloc_zeroed(l) };
        hint(p, l.size());
        p
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: the caller's guarantees for `realloc` (`p` came from this allocator, which is
        // `INNER`'s), passed on.
        let q = unsafe { INNER.realloc(p, l, new_size) };
        hint(q, new_size);
        q
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: the caller's guarantees for `dealloc` (`p` came from `INNER`), passed on.
        unsafe { INNER.dealloc(p, l) }
    }
}

/// spec 014 FR28: gives the free memory of the C library's arenas back to the system (glibc's
/// `malloc_trim(0)`, which returns every arena's free pages, those between live blocks included),
/// at most once a second. A heavy declaration's session gives back gigabytes when it ends (a
/// CFSG certificate's big numbers), which glibc's per-thread arenas otherwise keep: 68 GiB of 88
/// workers' on the CFSG closure (gruszka-verify, Dec 15). A no-op without glibc.
pub fn trim_system_heap() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use std::sync::OnceLock;
        use std::sync::atomic::{AtomicU64, Ordering};
        static START: OnceLock<std::time::Instant> = OnceLock::new();
        static NEXT_MS: AtomicU64 = AtomicU64::new(0);
        let now = START
            .get_or_init(std::time::Instant::now)
            .elapsed()
            .as_millis() as u64;
        let next = NEXT_MS.load(Ordering::Relaxed);
        if now < next
            || NEXT_MS
                .compare_exchange(next, now + 1000, Ordering::Relaxed, Ordering::Relaxed)
                .is_err()
        {
            return;
        }
        // SAFETY: `malloc_trim` takes each arena's lock itself and gives back only free memory:
        // any thread may call it at any time, as glibc documents (slean-rt-core's
        // `alloc::trim_system_heap` makes the same call).
        unsafe {
            libc::malloc_trim(0);
        }
    }
}
