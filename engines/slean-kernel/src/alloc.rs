//! The kernel's allocation helpers: the global allocator of the plain `slean` build and of
//! `slean-kcheck` (slean-rt-core's [`HugePageAlloc`]), and the trim of the C library's heap
//! after a heavy declaration's session.

#[cfg(target_os = "linux")]
pub use slean_rt_core::alloc::HugePageAlloc;
/// Elsewhere, the system allocator.
#[cfg(not(target_os = "linux"))]
pub use std::alloc::System as HugePageAlloc;

/// spec 014 FR28: gives the free memory of the C library's arenas back to the system (glibc's
/// `malloc_trim(0)`, which returns every arena's free pages, those between live blocks included),
/// at most once a second. A heavy declaration's session gives back gigabytes when it ends (a
/// CFSG certificate's big numbers), which glibc's per-thread arenas otherwise keep: 68 GiB of 88
/// workers' on the CFSG closure (gruszka-verify, Dec 15). A no-op without glibc, and while a
/// session of the process runs ([`slean_rt_core::alloc::trim_system_heap`]).
pub fn trim_system_heap() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use slean_base::sync::OnceLock;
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
        slean_rt_core::alloc::trim_system_heap();
    }
}
