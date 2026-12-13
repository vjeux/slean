//! The `slean` binary: the toolchain's `bin/lean` and, through links to it, its other tools
//! (spec 004 FR26). Everything it does is the driver's ([`slean_driver::main`]); this package
//! holds only what a binary must, its global allocator, and reads the link arguments (its build
//! script), so a relink compiles nothing but this file.

/// The modules of Lean's implementation and whether a Rust port replaces each, written beside
/// the link arguments (`slean --slean-ported`).
const PORTED: &str = include_str!(concat!(env!("OUT_DIR"), "/ported.txt"));

fn main() {
    slean_driver::main(PORTED)
}

/// Rust allocations go to the linked Lean runtime's allocator (mimalloc in Lean's runtime, the
/// runtime's heap in slean-rt), which is several times faster than glibc's for the small
/// allocations of slean's Rust code (import maps, the IR interpreter's interning).
#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;

/// Without a Lean runtime linked (the build `cargo xtask kbench-build` benchmarks), the
/// system allocator with transparent huge pages asked for on large blocks: checking a large
/// export reads gigabytes at random, and with 4 KB pages most reads also miss the TLB.
#[cfg(all(not(slean_linked), not(feature = "slean-runtime")))]
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

#[cfg(all(slean_linked, not(feature = "slean-runtime")))]
mod lean_alloc {
    use std::alloc::{GlobalAlloc, Layout};
    unsafe extern "C" {
        fn mi_malloc(size: usize) -> *mut u8;
        fn mi_malloc_aligned(size: usize, align: usize) -> *mut u8;
        fn mi_zalloc_aligned(size: usize, align: usize) -> *mut u8;
        fn mi_realloc_aligned(p: *mut u8, size: usize, align: usize) -> *mut u8;
        fn mi_free(p: *mut u8);
    }
    pub struct LeanAlloc;
    // SAFETY: mimalloc's functions honor `GlobalAlloc`'s contract: blocks of at least the asked
    // size at the asked alignment (the aligned variants above 8 bytes, which `mi_malloc`
    // guarantees), null on failure, freed only by `mi_free` (any block, whatever its layout).
    unsafe impl GlobalAlloc for LeanAlloc {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            // SAFETY: see the impl.
            unsafe {
                if l.align() <= 8 {
                    mi_malloc(l.size())
                } else {
                    mi_malloc_aligned(l.size(), l.align())
                }
            }
        }
        unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
            // SAFETY: see the impl (zeroed by mimalloc).
            unsafe { mi_zalloc_aligned(l.size(), l.align()) }
        }
        unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
            // SAFETY: `p` is a live block of this allocator at alignment `l.align()` (the
            // caller's contract), kept at that alignment.
            unsafe { mi_realloc_aligned(p, new_size, l.align()) }
        }
        unsafe fn dealloc(&self, p: *mut u8, _l: Layout) {
            // SAFETY: `p` is a live block of this allocator (the caller's contract).
            unsafe { mi_free(p) }
        }
    }
    #[global_allocator]
    static GLOBAL: LeanAlloc = LeanAlloc;
}
