//! The `slean` binary: the toolchain's `bin/lean` and, through links to it, its other tools
//! (spec 004 FR26). Everything it does is the driver's ([`slean_driver::main`]); this package
//! holds only what a binary must, its global allocator, and its link (its build script), so a
//! relink compiles nothing but its own two files.

#![forbid(unsafe_code)]

mod process;

fn main() {
    slean_driver::main()
}

/// Without a Lean runtime linked (the build `cargo xtask kbench-build` benchmarks), the
/// system allocator with transparent huge pages asked for on large blocks: checking a large
/// export reads gigabytes at random, and with 4 KB pages most reads also miss the TLB.
#[cfg(all(not(slean_linked), not(feature = "slean-runtime")))]
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;
