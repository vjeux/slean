//! The `slean` binary: the toolchain's `bin/lean` and, through links to it, its other tools
//! (spec 004 FR26). Everything it does is the driver's ([`slean_driver::main`]); this package
//! holds only what a binary must, its global allocator, and its link (its build script), so a
//! relink compiles nothing but this file.

#![forbid(unsafe_code)]

fn main() {
    slean_driver::main()
}

/// spec 010 FR67: a reference to the C library's math functions from this crate's own object, for
/// which the linker takes the C library's `libm` (build.rs names it first) before it reads Rust's
/// libraries, whose `cbrt`, `floor`, ... would otherwise be the ones Lean's `Float` calls.
#[used]
static C_LIBRARY_MATH: fn(f64) -> f64 = f64::sin;

/// spec 035 FR10: the setup a program linked against slean's `libleanshared` (this binary's link as
/// a shared library) needs before Lean runs in it, which slean's `lean_initialize` calls by this
/// name.
#[lean_obj_macros::c_entry]
pub extern "C" fn slean_library_setup() {
    slean_driver::library_setup()
}

/// Rust allocations go to slean-rt's heap, the runtime's allocator, which is several times faster
/// than glibc's for the small allocations of slean's Rust code (import maps, the IR interpreter's
/// interning).
#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;

/// Without a Lean runtime linked (the build `cargo xtask kbench-build` benchmarks), the
/// system allocator with transparent huge pages asked for on large blocks: checking a large
/// export reads gigabytes at random, and with 4 KB pages most reads also miss the TLB.
#[cfg(all(not(slean_linked), not(feature = "slean-runtime")))]
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;
