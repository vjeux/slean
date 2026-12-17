//! `slean-kcheck [check] FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--only NAME]... [--read-only] [--digest]`
//! (and `slean-kcheck [check] --olean ...`, as `slean check --olean`): `slean check` with the
//! evaluation-based kernel and nothing else. It links none of Lean's frontend, so it builds in
//! seconds, also with profile instrumentation: `cargo xtask kbench-build --pgo` runs it on
//! training exports to make the profile `slean` is then built with (the kernel's functions are
//! the same code in both). Its verdicts, exit codes (0 accepted, 1 rejected, 2 declined) and
//! global allocator are those of the plain `slean check`, so `cargo xtask kbench --checker
//! slean=PATH/slean-kcheck` measures the kernel and the export reader as `slean check` runs them.
//! The toolchain's `bin/kcheck` is the multi-call `lean` started as `kcheck` (spec 004 FR26),
//! which runs the same `main` ([`slean_kernel::kcheck::main`]).

#![forbid(unsafe_code)]

/// The plain `slean` build's allocator (transparent huge pages on large blocks).
#[cfg(not(feature = "rt-heap"))]
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

/// With the feature `rt-heap`, slean-rt's heap (a pure-Rust small-object allocator after mimalloc),
/// for comparing allocators (the `macbench` workflow's `features` input). Not the default: on
/// Apple Silicon it ran as fast as the system allocator, with 1-3% more memory (Dec 15).
#[cfg(feature = "rt-heap")]
#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

fn main() {
    slean_kernel::kcheck::main()
}
