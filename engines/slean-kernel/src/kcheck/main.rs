//! `slean-kcheck FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--only NAME]... [--read-only] [--digest]`
//! (and `slean-kcheck --olean ...`): the Lean Kernel Arena's checker, the export reader and the
//! evaluation-based kernel and nothing else, by the functions `leanchecker --from-export` runs
//! ([`slean_kernel::kcheck::read_export`], [`slean_kernel::kcheck::check_export`]). It links none
//! of Lean's frontend, so it builds in seconds, also with profile instrumentation: `cargo xtask
//! kbench-build --pgo` runs it on training exports to make the profile it is then built with.
//! Exit codes: 0 accepted, 1 rejected, 2 declined. The toolchain's `bin/kcheck` is the
//! multi-call `lean` started as `kcheck` (spec 004 FR26), which runs the same `main`
//! ([`slean_kernel::kcheck::main`]).

#![forbid(unsafe_code)]

/// The plain `slean` build's allocator (slean-rt's heap for small blocks, transparent huge pages
/// on large ones).
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

fn main() {
    slean_kernel::kcheck::main()
}
