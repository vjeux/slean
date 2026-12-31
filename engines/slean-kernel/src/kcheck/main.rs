//! `slean-kcheck FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--only NAME]... [--read-only] [--digest]`
//! (and `slean-kcheck --olean ...`): the Lean Kernel Arena's checker, the export reader and the
//! evaluation-based kernel and nothing else, by the functions `leanchecker --from-export` runs
//! ([`slean_kernel::kcheck::read_export`], [`slean_kernel::kcheck::check_export`]). It links none
//! of Lean's frontend, so it builds in seconds, also with profile instrumentation: `cargo xtask
//! kbench-build --pgo` runs it on training exports to make the profile it is then built with.
//! Exit codes: 0 accepted, 1 rejected, 2 where nothing is found out: declined, or a file that isn't there, or no memory left. A cargo target for the arena and slean's own
//! checks (`cargo xtask kbench`, `slean-format-check`): no toolchain ships it.

#![forbid(unsafe_code)]

/// The plain `slean` build's allocator (slean-rt's heap for small blocks, transparent huge pages
/// on large ones).
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

fn main() -> std::process::ExitCode {
    // (fits: 0 to 2)
    std::process::ExitCode::from(slean_kernel::kcheck::main() as u8)
}
