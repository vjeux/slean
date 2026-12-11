//! The Lean runtime, binary-compatible with Lean v4.36.0's C ABI (`include/lean/lean.h`): the
//! crate the rest of slean depends on. The tier-1 core (allocator, object headers and reference
//! counts, layouts, closures and apply, thunks, tasks, libuv edges) is slean-rt-core, re-exported
//! here whole; the runtime functions written on lean-obj's safe API move to slean-rt-std
//! (specs/010-runtime/plan.md).

#![forbid(unsafe_code)]

pub use slean_rt_core::*;
// Linked here, so every user of slean-rt gets the runtime functions written on the safe API (their
// C entries, with `abi`); Rust code can call them directly as `slean_rt::slean_rt_std::…`.
pub use slean_rt_std;
