//! The kernel entry points the elaborator calls (`Environment.addDecl`, `Kernel.whnf`,
//! `Kernel.isDefEq`, `Kernel.check`, `mkCasesOn`), over Lean's own objects: slean-kernel decides
//! every declaration and query (its evaluation-based kernel, and its port of Lean's type checker,
//! [`nbe_bridge`]); this crate decodes Lean's objects for it, encodes what it generates and the
//! exceptions it raises (`Kernel.Exception`, as Lean's kernel builds them), keeps Lean's kernel's
//! limits (heartbeats, recursion depth, cancellation), and builds `casesOn`
//! (`library/constructions/cases_on.cpp`).
//!
//! Each module names the C++ file it ports. Lean is Apache 2.0 (see NOTICE).

#![forbid(unsafe_code)]

pub mod ahead;
pub mod cases_on;
pub mod codec;
pub mod environment;
pub mod exception;
/// An export file's constants as Lean's objects (`lake check`'s and `lake comparator`'s).
pub mod exported_env;
pub mod ffi;
pub mod headers;
mod in_file;
mod in_memory;
pub mod interrupt;
mod known;
pub mod local_ctx;
pub mod name;
pub mod names;
pub mod nbe_bridge;
pub mod open;
mod records;
pub mod rests_on;
mod saved;
pub mod stack;
pub(crate) mod stored_recursor;
mod unfit;

/// Has the runtime reset the kernel's deterministic-timeout counter with its own heartbeat
/// (lean-patches/0060's contract).
pub fn install() {
    slean_rt::init::set_kernel_reset_hook(interrupt::reset_heartbeat);
}

/// The kernel entry points this crate exports in place of Lean's C++ ones. A reference from code
/// the binary runs keeps them in the link.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        ffi::lean_add_decl as *const (),
        ffi::lean_add_decl_without_checking as *const (),
        ffi::lean_elab_add_decl as *const (),
        ffi::lean_elab_add_decl_without_checking as *const (),
        ffi::lean_kernel_is_def_eq as *const (),
        ffi::lean_kernel_whnf as *const (),
        ffi::lean_kernel_check as *const (),
        ffi::lean_internal_get_believer_trust_level as *const (),
        ffi::lean_mk_cases_on as *const (),
    ]
}

/// Creates the persistent objects the C++ kernel creates when Lean initializes
/// (`initialize_kernel_module`, `initialize_library_module`). The entry points call it; the
/// first call's allocations are taken back out of the heartbeat count, so no command sees them,
/// as no command sees the C++ kernel's initialization.
pub fn initialize() {
    static INIT: slean_base::sync::Once = slean_base::sync::Once::new();
    INIT.call_once(|| {
        let before = slean_leanobj::abi::heartbeats();
        cases_on::initialize_cases_on();
        slean_leanobj::abi::set_heartbeats(before);
        slean_rt::containers::regions::at_free(nbe_bridge::let_go);
    });
}
