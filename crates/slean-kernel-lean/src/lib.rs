//! Lean v4.36.0's kernel (`src/kernel`) ported to Rust over Lean's own objects.
//!
//! This is the kernel the elaborator calls (`Environment.addDecl`, `Kernel.whnf`,
//! `Kernel.isDefEq`, `Kernel.check`). It keeps the C++ algorithm, caches, `check_system`
//! points and object ownership, so it allocates the same Lean objects as the C++ kernel
//! (heartbeats count allocations), hits the deterministic-timeout and recursion limits at the
//! same points, and builds the same `Kernel.Exception` values. slean's own checker for
//! exports, `.olean` files and builds is the separate, faster `slean-kernel`.
//!
//! Each module names the C++ file it ports. Lean is Apache 2.0 (see NOTICE).

#![forbid(unsafe_code)]

/// Whether the kernel follows Lean v4.37's C++ kernel (src/kernel, v4.37.0-rc2) where it
/// changed (spec 036 FR4).
pub(crate) const V4_37: bool = slean_version::TARGET.minor() >= 37;

pub mod cases_on;
pub mod cpp_map;
pub mod declaration;
pub mod environment;
pub mod exception;
pub mod expr;
pub mod ffi;
pub mod inductive;
pub mod instantiate;
pub mod interrupt;
pub mod level;
pub mod local_ctx;
pub mod name;
pub mod nat;
pub mod nbe_bridge;
pub mod obj;
pub mod quot;
pub mod sharecommon;
pub mod spec;
pub mod type_checker;

/// The kernel entry points this crate exports in place of Lean's C++ ones. A reference from code
/// the binary runs keeps them in the link. Also registers the speculative checks' hook with
/// `addDecl` when they are on (spec 013 FR9).
pub fn entry_points() -> Vec<*const ()> {
    spec::install();
    // The runtime resets the kernel's deterministic-timeout counter with its own heartbeat
    // (lean-patches/0060's contract).
    slean_rt::init::set_kernel_reset_hook(interrupt::reset_heartbeat);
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
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(|| {
        let before = slean_leanobj::abi::heartbeats();
        level::initialize_level();
        expr::initialize_expr();
        declaration::initialize_declaration();
        type_checker::initialize_type_checker();
        inductive::initialize_inductive();
        quot::initialize_quot();
        cases_on::initialize_cases_on();
        slean_leanobj::abi::set_heartbeats(before);
    });
}
