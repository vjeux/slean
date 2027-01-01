//! Lean's own frontend, standard library and Lake running on slean's runtime, kernel, IR engine
//! and database, with the functions Lean implements in C++ reimplemented in Rust; `EXTERNS.md`
//! lists every C/C++ function Lean's code relies on and which track replaces it.

// spec 003 FR1: no unsafe code; the shell's C entry is slean-rt's (`startup::lean_main_args`).
#![forbid(unsafe_code)]

pub mod cpp;
mod lcnf_dump;
pub mod leanchecker;
pub mod leanir;

// The unit tests link as the binary does with `--features slean-runtime`: the C entries of Lean's
// CaDiCaL bindings come from slean-cadical (a dev-dependency, as the binary's slean-driver has it).
#[cfg(test)]
use slean_cadical as _;
// (the C entries of slean-lean's ports, which nothing here names)
use slean_lean_capi as _;
use std::ffi::OsString;

/// Whether this build links Lean's frontend (`SLEAN_INTERNAL_LINK_ARGS` at build time).
pub const LINKED: bool = cfg!(slean_linked);

/// Runs Lean's command line on `args` (including the program name) and returns its exit code,
/// exactly like Lean v4.36.0's `lean` executable (Lean's `src/util/shell.cpp`: initialization,
/// option parsing through `Lean.Shell`, then `lean_shell_main` on a thread with Lean's stack
/// size). `None` when the frontend is not linked.
#[cfg(slean_linked)]
pub fn lean_main_with(args: &[OsString]) -> Option<i32> {
    set_up();
    Some(slean_rt::startup::lean_main_args(args))
}

/// [`lean_main_with`] in a build that does not link Lean's frontend: `None`.
#[cfg(not(slean_linked))]
pub fn lean_main_with(_args: &[OsString]) -> Option<i32> {
    None
}

/// What every process that runs Lean code does first: each of slean's tools, and a program linked against slean's
/// `libleanshared` (spec 035 FR33). It references the ports' entry points, which keeps each crate's code (and its
/// Rust-to-Rust slot entries, spec 016) in the link, and does [`install`].
pub fn set_up() {
    install();
    std::hint::black_box(interpreter_entry_points());
    std::hint::black_box(compacted_region_entry_points());
    std::hint::black_box(lean_entry_points());
    std::hint::black_box(kernel_entry_points());
}

/// What the ports ask of a process: the interpreter for `init!` constants (spec 002 FR5), which Lean's initializers ask
/// for, the IR engine's setup (spec 004 FR36: the environment factory's), the kernel's heartbeat reset (spec 014 FR40).
/// Installs only, no thread: a process running sessions (a lake worker, spec 044) calls it once for all its runs. It's all that a
/// program does which slean's library is linked into: that has what it uses (spec 035 FR51).
pub fn install() {
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    slean_ir_capi::install();
    slean_lean::install();
    slean_reuse::install();
    slean_kernel_lean::install();
    lcnf_dump::install();
}

/// The C entry points of the IR interpreter that `slean` links: slean-ir-capi's, in place of Lean's
/// `ir_interpreter.cpp`. A reference from code the binary runs keeps them in the link.
fn interpreter_entry_points() -> [*const (); 15] {
    slean_ir_capi::entry_points()
}

/// `lean_compacted_region_read`, `_save` and `_free`: slean-olean-abi's, in place of Lean's
/// `src/library/compact.cpp` (olean track). A reference from code the binary runs keeps them in the
/// link.
fn compacted_region_entry_points() -> [*const (); 3] {
    slean_olean_abi::externs::entry_points()
}

/// The ports of Lean's own Lean code (slean-lean, spec 002 FR32): its exported symbols and slot
/// entries, once. A reference from code the binary runs keeps them in the link.
fn lean_entry_points() -> Vec<*const ()> {
    slean_lean::entry_points()
}

/// The kernel track's ports: the kernel the elaborator calls (slean-kernel-lean: `lean_add_decl`,
/// `lean_elab_add_decl`, `lean_kernel_whnf`, ... in place of Lean's C++ kernel) and the ported
/// modules of `grind` (slean-grind; its tactic front end is slean-tactic-meta's grind_elab); with them the
/// `Std` code perf-sat replaces for `bv_decide` (slean-sat-lean, spec 028). A reference from code
/// the binary runs keeps them in the link.
fn kernel_entry_points() -> Vec<*const ()> {
    let mut v = slean_kernel_lean::entry_points();
    v.extend(slean_sat_lean::entry_points());
    // The ports of `Init` and `Std` (slean-init, spec 002 FR29).
    v.extend(slean_init::entry_points());
    v
}
