//! The `slean` binary's frontend: Lean's command line ([`lean_main_with`]), the functions Lean
//! implements in C++ ported to Rust under their C symbols ([`cpp`]), and the `leanchecker` and
//! `leanir` drivers. Lean's own Lean code (its frontend, standard library and Lake) runs as its Rust
//! ports (slean-lean, slean-init, slean-lake, ...) on slean's runtime, kernel, IR engine and
//! database: no generated C, no C++ and no compiled Lean code is linked (spec 002 FR28-FR30).
//! `EXTERNS.md` lists the C and C++ functions Lean's code relies on and the track that implements
//! each.

pub mod cpp;
pub mod leanchecker;
pub mod leanir;

// The unit-test binary links the CaDiCaL bindings' C entries (see the dev-dependency).
#[cfg(test)]
use slean_cadical as _;

use std::ffi::{CString, OsString, c_char, c_int};

/// Whether this build links Lean's frontend (`SLEAN_INTERNAL_LINK_ARGS` at build time).
pub const LINKED: bool = cfg!(slean_linked);

#[cfg(slean_linked)]
unsafe extern "C" {
    /// Lean's command-line driver (`src/util/shell.cpp`, ported in slean-rt-core): initialization,
    /// option parsing through `Lean.Shell`, then `lean_shell_main` on a thread with Lean's stack
    /// size.
    fn lean_main(argc: c_int, argv: *mut *mut c_char) -> c_int;
}

/// Runs Lean's command line on `args` (including the program name) and returns its exit code,
/// exactly like the release's `lean` executable. `None` when the frontend is not linked.
pub fn lean_main_with(args: &[OsString]) -> Option<i32> {
    let cargs: Vec<CString> = args
        .iter()
        .map(|a| {
            #[cfg(unix)]
            {
                use std::os::unix::ffi::OsStrExt;
                CString::new(a.as_bytes()).expect("command-line argument contains a NUL byte")
            }
            #[cfg(not(unix))]
            {
                CString::new(a.to_string_lossy().as_bytes())
                    .expect("command-line argument contains a NUL byte")
            }
        })
        .collect();
    let mut argv: Vec<*mut c_char> = cargs.iter().map(|a| a.as_ptr().cast_mut()).collect();
    argv.push(std::ptr::null_mut());
    let argc = c_int::try_from(cargs.len()).expect("too many arguments");
    run(argc, argv.as_mut_ptr())
}

#[cfg(slean_linked)]
fn run(argc: c_int, argv: *mut *mut c_char) -> Option<i32> {
    std::hint::black_box(interpreter_entry_points());
    std::hint::black_box(compacted_region_entry_points());
    std::hint::black_box(import_image_entry_points());
    std::hint::black_box(lean_entry_points());
    std::hint::black_box(kernel_entry_points());
    // The shell's thread catches what Lean's C++ throws (an LLVM binding's `unreachable_reached`).
    slean_rt::object::set_shell_catches();
    // SAFETY: `argv` holds `argc` valid NUL-terminated strings followed by a null pointer and
    // outlives the call, as `main`'s arguments would.
    let code = unsafe { lean_main(argc, argv) };
    // spec 027 FR7: the library-search indexes the run saves in the background are written before
    // the process exits (the caller exits without finalizing the task manager).
    slean_lean::meta::exact_index::finish_saves();
    Some(code)
}

#[cfg(not(slean_linked))]
fn run(_argc: c_int, _argv: *mut *mut c_char) -> Option<i32> {
    None
}

/// The C entry points of the IR interpreter that `slean` links: slean-ir-capi's, in place of Lean's
/// `ir_interpreter.cpp`. A reference from code the binary runs keeps them in the link; every path
/// that runs Lean code calls this first, so it also installs what slean-ir asks of them (spec 004
/// FR36: the environment factory's setup, the executable's symbol lookups).
pub fn interpreter_entry_points() -> [*const (); 7] {
    slean_ir_capi::install();
    slean_ir_capi::entry_points()
}

/// `lean_compacted_region_read`, `_save` and `_free`: slean-olean-abi's, in place of Lean's
/// `src/library/compact.cpp` (olean track). A reference from code the binary runs keeps them in the
/// link.
pub fn compacted_region_entry_points() -> [*const (); 3] {
    slean_olean_abi::externs::entry_points()
}

/// `slean_import_image_load` and `_save`: slean-image's heap image cache (runtime track, R3), in
/// place of the C defaults of lean-patches/0040. A reference from code the binary runs keeps them
/// in the link.
pub fn import_image_entry_points() -> [*const (); 2] {
    slean_image::entry_points()
}

/// The ports of Lean's own Lean code (slean-lean, spec 002 FR32): its exported symbols and slot
/// entries, once. A reference from code the binary runs keeps them in the link.
pub fn lean_entry_points() -> Vec<*const ()> {
    slean_lean::entry_points()
}

/// The kernel track's ports: the kernel the elaborator calls (slean-kernel-lean: `lean_add_decl`,
/// `lean_elab_add_decl`, `lean_kernel_whnf`, ... in place of Lean's C++ kernel) and the ported
/// modules of `grind` (slean-grind; its tactic front end is slean-tactic-meta's grind_elab); with them the
/// `Std` code perf-sat replaces for `bv_decide` (slean-sat-lean, spec 028). A reference from code
/// the binary runs keeps them in the link.
pub fn kernel_entry_points() -> Vec<*const ()> {
    let mut v = slean_kernel_lean::entry_points();
    v.extend(slean_sat_lean::entry_points());
    // The ports of `Init` and `Std` (slean-init, spec 002 FR29).
    v.extend(slean_init::entry_points());
    v
}
