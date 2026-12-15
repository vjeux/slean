//! Lean's own frontend, standard library and Lake (Lean code, compiled by Lean's
//! compiler) running on slean's runtime, kernel, IR engine and database, with the
//! functions Lean implements in C++ reimplemented in Rust.
//!
//! Today the frontend is Lean v4.36.0's generated C (compiled by `cargo xtask stdlib`) linked
//! with Lean's own C++ runtime, kernel and library; `EXTERNS.md` lists every C/C++ function
//! it relies on and which track replaces it.

pub mod cpp;

use std::ffi::{CString, OsString, c_char, c_int};

/// Whether this build links Lean's frontend (`SLEAN_INTERNAL_LINK_ARGS` at build time).
pub const LINKED: bool = cfg!(slean_linked);

#[cfg(slean_linked)]
unsafe extern "C" {
    /// Lean's command-line driver (`src/util/shell.cpp`): initialization, option parsing through
    /// `Lean.Shell`, then `lean_shell_main` on a thread with Lean's stack size.
    fn lean_main(argc: c_int, argv: *mut *mut c_char) -> c_int;
}

/// Runs Lean's command line on `args` (including the program name) and returns its exit code,
/// exactly like Lean v4.36.0's `lean` executable. `None` when the frontend is not linked.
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
    std::hint::black_box(slean_olean_abi::lean::entry_points());
    std::hint::black_box(import_image_entry_points());
    std::hint::black_box(meta_entry_points());
    std::hint::black_box(kernel_entry_points());
    std::hint::black_box(legacy_entry_points());
    std::hint::black_box(do_entry_points());
    std::hint::black_box(parser_entry_points());
    std::hint::black_box(tactic_entry_points());
    std::hint::black_box(meta_match_entry_points());
    std::hint::black_box(simp_entry_points());
    std::hint::black_box(compiler_entry_points());
    std::hint::black_box(server_entry_points());
    std::hint::black_box(elab_decl_entry_points());
    // The shell's thread catches what Lean's C++ throws (an LLVM binding's `unreachable_reached`).
    slean_rt::object::set_shell_catches();
    // SAFETY: `argv` holds `argc` valid NUL-terminated strings followed by a null pointer and
    // outlives the call, as `main`'s arguments would.
    let code = unsafe { lean_main(argc, argv) };
    // spec 027 FR7: the library-search indexes the run saves in the background are written before
    // the process exits (the caller exits without finalizing the task manager).
    slean_meta::exact_index::finish_saves();
    Some(code)
}

#[cfg(not(slean_linked))]
fn run(_argc: c_int, _argv: *mut *mut c_char) -> Option<i32> {
    None
}

/// The C entry points of the IR interpreter that `slean` links: slean-ir's, in place of Lean's
/// `ir_interpreter.cpp`. A reference from code the binary runs keeps them in the link.
pub fn interpreter_entry_points() -> [*const (); 6] {
    slean_ir::capi::entry_points()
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

/// The elaborator core's ports (slean-meta): function hooks of lean-patches/0050-meta-* and
/// ported `Lean.Meta` modules. A reference from code the binary runs keeps them in the link.
pub fn meta_entry_points() -> Vec<*const ()> {
    slean_meta::entry_points()
}

/// The runtime track's ports of the parser and pretty printer (slean-parser: `Lean.Parser.*`;
/// slean-grammar: the built-in grammars generated from their definitions; slean-linter: `Lean.Linter.*`; slean-pp:
/// `Lean.PrettyPrinter.*`) and the docstring track's (slean-doc: `Lean.Elab.DocString.*`,
/// `Lean.DocString.*`), which `lake` links too. A reference from code the binary runs keeps
/// them in the link.
pub fn parser_entry_points() -> Vec<*const ()> {
    let mut v = slean_parser::entry_points();
    v.extend(slean_grammar::exports::entry_points());
    v.extend(slean_pp::exports::entry_points());
    v.extend(slean_pp::selftest::probes());
    v.extend(slean_linter::exports::entry_points());
    v.extend(slean_doc::exports::entry_points());
    v
}

/// The tactics track's ports (slean-tactic: `Lean.Elab.Tactic.*`, `Lean.Meta.Tactic.*`, deriving
/// handlers; slean-tactic-meta: functional induction, `cbv`, `try?`; slean-tactic-do:
/// `Lean.Elab.Tactic.Do.*`, `Lean.Elab.Tactic.VCGen.*`), which `lake` links too. A reference from
/// code the binary runs keeps them in the link.
pub fn tactic_entry_points() -> Vec<*const ()> {
    let mut v = slean_tactic::entry_points();
    v.extend(slean_tactic_meta::entry_points());
    v.extend(slean_tactic_do::entry_points());
    v
}

/// The match compiler's ports (slean-meta-match: `Lean.Meta.Match.*`, `Lean.Meta.Constructions.*`,
/// `Lean.Meta.IndPredBelow`, `Lean.Meta.SizeOf`), which `lake` links too. A reference from code
/// the binary runs keeps them in the link.
pub fn meta_match_entry_points() -> Vec<*const ()> {
    slean_meta_match::entry_points()
}

/// The elaborator core's port of `simp` (slean-simp: `Lean.Meta.Tactic.Simp.*`), which `lake`
/// links too. A reference from code the binary runs keeps it in the link.
pub fn simp_entry_points() -> Vec<*const ()> {
    slean_simp::entry_points()
}

/// The ports of the compiler, generated from each crate's `ports.txt`: the IR track's LCNF passes
/// (slean-compiler) and the compiler-ir track's backend (slean-compiler-ir: `Lean.Compiler.IR`,
/// the impure-phase passes, C emission, the compiler's attributes), which `lake` links too. A
/// reference from code the binary runs keeps them in the link.
pub fn compiler_entry_points() -> Vec<*const ()> {
    let mut v = slean_compiler::exports::entry_points();
    v.extend(slean_compiler_ir::exports::entry_points());
    v
}

/// The server track's ports of the language server (slean-server: `Lean.Server.*`, `Lean.Widget.*`,
/// generated from its `ports.txt`). A reference from code the binary runs keeps them in the link.
pub fn server_entry_points() -> Vec<*const ()> {
    slean_server::entry_points()
}

/// The elab-decl track's ports of the declaration elaborators (slean-elab-decl:
/// `Lean.Elab.Structure`, `Inductive`, `MutualInductive`, `ComputedFields`, `PatternVar`), which
/// `lake` links too. A reference from code the binary runs keeps them in the link.
pub fn elab_decl_entry_points() -> Vec<*const ()> {
    slean_elab_decl::entry_points()
}

/// The kernel track's ports: the kernel the elaborator calls (slean-kernel-lean: `lean_add_decl`,
/// `lean_elab_add_decl`, `lean_kernel_whnf`, ... in place of Lean's C++ kernel) and the ported
/// modules of `grind` (slean-grind, and slean-grind-elab: its tactic front end); with them the
/// `Std` code perf-sat replaces for `bv_decide` (slean-sat-lean, spec 028). A reference from code
/// the binary runs keeps them in the link.
pub fn kernel_entry_points() -> Vec<*const ()> {
    let mut v = slean_kernel_lean::entry_points();
    v.extend(slean_grind::entry_points());
    v.extend(slean_grind_elab::entry_points());
    v.extend(slean_sym::entry_points());
    v.extend(slean_sat_lean::entry_points());
    // The ports of `Init` and `Std` (slean-init, spec 002 FR29).
    v.extend(slean_init::entry_points());
    v
}

/// The elab-do track's ports of the `do` elaborator (slean-elab-do: `Lean.Elab.Do.*`,
/// `Lean.Elab.BuiltinDo.*`). A reference from code the binary runs keeps them in the link.
pub fn do_entry_points() -> Vec<*const ()> {
    slean_elab_do::entry_points()
}

/// The first attempt's module ports (slean-elab's `legacy`) and slean-core's, referenced so
/// the linker keeps them.
pub fn legacy_entry_points() -> Vec<*const ()> {
    let mut v = slean_elab::entry_points();
    v.extend(slean_core::entry_points());
    v
}
