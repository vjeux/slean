//! `leanir`: Lean v4.37.0's code generator as a separate process (`src/LeanIR.lean`), with its
//! `main` in Rust (the port in [`leanir`]) on slean's runtime and Lean library. `lake` runs it
//! to compile a module's IR and C code when `compiler.inLeanIR` builds are on.
#![forbid(unsafe_code)]
// Without Lean's library linked, `main` only says so and the port is unused.
#![cfg_attr(not(slean_linked), allow(dead_code))]

mod compile;
mod exts;
mod import;
mod leanir;

// slean's runtime, interpreter and ports, which the compilation runs on, come with the frontend
// crate.

/// With slean-rt as the runtime, Rust allocations go to its heap (as `slean`'s and `lake`'s).

#[cfg(slean_linked)]
mod linked {
    use lean_obj::Obj;

    lean_obj::import! {
        fn init_init(b: u8) -> Obj = "runtime_initialize_Init";
        fn init_core_m(b: u8) -> Obj = "runtime_initialize_Lean_CoreM";
        fn init_for_each_expr(b: u8) -> Obj = "runtime_initialize_Lean_Util_ForEachExpr";
        fn init_path(b: u8) -> Obj = "runtime_initialize_Lean_Util_Path";
        fn init_environment(b: u8) -> Obj = "runtime_initialize_Lean_Environment";
        fn init_compiler_options(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_Options";
        fn init_ir_compiler_m(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_IR_CompilerM";
        fn init_mod_pkg_ext(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_ModPkgExt";
        fn init_csimp_attr(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_CSimpAttr";
        fn init_emit_c(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_LCNF_EmitC";
        fn init_language_lean(b: u8) -> Obj = "runtime_initialize_Lean_Language_Lean";
        fn init_phase_ext(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_LCNF_PhaseExt";
        fn init_lcnf_main(b: u8) -> Obj = "runtime_initialize_Lean_Compiler_LCNF_Main";
        fn init_expr_def_eq(b: u8) -> Obj = "runtime_initialize_Lean_Meta_ExprDefEq";
        fn init_level_def_eq(b: u8) -> Obj = "runtime_initialize_Lean_Meta_LevelDefEq";
        fn init_match_eqs(b: u8) -> Obj = "runtime_initialize_Lean_Meta_Match_MatchEqs";
        fn init_structural_eqns(b: u8) -> Obj = "runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns";
        fn init_parser(b: u8) -> Obj = "runtime_initialize_Lean_Parser";
    }

    /// `runtime_initialize_LeanIR builtin`: the runtime, then the runtime phase of each module
    /// `LeanIR` imports, in its import order, stopping at the first error.
    pub fn init(builtin: u8) -> Obj {
        // Lean's `leanir` links `init_minimal_shim.c`, so its `lean_initialize()` is the minimal one:
        // of `Lean`, only what the runtime calls into, the rest initialized by `LeanIR`'s imports below,
        // so the environment extensions register in their order.
        lean_obj::lean_main::lean_initialize(true);
        let inits: [fn(u8) -> Obj; 18] = [
            init_init,
            init_core_m,
            init_for_each_expr,
            init_path,
            init_environment,
            init_compiler_options,
            init_ir_compiler_m,
            init_mod_pkg_ext,
            init_csimp_attr,
            init_emit_c,
            init_language_lean,
            init_phase_ext,
            init_lcnf_main,
            init_expr_def_eq,
            init_level_def_eq,
            init_match_eqs,
            init_structural_eqns,
            init_parser,
        ];
        for f in inits {
            let r = f(builtin);
            if lean_obj::closure::decode_est_out(r.clone()).is_err() {
                return r;
            }
        }
        lean_obj::closure::est_out(Ok(Obj::boxed(0)))
    }

    pub fn run() -> i32 {
        // Keep the Rust ports the Lean library linked here calls in the link (as `lake` does).
        std::hint::black_box(crate::interpreter_entry_points());
        std::hint::black_box(crate::lean_entry_points());
        std::hint::black_box(crate::kernel_entry_points());
        lean_obj::lean_main::run_lean_main(init, crate::leanir::leanir::main)
    }
}

/// `leanir`'s `main`: this package's executable runs it, and so does the multi-call `lean`
/// started as `leanir` (spec 004 FR26).
#[cfg(slean_linked)]
pub fn main() -> ! {
    slean_base::panic::install_hook();
<<<<<<< branch
    // The oracle's convention (as `slean`'s and `lake`'s): with `SLEAN_INTERNAL_TRACE` naming a file, every
    // invocation appends its arguments to it.
    if let Some(trace) = std::env::var_os("SLEAN_INTERNAL_TRACE")
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(trace)
    {
        use std::io::Write;
        let line: Vec<String> = std::env::args_os()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let _ = writeln!(f, "{}", line.join(" "));
    }
||||||| base
    // `init!` steps compute some constants with the interpreter (spec 002 FR5); registered before
    // any of Lean's initializers runs.
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    // The oracle's convention (as `slean`'s and `lake`'s): with `SLEAN_INTERNAL_TRACE` naming a file, every
    // invocation appends its arguments to it.
    if let Some(trace) = std::env::var_os("SLEAN_INTERNAL_TRACE")
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(trace)
    {
        use std::io::Write;
        let line: Vec<String> = std::env::args_os()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let _ = writeln!(f, "{}", line.join(" "));
    }
=======
    // `init!` steps compute some constants with the interpreter (spec 002 FR5); registered before
    // any of Lean's initializers runs.
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
>>>>>>> main
    std::process::exit(linked::run());
}

/// `leanir`'s `main` without Lean's library: it only says so.
#[cfg(not(slean_linked))]
pub fn main() -> ! {
    eprintln!("leanir: built without Lean's library (build it with `cargo xtask slean`)");
    std::process::exit(1);
}
