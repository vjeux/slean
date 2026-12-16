//! slean's `leanchecker`: lean4 `src/LeanChecker.lean`'s executable, its driver (`main`) ported to
//! Rust (`slean_leanchecker::driver`) and run by this Rust `main` through
//! `lean_obj::lean_main::run_lean_main`, which initializes the Lean modules and runtime as Lean's
//! generated C `main` does (the module initializer, end of initialization, the task manager,
//! `lean_run_main`'s thread with Lean's stack size), and exits with `main`'s `UInt32`. The module
//! initializer is Rust too (spec 002 FR30): `LeanChecker`'s imports', in order; nothing of the
//! `LeanChecker` module's compiled code (C or `.ir`) is linked.

use slean_frontend as _;
// The library this binary runs (its driver is called only when LeanChecker is linked).
use slean_leanchecker as _;

#[cfg(feature = "coverage")]
use slean_coverage as _;

#[cfg(slean_leanchecker_linked)]
mod linked {
    use lean_obj::{Obj, Value};

    lean_obj::import! {
        /// `initialize_Init builtin` (`LeanChecker.lean` is no `module`: it imports `Init`).
        fn initialize_init(builtin: u8) -> Obj = "initialize_Init";
        /// `initialize_Lean_CoreM builtin`.
        fn initialize_lean_core_m(builtin: u8) -> Obj = "initialize_Lean_CoreM";
        /// `initialize_Lean_Replay builtin`.
        fn initialize_lean_replay(builtin: u8) -> Obj = "initialize_Lean_Replay";
        /// `initialize_Lake_Load_Manifest builtin`.
        fn initialize_lake_load_manifest(builtin: u8) -> Obj = "initialize_Lake_Load_Manifest";
    }

    slean_version::if_ge_4_35! {
        lean_obj::import! {
            /// `initialize_LeanExport_Parse builtin` (imported from v4.35).
            fn initialize_leanexport_parse(builtin: u8) -> Obj = "initialize_LeanExport_Parse";
        }
    }

    /// `initialize_LeanChecker builtin` as Lean's compiler generates it (lean4
    /// `src/LeanChecker.lean`): `lean_initialize()` first (the runtime and the whole of `Init`, `Std`
    /// and `Lean`, whose builtin delaborators print a declaration's type), then `Init`, `Lean.CoreM`,
    /// `Lean.Replay`, `Lake.Load.Manifest` and, from v4.35, `LeanExport.Parse`; its own declarations
    /// are the Rust driver's.
    fn initialize(builtin: u8) -> Obj {
        lean_obj::lean_main::lean_initialize(false);
        slean_version::if_else_ge_4_35!({
            lean_obj::lean_main::initialize_imports(
                builtin,
                &[
                    initialize_init,
                    initialize_lean_core_m,
                    initialize_lean_replay,
                    initialize_lake_load_manifest,
                    initialize_leanexport_parse,
                ],
            )
        } else {
            lean_obj::lean_main::initialize_imports(
                builtin,
                &[
                    initialize_init,
                    initialize_lean_core_m,
                    initialize_lean_replay,
                    initialize_lake_load_manifest,
                ],
            )
        })
    }

    /// `main args`: the ported driver; its `UInt32` is the process's exit code.
    fn main(args: Obj) -> Result<Obj, Obj> {
        slean_leanchecker::driver::main(lean_types::List::from_obj(args))
            .map(|code| Obj::boxed(code as usize))
            .map_err(Value::into_obj)
    }

    pub fn run() -> i32 {
        std::hint::black_box(slean_frontend::interpreter_entry_points());
        std::hint::black_box(slean_frontend::meta_entry_points());
        std::hint::black_box(slean_frontend::kernel_entry_points());
        std::hint::black_box(slean_frontend::parser_entry_points());
        std::hint::black_box(slean_frontend::tactic_entry_points());
        std::hint::black_box(slean_frontend::meta_match_entry_points());
        std::hint::black_box(slean_frontend::simp_entry_points());
        std::hint::black_box(slean_frontend::compiler_entry_points());
        std::hint::black_box(slean_frontend::elab_decl_entry_points());
        std::hint::black_box(slean_lake::entry_points());
        std::hint::black_box(slean_leanexport::entry_points());
        lean_obj::lean_main::run_lean_main(initialize, main)
    }
}

#[cfg(slean_leanchecker_linked)]
use linked::run;

#[cfg(not(slean_leanchecker_linked))]
fn run() -> i32 {
    eprintln!("leanchecker: built without LeanChecker (build it with `cargo xtask slean`)");
    1
}

/// `leanchecker`'s `main`: the multi-call `lean` runs it when started as `leanchecker` (spec 004
/// FR26).
pub fn main() -> ! {
    slean_panic::install_hook();
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    std::process::exit(run());
}
