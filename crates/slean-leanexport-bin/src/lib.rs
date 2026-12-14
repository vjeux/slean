//! slean's `leanexport`: lean4 `src/LeanExport.lean`'s executable, its driver (`main`) ported to
//! Rust (`slean_leanexport::driver`) and run by this Rust `main` through
//! `lean_obj::lean_main::run_lean_main`, which does what Lean's generated C `main` does
//! (`lean_initialize`, `initialize_LeanExport`, end of initialization, the task manager,
//! `lean_run_main`'s thread with Lean's stack size). The compiled C of the `LeanExport` module
//! (`cargo xtask slean` renames its C `main` `slean_leanexport_main`) supplies the module
//! initializer only.
#![forbid(unsafe_code)]

use slean_frontend as _;
// The library this binary runs (its driver is called only when LeanExport is linked).
use slean_leanexport as _;

#[cfg(feature = "coverage")]
use slean_coverage as _;

#[cfg(slean_leanexport_linked)]
slean_version::if_ge_4_35! {
    mod linked {
        use lean_obj::{Obj, Value};

        lean_obj::import! {
            /// `initialize_LeanExport builtin`: the module initializer of `LeanExport` (and its imports).
            fn initialize_lean_export(builtin: u8) -> Obj = "initialize_LeanExport";
        }

        /// The generated initializer of the program: the runtime and the `Init`, `Std` and `Lean`
        /// packages (the full `lean_initialize`, as this binary is not linked with
        /// `init_minimal_shim.c`), then `LeanExport`'s modules.
        fn init(builtin: u8) -> Obj {
            lean_obj::lean_main::lean_initialize(false);
            initialize_lean_export(builtin)
        }

        /// `main args`: the ported driver.
        fn main(args: Obj) -> Result<Obj, Obj> {
            slean_leanexport::driver::main(lean_types::List::from_obj(args)).map_err(Value::into_obj)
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
            std::hint::black_box(slean_leanexport::entry_points());
            lean_obj::lean_main::run_lean_main(init, main)
        }
    }
}

#[cfg(slean_leanexport_linked)]
fn run() -> i32 {
    // spec 036 FR4: LeanExport was added in Lean v4.35; <= v4.34 does not ship `initialize_LeanExport`.
    slean_version::if_else_ge_4_35!({
        linked::run()
    } else {
        {
            eprintln!("leanexport: not available on Lean <= v4.34");
            1
        }
    })
}

#[cfg(not(slean_leanexport_linked))]
fn run() -> i32 {
    eprintln!("leanexport: built without LeanExport (build it with `cargo xtask slean`)");
    1
}

/// `leanexport`'s `main`: this package's executable runs it, and so does the multi-call `lean`
/// started as `leanexport` (spec 004 FR26).
pub fn main() -> ! {
    slean_panic::install_hook();
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    std::process::exit(run());
}
