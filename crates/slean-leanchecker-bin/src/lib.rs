//! slean's `leanchecker`: lean4 `src/LeanChecker.lean`'s executable, its driver (`main`) ported to
//! Rust (`slean_leanchecker::driver`) and run by this Rust `main` through
//! `lean_obj::lean_main::run_lean_main`, which initializes the Lean modules and runtime as Lean's
//! generated C `main` does (`initialize_LeanChecker`, end of
//! initialization, the task manager, `lean_run_main`'s thread with Lean's stack size), and
//! exits with `main`'s `UInt32`. The compiled C of the `LeanChecker` module (`cargo xtask slean`
//! renames its C `main` `slean_leanchecker_main`) supplies the module initializer only.

#![forbid(unsafe_code)]

use slean_frontend as _;
// The library this binary runs (its driver is called only when LeanChecker is linked).
use slean_leanchecker as _;

#[cfg(feature = "coverage")]
use slean_coverage as _;

#[cfg(slean_leanchecker_linked)]
mod linked {
    use lean_obj::{Obj, Value};

    lean_obj::import! {
        /// `initialize_LeanChecker builtin`: the module initializer of `LeanChecker` (and its
        /// imports).
        fn initialize_lean_checker(builtin: u8) -> Obj = "initialize_LeanChecker";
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
        lean_obj::lean_main::run_lean_main(initialize_lean_checker, main)
    }
}

#[cfg(slean_leanchecker_linked)]
use linked::run;

#[cfg(not(slean_leanchecker_linked))]
fn run() -> i32 {
    eprintln!("leanchecker: built without LeanChecker (build it with `cargo xtask slean`)");
    1
}

/// `leanchecker`'s `main`: this package's executable runs it, and so does the multi-call `lean`
/// started as `leanchecker` (spec 004 FR26).
pub fn main() -> ! {
    slean_panic::install_hook();
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    std::process::exit(run());
}
