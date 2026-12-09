//! Runtime functions of Lean v4.36.0 that slean-rt does not implement yet. Each one aborts with a
//! message naming itself, so a program that needs one fails loudly instead of misbehaving.

use crate::abi;

fn not_implemented(name: &str) -> ! {
    crate::object::raw_stderr(
        format!("INTERNAL PANIC: slean-rt does not implement `{name}` yet\n").as_bytes(),
    );
    std::process::exit(1)
}

macro_rules! stubs {
    ($($name:ident),* $(,)?) => {$(
        #[abi]
        pub extern "C-unwind" fn $name() -> ! { not_implemented(stringify!($name)) }
    )*};
}

stubs! {
    // CaDiCaL SAT solver bindings
    lean_cadical_signature, lean_cadical_solver_active, lean_cadical_solver_add, lean_cadical_solver_assume,
    lean_cadical_solver_clause, lean_cadical_solver_conclude, lean_cadical_solver_configurations,
    lean_cadical_solver_configure, lean_cadical_solver_constrain, lean_cadical_solver_constraint_failed,
    lean_cadical_solver_failed, lean_cadical_solver_fixed, lean_cadical_solver_flip, lean_cadical_solver_flippable,
    lean_cadical_solver_freeze, lean_cadical_solver_frozen, lean_cadical_solver_get, lean_cadical_solver_inconsistent,
    lean_cadical_solver_irredundant, lean_cadical_solver_is_preprocessing_option,
    lean_cadical_solver_is_valid_configuration, lean_cadical_solver_is_valid_limit,
    lean_cadical_solver_is_valid_long_option, lean_cadical_solver_is_valid_option, lean_cadical_solver_limit,
    lean_cadical_solver_lookahead, lean_cadical_solver_melt, lean_cadical_solver_new, lean_cadical_solver_optimize,
    lean_cadical_solver_phase, lean_cadical_solver_redundant, lean_cadical_solver_reset_assumptions,
    lean_cadical_solver_reset_constraint, lean_cadical_solver_resize, lean_cadical_solver_resources,
    lean_cadical_solver_set, lean_cadical_solver_set_long_option, lean_cadical_solver_simplify,
    lean_cadical_solver_solve, lean_cadical_solver_state, lean_cadical_solver_statistics, lean_cadical_solver_status,
    lean_cadical_solver_terminate, lean_cadical_solver_unphase, lean_cadical_solver_usage, lean_cadical_solver_val,
    lean_cadical_solver_vars,
}
