//! Startup code of `Lean.Meta.Tactic.Grind.AC.Types` (`src/Lean/Meta/Tactic/Grind/AC/Types.lean`):
//! `builtin_initialize acExt : SolverExtension State ← registerSolverExtension (return {})`, its
//! `mkInitial` lambda an exported entry (spec 002 FR26). Ported by kernel perf (the all-Rust
//! finish line's init steps).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

lean_obj::import! {
    /// `return s` as an `IO` action (`initFn._lam_0`, over the initial state).
    pap fn initial_pap(s: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_AC_Types_0__Lean_Meta_Grind_AC_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_AC_Types_2212383860____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize acExt : SolverExtension State ← registerSolverExtension (return {})`: its
/// `initFn`. `{}` is the state's default, the value the derived `Inhabited State` gives (the
/// compiled code shares its closed term).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Types.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.Types.2212383860._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ac_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let initial = ::lean_types::lean::meta::tactic::grind::ac::types::lean_meta_grind_ac_inst_inhabited_state_default::<crate::data::derive_rt::Rt>();
    crate::grind::types_solvers::register_builtin_solver_extension(
        initial_pap(initial.into_obj()).into_obj(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `return s` (`initFn._lam_0`, over the initial state): the `EST.Out` the compiled lambda
/// returns.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Types.0.Lean.Meta.Grind.AC.initFn._lam_0._@.Lean.Meta.Tactic.Grind.AC.Types.2212383860._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_0(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}
