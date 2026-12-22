//! Startup code (spec 002 FR24): the `builtin_initialize … : SolverExtension σ ←
//! registerSolverExtension (return {})` initFns of Lean v4.33.1's
//! `src/Lean/Meta/Tactic/Grind/Arith/{CommRing,Cutsat,Linear}/Types.lean` (`ringExt`, `cutsatExt`,
//! `linearExt`).
//! Each `mkInitial` is a pap of its module's `initFn._lam_0` (`fun s => pure s`, ported with its
//! entry) over the state's `{}`, as the compiled closed term is (spec 002 FR26).

use lean_obj::{Obj, Value};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::meta::tactic::grind::types::SolverExtension;

/// `fun s => pure s` (each module's `initFn._lam_0`, applied to the state's `{}`): `EST.Out.ok s`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Types.0.Lean.Meta.Grind.Arith.Linear.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Arith.Linear.Types.874591972._hygCtx._hyg.2",
    world,
    boxed
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Types.0.Lean.Meta.Grind.Arith.Cutsat.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Types.1820690160._hygCtx._hyg.2",
    world,
    boxed
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Types.0.Lean.Meta.Grind.Arith.CommRing.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Arith.CommRing.Types.2273073757._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn mk_initial_lam(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

lean_obj::import! {
    pap fn comm_ring_mk_initial(s: Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2____boxed" / 2;
    pap fn cutsat_mk_initial(s: Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types_0__Lean_Meta_Grind_Arith_Cutsat_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types_1820690160____hygCtx___hyg_2____boxed" / 2;
    pap fn linear_mk_initial(s: Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Types_0__Lean_Meta_Grind_Arith_Linear_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_Linear_Types_874591972____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize ringExt : SolverExtension State ← registerSolverExtension (return {})`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.Types.0.Lean.Meta.Grind.Arith.CommRing.initFn._@.Lean.Meta.Tactic.Grind.Arith.CommRing.Types.2273073757._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ring_ext() -> Result<SolverExtension<Obj>, IoError> {
    let s = ::lean_types::lean::meta::tactic::grind::arith::comm_ring::types::lean_meta_grind_arith_comm_ring_inst_inhabited_state_default::<crate::data::derive_rt::Rt>();
    crate::grind::types_solvers::register_builtin_solver_extension(
        comm_ring_mk_initial(s.into_obj()).into_obj(),
    )
}

/// `builtin_initialize cutsatExt : SolverExtension State ← registerSolverExtension (return {})`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Types.0.Lean.Meta.Grind.Arith.Cutsat.initFn._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Types.1820690160._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cutsat_ext() -> Result<SolverExtension<Obj>, IoError> {
    let s = ::lean_types::lean::meta::tactic::grind::arith::cutsat::types::lean_meta_grind_arith_cutsat_inst_inhabited_state_default::<crate::data::derive_rt::Rt>();
    crate::grind::types_solvers::register_builtin_solver_extension(
        cutsat_mk_initial(s.into_obj()).into_obj(),
    )
}

/// `builtin_initialize linearExt : SolverExtension State ← registerSolverExtension (return {})`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Types.0.Lean.Meta.Grind.Arith.Linear.initFn._@.Lean.Meta.Tactic.Grind.Arith.Linear.Types.874591972._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_linear_ext() -> Result<SolverExtension<Obj>, IoError> {
    let s = ::lean_types::lean::meta::tactic::grind::arith::linear::types::lean_meta_grind_arith_linear_inst_inhabited_state_default::<crate::data::derive_rt::Rt>();
    crate::grind::types_solvers::register_builtin_solver_extension(
        linear_mk_initial(s.into_obj()).into_obj(),
    )
}
