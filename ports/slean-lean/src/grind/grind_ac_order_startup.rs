//! Startup code of `Lean.Meta.Tactic.Grind.AC`, `Lean.Meta.Tactic.Grind.Order` and
//! `Lean.Meta.Tactic.Grind.Order.Types` (`src/Lean/Meta/Tactic/Grind/{AC,Order,Order/Types}.lean`):
//! their `registerTraceClass` blocks, `acExt.setMethods`/`orderExt.setMethods` and `orderExt`'s
//! registration, as `initFn`s (spec 002 FR24), the default handlers' lambdas exported entries
//! (FR26). Ported by kernel perf (the all-Rust finish line's init steps of the modules part 1
//! swapped whole).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "AC"];
    namespace ["Lean", "Meta", "Grind", "AC"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.3214356224._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ac = 3214356224: "grind.ac", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.728928005._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ac_assert = 728928005: "grind.ac.assert", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.2063561435._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ac_internalize = 2063561435: "grind.ac.internalize", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.3749149120._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_ac_basis = 3749149120: "grind.ac.basis", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.1142390893._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ac_op = 1142390893: "grind.debug.ac.op", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.4001898889._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ac_simp = 4001898889: "grind.debug.ac.simp", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.3362372890._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ac_check = 3362372890: "grind.debug.ac.check", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.1839863265._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ac_queue = 1839863265: "grind.debug.ac.queue", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.3823406372._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ac_superpose = 3823406372: "grind.debug.ac.superpose", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.1601100932._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_ac_eq = 1601100932: "grind.debug.ac.eq", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Grind", "Order"];
    namespace ["Lean", "Meta", "Grind", "Order"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.3007973156._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_order = 3007973156: "grind.order", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.344686027._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_order_assert = 344686027: "grind.order.assert", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.563761110._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_order_internalize = 563761110: "grind.order.internalize", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.413082279._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_order_internalize_term = 413082279: "grind.order.internalize.term", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.907713757._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_order = 907713757: "grind.debug.order", false;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.3999496204._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_order_add_edge = 3999496204: "grind.debug.order.add_edge", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.3855794043._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_order_propagate = 3855794043: "grind.debug.order.propagate", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.185970682._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_order_check_eq_true = 185970682: "grind.debug.order.check_eq_true", true;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.673264261._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_grind_debug_order_check_eq_false = 673264261: "grind.debug.order.check_eq_false", true;
}

lean_obj::import! {
    pap fn ac_internalize() -> Closure = "l_Lean_Meta_Grind_AC_internalize___boxed" / 13;
    pap fn ac_new_eq() -> Closure = "l_Lean_Meta_Grind_AC_processNewEq___boxed" / 13;
    pap fn ac_new_diseq() -> Closure = "l_Lean_Meta_Grind_AC_processNewDiseq___boxed" / 13;
    /// `AC`'s default `mbtc`, `fun _ => return b` (`initFn._lam_0`, over `false`).
    pap fn ac_mbtc_default(b: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_AC_0__Lean_Meta_Grind_AC_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_AC_3475356978____hygCtx___hyg_2____boxed" / 12;
    pap fn ac_action() -> Closure = "l_Lean_Meta_Grind_Action_ac___boxed" / 13;
    pap fn ac_check() -> Closure = "l_Lean_Meta_Grind_AC_check_x27___boxed" / 11;
    pap fn ac_check_inv() -> Closure = "l_Lean_Meta_Grind_AC_checkInvariants___boxed" / 11;

    pap fn order_internalize() -> Closure = "l_Lean_Meta_Grind_Order_internalize___boxed" / 13;
    pap fn order_new_eq() -> Closure = "l_Lean_Meta_Grind_Order_processNewEq___boxed" / 13;
    /// `Order`'s default `newDiseq`, `fun _ _ => return ()` (`initFn._lam_0`).
    pap fn order_new_diseq_default() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Order_0__Lean_Meta_Grind_Order_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Order_2371102220____hygCtx___hyg_2____boxed" / 13;
    /// `Order`'s default `action`, running its continuation (`initFn._lam_1`).
    pap fn order_action_default() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Order_0__Lean_Meta_Grind_Order_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Order_2371102220____hygCtx___hyg_2____boxed" / 13;
    /// `Order`'s default `mbtc` and `check`, `fun _ => return b` (`initFn._lam_2`, over `false`).
    pap fn order_return_bool(b: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Order_0__Lean_Meta_Grind_Order_initFn___lam__2_00___x40_Lean_Meta_Tactic_Grind_Order_2371102220____hygCtx___hyg_2____boxed" / 12;
    /// `Order`'s default `checkInv`, `fun _ => return u` (`initFn._lam_3`, over `()`).
    pap fn order_return_unit(u: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Order_0__Lean_Meta_Grind_Order_initFn___lam__3_00___x40_Lean_Meta_Tactic_Grind_Order_2371102220____hygCtx___hyg_2____boxed" / 12;

    /// `return s` as an `IO` action (`Order.Types`' `initFn._lam_0`, over the initial state).
    pap fn order_initial_pap(s: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Order_Types_0__Lean_Meta_Grind_Order_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Order_Types_4206127938____hygCtx___hyg_2____boxed" / 2;
}

type IoResult = Result<Obj, lean_types::init::system::io_error::Error>;

fn ext_of(e: &Obj) -> &lean_types::lean::meta::tactic::grind::types::SolverExtension<Obj> {
    lean_types::lean::meta::tactic::grind::types::SolverExtension::<Obj>::cast_ref(e)
}

/// `builtin_initialize acExt.setMethods (internalize := AC.internalize) (newEq :=
/// AC.processNewEq) (newDiseq := AC.processNewDiseq) (action := Action.ac) (check := AC.check')
/// (checkInv := AC.checkInvariants)`: its `initFn` (`mbtc` the default).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._@.Lean.Meta.Tactic.Grind.AC.3475356978._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_ac_set_methods() -> IoResult {
    crate::grind::types_solvers::solver_extension_set_methods(
        ext_of(
            crate::lean_globals::lean::meta::tactic::grind::ac::types::AC_EXT
                .get()
                .as_obj(),
        ),
        ac_internalize().into_obj(),
        ac_new_eq().into_obj(),
        ac_new_diseq().into_obj(),
        ac_mbtc_default(Obj::boxed(0)).into_obj(),
        ac_action().into_obj(),
        ac_check().into_obj(),
        ac_check_inv().into_obj(),
    )
    .map(|()| Obj::boxed(0))
}

/// `builtin_initialize orderExt.setMethods (internalize := Order.internalize) (newEq :=
/// Order.processNewEq)`: its `initFn`, the other handlers `setMethods`' defaults.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.2371102220._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_order_set_methods() -> IoResult {
    let ret_false = order_return_bool(Obj::boxed(0)).into_obj();
    crate::grind::types_solvers::solver_extension_set_methods(
        ext_of(
            crate::lean_globals::lean::meta::tactic::grind::order::types::ORDER_EXT
                .get()
                .as_obj(),
        ),
        order_internalize().into_obj(),
        order_new_eq().into_obj(),
        order_new_diseq_default().into_obj(),
        ret_false.clone(),
        order_action_default().into_obj(),
        ret_false,
        order_return_unit(Obj::boxed(0)).into_obj(),
    )
    .map(|()| Obj::boxed(0))
}

/// `builtin_initialize orderExt : SolverExtension State ← registerSolverExtension (return {})`
/// (`Order.Types`): its `initFn`, `{}` the derived default (the compiled code shares its closed
/// term).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Types.0.Lean.Meta.Grind.Order.initFn._@.Lean.Meta.Tactic.Grind.Order.Types.4206127938._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_order_ext() -> IoResult {
    let initial = ::lean_types::lean::meta::tactic::grind::order::types::lean_meta_grind_order_inst_inhabited_state_default::<crate::data::derive_rt::Rt>();
    crate::grind::types_solvers::register_builtin_solver_extension(
        order_initial_pap(initial.into_obj()).into_obj(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `return s` (`Order.Types`' `initFn._lam_0`, over the initial state).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.Types.0.Lean.Meta.Grind.Order.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Order.Types.4206127938._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn order_types_lam_0(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

/// `fun _ => return b` (`AC`'s `initFn._lam_0`, `Order`'s `_lam_2`, over `b`): `EST.Out.ok b`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.0.Lean.Meta.Grind.AC.initFn._lam_0._@.Lean.Meta.Tactic.Grind.AC.3475356978._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn return_bool_lam(
    b: u8,
    _x_2: &Obj,
    _x_3: &Obj,
    _x_4: &Obj,
    _x_5: &Obj,
    _x_6: &Obj,
    _x_7: &Obj,
    _x_8: &Obj,
    _x_9: &Obj,
    _x_10: &Obj,
    _x_11: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(Obj::boxed(usize::from(b))))
}

/// `Order`'s `initFn._lam_2`: as [`return_bool_lam`].
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._lam_2._@.Lean.Meta.Tactic.Grind.Order.2371102220._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn order_lam_2(
    b: u8,
    x_2: &Obj,
    x_3: &Obj,
    x_4: &Obj,
    x_5: &Obj,
    x_6: &Obj,
    x_7: &Obj,
    x_8: &Obj,
    x_9: &Obj,
    x_10: &Obj,
    x_11: &Obj,
) -> Obj {
    return_bool_lam(b, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11)
}

/// `fun _ => return u` (`Order`'s `initFn._lam_3`, over `()`): `EST.Out.ok u`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._lam_3._@.Lean.Meta.Tactic.Grind.Order.2371102220._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn order_lam_3(
    u: Obj,
    _x_2: &Obj,
    _x_3: &Obj,
    _x_4: &Obj,
    _x_5: &Obj,
    _x_6: &Obj,
    _x_7: &Obj,
    _x_8: &Obj,
    _x_9: &Obj,
    _x_10: &Obj,
    _x_11: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(u))
}

/// `fun _ _ => return ()` (`Order`'s default `newDiseq`, `initFn._lam_0`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Order.2371102220._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn order_lam_0(
    _x_1: &Obj,
    _x_2: &Obj,
    _x_3: &Obj,
    _x_4: &Obj,
    _x_5: &Obj,
    _x_6: &Obj,
    _x_7: &Obj,
    _x_8: &Obj,
    _x_9: &Obj,
    _x_10: &Obj,
    _x_11: &Obj,
    _x_12: &Obj,
) -> Obj {
    lean_obj::closure::est_out(Ok(Obj::boxed(0)))
}

/// The default `action goal k := k goal` (`Order`'s `initFn._lam_1`): `k` applied to the goal and
/// the monad's arguments (the third argument unused), the `EST.Out` its application returns.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Order.0.Lean.Meta.Grind.Order.initFn._lam_1._@.Lean.Meta.Tactic.Grind.Order.2371102220._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn order_lam_1(
    goal: Obj,
    k: Obj,
    _x_3: &Obj,
    x_4: Obj,
    x_5: Obj,
    x_6: Obj,
    x_7: Obj,
    x_8: Obj,
    x_9: Obj,
    x_10: Obj,
    x_11: Obj,
    x_12: Obj,
) -> Obj {
    Closure::from_obj(k).into_apply(vec![
        goal,
        x_4,
        x_5,
        x_6,
        x_7,
        x_8,
        x_9,
        x_10,
        x_11,
        x_12,
        Obj::boxed(0),
    ])
}
