//! Startup code of `Lean.Meta.Tactic.Grind.Homomorphism`
//! (`src/Lean/Meta/Tactic/Grind/Homomorphism.lean`): `builtin_initialize homExt : SolverExtension
//! State ← registerSolverExtension (return {})`, its `mkInitial` lambda an exported entry (spec 002
//! FR26), and the `homExt.setMethods` block with its default handlers' lambdas. Ported by kernel
//! perf (the all-Rust finish line's init steps).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::prelude::Name;

lean_obj::import! {
    /// `return s` as an `IO` action (`initFn._lam_0`, over the initial state).
    pap fn initial_pap(s: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homomorphism_0__Lean_Meta_Grind_Homo_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Homomorphism_4000635665____hygCtx___hyg_2____boxed" / 2;
}

/// `({} : State)`: every field its default (empty caches, maps and sets; `initialized := false`),
/// as the compiled closed term builds it.
fn initial_state() -> Obj {
    use lean_types::lean::meta::discr_tree::types::DiscrTree;
    use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems, TheoremsApi as _};
    use lean_types::lean::meta::tactic::grind::homomorphism::{State, StateApi as _};
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let empty = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty()
            .into_obj()
    };
    let thms = Theorems::mk(
        DiscrTree::<Theorem>::from_obj(empty()),
        DiscrTree::<Theorem>::from_obj(empty()),
    );
    let source_types = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::from_obj(
        crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone()
            .into_obj(),
    );
    // `preds : HomoPredTheorems := {}`: the empty `NameMap`, a tree map's leaf.
    State::mk(empty(), empty(), false, thms, Obj::boxed(1), source_types).into_obj()
}

/// `builtin_initialize homExt : SolverExtension State ← registerSolverExtension (return {})`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._@.Lean.Meta.Tactic.Grind.Homomorphism.4000635665._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_hom_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    crate::grind::types_solvers::register_builtin_solver_extension(
        initial_pap(initial_state()).into_obj(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `return s` (`initFn._lam_0`, over the initial state): the `EST.Out` the compiled lambda
/// returns.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Homomorphism.4000635665._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_0(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}

lean_obj::import! {
    /// The default `action` (`initFn._lam_0` of the `setMethods` block).
    pap fn action_default_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homomorphism_0__Lean_Meta_Grind_Homo_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Homomorphism_3099954765____hygCtx___hyg_2____boxed" / 13;
    /// `fun _ => return b` (`initFn._lam_1`, over `b`): the default `mbtc` and `check`.
    pap fn return_bool_pap(b: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homomorphism_0__Lean_Meta_Grind_Homo_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Homomorphism_3099954765____hygCtx___hyg_2____boxed" / 12;
    /// `fun _ => return u` (`initFn._lam_2`, over `()`): the default `checkInv`.
    pap fn return_unit_pap(u: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homomorphism_0__Lean_Meta_Grind_Homo_initFn___lam__2_00___x40_Lean_Meta_Tactic_Grind_Homomorphism_3099954765____hygCtx___hyg_2____boxed" / 12;
    pap fn internalize_pap() -> Closure = "l_Lean_Meta_Grind_Homo_internalize___boxed" / 13;
    pap fn process_new_eq_pap() -> Closure = "l_Lean_Meta_Grind_Homo_processNewEq___boxed" / 13;
    pap fn process_new_diseq_pap() -> Closure = "l_Lean_Meta_Grind_Homo_processNewDiseq___boxed" / 13;
}

/// `builtin_initialize homExt.setMethods (internalize := Homo.internalize) (newEq :=
/// Homo.processNewEq) (newDiseq := Homo.processNewDiseq)`: its `initFn`, the other handlers
/// `setMethods`' defaults (`mbtc`/`check` returning `false`, `checkInv` returning `()`, `action`
/// running its continuation).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._@.Lean.Meta.Tactic.Grind.Homomorphism.3099954765._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_set_methods() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::tactic::grind::types::SolverExtension;
    let ext = SolverExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::meta::tactic::grind::homomorphism::HOM_EXT
            .get()
            .as_obj(),
    );
    let ret_false = return_bool_pap(Obj::boxed(0)).into_obj();
    crate::grind::types_solvers::solver_extension_set_methods(
        ext,
        internalize_pap().into_obj(),
        process_new_eq_pap().into_obj(),
        process_new_diseq_pap().into_obj(),
        ret_false.clone(),
        action_default_pap().into_obj(),
        ret_false,
        return_unit_pap(Obj::boxed(0)).into_obj(),
    )
    .map(|()| Obj::boxed(0))
}

/// The default `action goal k := k goal` (`initFn._lam_0`): `k` applied to the goal and the
/// monad's arguments (the third argument unused), the `EST.Out` its application returns.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Homomorphism.3099954765._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn set_methods_lam_0(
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

/// `fun _ => return b` (`initFn._lam_1`, over `b`): `EST.Out.ok b`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._lam_1._@.Lean.Meta.Tactic.Grind.Homomorphism.3099954765._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn set_methods_lam_1(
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

/// `fun _ => return u` (`initFn._lam_2`, over `()`): `EST.Out.ok u`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homomorphism.0.Lean.Meta.Grind.Homo.initFn._lam_2._@.Lean.Meta.Tactic.Grind.Homomorphism.3099954765._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn set_methods_lam_2(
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
