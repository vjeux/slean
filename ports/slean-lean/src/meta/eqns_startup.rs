//! Startup code of `Lean.Meta.Eqns` (`src/Lean/Meta/Eqns.lean`): its two deprecated
//! `register_builtin_option`s' `initFn`s and its two `IO.Ref`s'. (Its suffix constants are
//! elaborator core's, pending in closed_terms.rs.) Ported by compiler-ir for elaborator core (the
//! coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;

/// `register_builtin_option backward.eqns.nonrecursive : Bool` (deprecated since 2026-03-30).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.1128896756._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_backward_eqns_nonrecursive() -> Result<LeanOption<Obj>, IoError> {
    crate::data::data::options::register_builtin_bool_option_deprecated(
        crate::data::data::options::name("backward.eqns.nonrecursive"),
        true,
        "Create fine-grained equational lemmas even for non-recursive definitions.",
        crate::data::data::options::name("Lean.Meta.backward.eqns.nonrecursive"),
        "2026-03-30",
        None,
    )
}

/// `register_builtin_option backward.eqns.deepRecursiveSplit : Bool` (deprecated since
/// 2026-03-30).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.1234379183._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_backward_eqns_deep_recursive_split() -> Result<LeanOption<Obj>, IoError> {
    crate::data::data::options::register_builtin_bool_option_deprecated(
        crate::data::data::options::name("backward.eqns.deepRecursiveSplit"),
        true,
        "Create equational lemmas for recursive functions like for non-recursive functions. If disabled, match statements in recursive function definitions that do not contain recursive calls do not cause further splits in the equational lemmas. This was the behavior before Lean 4.12, and the purpose of this option is to help migrating old code.",
        crate::data::data::options::name("Lean.Meta.backward.eqns.deepRecursiveSplit"),
        "2026-03-30",
        None,
    )
}

/// `private builtin_initialize getEqnsFnsRef : IO.Ref (List GetEqnsFn) ← IO.mkRef []`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.3508565914._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_get_eqns_fns_ref() -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(0))
        .as_obj()
        .clone())
}

/// `private builtin_initialize getUnfoldEqnFnsRef : IO.Ref (List GetUnfoldEqnFn) ← IO.mkRef []`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.408789758._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_get_unfold_eqn_fns_ref() -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(0))
        .as_obj()
        .clone())
}

/// `mkMapDeclarationExtension`'s default `exportEntriesFn`, as `eqnOptionsExt`'s `initFn`
/// inlines it (its `_lam_0`): the entries of declarations the environment has (`skipRealize :=
/// false`), the exported level only those it has when exporting.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Eqns.177189230._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_eqn_options_ext_lam_0(env: Obj, s: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{LeanEnvironment, OLeanEntries, OLeanEntriesApi as _};
    use lean_types::{Prod, ProdApi as _};
    let env = LeanEnvironment::from_obj(env);
    let exporting = crate::env::environment::set_exporting(env.clone(), true);
    let pairs: Vec<(Obj, Obj)> =
        slean_rt::containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    let all: Vec<Obj> = pairs
        .into_iter()
        .filter(|(n, _)| {
            crate::env::environment::contains(
                env.clone(),
                lean_types::init::prelude::Name::cast_ref(n).clone(),
                false,
            )
        })
        .map(|(n, v)| Prod::<Obj, Obj>::new(n, v).into_obj())
        .collect();
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| {
            let n = Prod::<Obj, Obj>::cast_ref(p).fst().clone();
            crate::env::environment::contains(
                exporting.clone(),
                lean_types::init::prelude::Name::from_obj(n),
                false,
            )
        })
        .cloned()
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    let all = lean_obj::LArray::from_iter(all);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(exported.clone(), exported, all).into_obj()
}

/// `builtin_initialize eqnOptionsExt : MapDeclarationExtension (Array (Name × DataValue)) ←
/// mkMapDeclarationExtension (asyncMode := .local)` (`name := decl_name%`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.177189230._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_eqn_options_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::core::rt::compat::mk_map_declaration_extension::<Obj>(
        lean_obj::Shared::new(crate::data::data::options::name("Lean.Meta.eqnOptionsExt"))
            .into_inner(),
        AsyncMode::local(),
        false,
        lean_obj::Shared::new(eqn_options_ext_export().into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `eqnsExt`'s `pure {}`, the default state passed in (an `IO` action's result).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Eqns.222358314._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_eqns_ext_lam_0(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// `builtin_initialize eqnsExt : EnvExtension EqnsExtState ← registerEnvExtension (pure {})
/// (asyncMode := .local) (logWrites := true)` (`name := decl_name%`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.222358314._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_eqns_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean::meta::eqns::{EqnsExtState, EqnsExtStateApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    let empty = EqnsExtState::mk(
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::init::prelude::Name,
            lean_types::init::prelude::Name,
        >::empty()
        .into_obj(),
    );
    crate::core::rt::compat::register_env_extension::<Obj>(
        lean_obj::Shared::new(eqns_ext_mk_initial(empty.into_obj()).into_obj()).into_inner(),
        <lean_types::Option<Obj> as lean_types::OptionApi<Obj>>::none(),
        AsyncMode::local(),
        lean_obj::Shared::new(crate::data::data::options::name("Lean.Meta.eqnsExt")).into_inner(),
        false,
        true,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn eqn_options_ext_export() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_177189230____hygCtx___hyg_2____boxed" / 2;
    pap fn eqns_ext_mk_initial(initial: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_222358314____hygCtx___hyg_2____boxed" / 2;
}
