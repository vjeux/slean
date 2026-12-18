//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.initFn._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.486719255._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_induction_486719255() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.partialFixpoint.induction", false)],
        hygienic_private_name(
            &[
                "Lean",
                "Elab",
                "PreDefinition",
                "PartialFixpoint",
                "Induction",
            ],
            &["initFn"],
            486719255,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Main.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Main.0.initFn._@.Lean.Elab.PreDefinition.PartialFixpoint.Main.1869300320._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_main_1869300320() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.partialFixpoint", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "PartialFixpoint", "Main"],
            &["initFn"],
            1869300320,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Unfold.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Unfold.0.Lean.Elab.WF.initFn._@.Lean.Elab.PreDefinition.WF.Unfold.417821031._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_unfold_417821031() -> Result<Obj, IoError> {
    register_trace_classes(
        &[("Elab.definition.wf.eqns", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "WF", "Unfold"],
            &["Lean", "Elab", "WF", "initFn"],
            417821031,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Preprocess.lean`'s `builtin_initialize
/// wfPreprocessSimpExtension : SimpExtension ← registerSimpAttr `wf_preprocess "…"`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.initFn._@.Lean.Elab.PreDefinition.WF.Preprocess.1389474921._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_wf_preprocess_simp_extension() -> Result<Obj, IoError> {
    let s = |v: &str| lean_obj::Shared::new(crate::data::data::options::name(v)).into_inner();
    crate::simp::attr::exports::register_simp_attr(
        s("wf_preprocess"),
        lean_obj::Shared::new(lean_obj::LString::new(
            "simp lemma used in the preprocessing of well-founded recursive function definitions, in particular to add additional hypotheses to the context. Also see `wfParam`.",
        ))
        .into_inner(),
        s("Lean.Elab.WF.wfPreprocessSimpExtension"),
    )
    .map(lean_obj::Value::into_obj)
}

/// `registerGetUnfoldEqnFn f` / `registerGetEqnsFn f` with `f` the getter's closure (a pap of its
/// boxed entry, as the compiled closed term builds it), multi-threaded (spec 002 FR25).
fn register_getter(unfold: bool, f: lean_obj::closure::Closure) -> Result<(), IoError> {
    use lean_obj::Value as _;
    let f = lean_obj::Shared::new(f.into_obj()).into_inner();
    if unfold {
        crate::meta::eqns::exports::register_get_unfold_eqn_fn(f)
    } else {
        crate::meta::eqns::exports::register_get_eqns_fn(f)
    }
}

/// `src/Lean/Elab/PreDefinition/Structural/Eqns.lean`'s `builtin_initialize registerGetUnfoldEqnFn
/// getUnfoldFor?; registerTraceClass `Elab.definition.structural.eqns`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.Eqns.0.Lean.Elab.Structural.initFn._@.Lean.Elab.PreDefinition.Structural.Eqns.2295916746._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_structural_eqns_getters() -> Result<Obj, IoError> {
    register_getter(true, structural_get_unfold_for())?;
    register_trace_classes(
        &[("Elab.definition.structural.eqns", false)],
        hygienic_private_name(
            &["Lean", "Elab", "PreDefinition", "Structural", "Eqns"],
            &["Lean", "Elab", "Structural", "initFn"],
            2295916746,
            2,
        ),
    )
}

/// `src/Lean/Elab/PreDefinition/WF/Eqns.lean`'s `builtin_initialize registerGetUnfoldEqnFn
/// copyPrivateUnfoldTheorem`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Eqns.0.Lean.Elab.WF.initFn._@.Lean.Elab.PreDefinition.WF.Eqns.2013126914._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_wf_eqns_getters() -> Result<Obj, IoError> {
    register_getter(true, wf_copy_private_unfold_theorem())?;
    Ok(Obj::boxed(0))
}

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Eqns.lean`'s `builtin_initialize
/// registerGetUnfoldEqnFn getUnfoldFor?`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.initFn._@.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.1741434721._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_partial_fixpoint_eqns_getters() -> Result<Obj, IoError> {
    register_getter(true, partial_fixpoint_get_unfold_for())?;
    Ok(Obj::boxed(0))
}

/// `src/Lean/Elab/PreDefinition/Eqns.lean`'s `builtin_initialize registerGetEqnsFn getEqnsFor?`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.initFn._@.Lean.Elab.PreDefinition.Eqns.1787451831._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_eqns_getters() -> Result<Obj, IoError> {
    register_getter(false, eqns_get_eqns_for())?;
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn structural_get_unfold_for() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_getUnfoldFor_x3f___boxed" / 6;
    pap fn wf_copy_private_unfold_theorem() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_WF_Eqns_0__Lean_Elab_WF_copyPrivateUnfoldTheorem___boxed" / 6;
    pap fn partial_fixpoint_get_unfold_for() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_getUnfoldFor_x3f___boxed" / 6;
    pap fn eqns_get_eqns_for() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_Eqns_0__Lean_Elab_Eqns_getEqnsFor_x3f___boxed" / 6;
}

/// The `exportEntriesFn` of the `eqnInfoExt`s (WF, Structural, PartialFixpoint): every entry
/// privately, and at the exported and server levels only those of declarations with an exposed
/// body: `let all := s.toArray; let exported := (s.filter fun n _ => env.hasExposedBody n).toArray;
/// { exported, server := exported, «private» := all }` (the initFns' `_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.initFn._lam_1._@.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.2576816323._hygCtx._hyg.2"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.Eqns.0.Lean.Elab.Structural.initFn._lam_1._@.Lean.Elab.PreDefinition.Structural.Eqns.2576816323._hygCtx._hyg.2"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Eqns.0.Lean.Elab.WF.initFn._lam_1._@.Lean.Elab.PreDefinition.WF.Eqns.2576816323._hygCtx._hyg.2"
)]
pub fn eqn_info_ext_export(env: Obj, s: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{LeanEnvironment, OLeanEntries, OLeanEntriesApi as _};
    use lean_types::{Prod, ProdApi as _};
    let env = LeanEnvironment::from_obj(env);
    let all: Vec<Obj> =
        slean_rt::containers::tree_map::raw::foldl(&s, Vec::new(), |mut acc, k, v| {
            acc.push(Prod::<Obj, Obj>::new(k.clone(), v.clone()).into_obj());
            acc
        });
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| {
            let n = Prod::<Obj, Obj>::cast_ref(p).fst().clone();
            crate::env::environment::has_exposed_body(
                env.clone(),
                lean_types::init::prelude::Name::from_obj(n),
            )
        })
        .cloned()
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    OLeanEntries::mk(
        exported.clone().into_obj(),
        exported.into_obj(),
        lean_obj::LArray::from_iter(all).into_obj(),
    )
    .into_obj()
}

// spec 036 FR4: every slean-sym port is held on <= v4.35, and these imports name v4.36's hygiene hashes.

/// `public builtin_initialize eqnInfoExt : MapDeclarationExtension EqnInfo ← mkMapDeclarationExtension
/// (logWrites := true) (exportEntriesFn := …)`, its `asyncMode` the default `.async .mainEnv`.
fn eqn_info_ext(name: &[&str], export: lean_obj::closure::Closure) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    crate::core::rt::compat::mk_map_declaration_extension::<Obj>(
        lean_obj::Shared::new(crate::core::rt::names::name(name)).into_inner(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        true,
        lean_obj::Shared::new(export.into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `src/Lean/Elab/PreDefinition/WF/Eqns.lean`'s `eqnInfoExt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Eqns.0.Lean.Elab.WF.initFn._@.Lean.Elab.PreDefinition.WF.Eqns.2576816323._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_wf_eqn_info_ext() -> Result<Obj, IoError> {
    eqn_info_ext(&["Lean", "Elab", "WF", "eqnInfoExt"], wf_eqn_info_export())
}

/// `src/Lean/Elab/PreDefinition/Structural/Eqns.lean`'s `eqnInfoExt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.Structural.Eqns.0.Lean.Elab.Structural.initFn._@.Lean.Elab.PreDefinition.Structural.Eqns.2576816323._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_structural_eqn_info_ext() -> Result<Obj, IoError> {
    eqn_info_ext(
        &["Lean", "Elab", "Structural", "eqnInfoExt"],
        structural_eqn_info_export(),
    )
}

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Eqns.lean`'s `eqnInfoExt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.initFn._@.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.2576816323._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_partial_fixpoint_eqn_info_ext() -> Result<Obj, IoError> {
    eqn_info_ext(
        &["Lean", "Elab", "PartialFixpoint", "eqnInfoExt"],
        partial_fixpoint_eqn_info_export(),
    )
}

lean_obj::import! {
    pap fn wf_eqn_info_export() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_WF_Eqns_0__Lean_Elab_WF_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_WF_Eqns_2576816323____hygCtx___hyg_2_" / 2;
    pap fn structural_eqn_info_export() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_Structural_Eqns_0__Lean_Elab_Structural_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_Structural_Eqns_2576816323____hygCtx___hyg_2_" / 2;
    pap fn partial_fixpoint_eqn_info_export() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_0__Lean_Elab_PartialFixpoint_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Eqns_2576816323____hygCtx___hyg_2_" / 2;
}

// spec 036 FR4: held on v4.37, whose registerReservedNamePredicate takes a filter first: the compiled
// initFns of PartialFixpoint.Induction register Lean's own predicates there.

/// `registerReservedNamePredicate p; registerReservedNameAction act` with both closures over
/// exported entries (spec 002 FR26), every value multi-threaded (FR25); `p` is one of Lean's own
/// predicates, marked builtin (so that name resolution's memo stays on).
fn register_reserved_names(
    candidate: lean_obj::closure::Closure,
    p: lean_obj::closure::Closure,
    act: lean_obj::closure::Closure,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    crate::meta::startup::register_builtin_reserved_name_predicate(candidate, p)?;
    crate::meta::reserved_name_action::register_reserved_name_action(
        lean_obj::Shared::new(act.into_obj()).into_inner(),
    )
    .map(|()| lean_obj::Obj::boxed(0))
}

/// The `…induct` candidate filter (`initFn._lam_0`): `(· matches "fixpoint_induct" | "coinduct" |
/// "strong_coinduct" | "induct" | "strong_induct" | "mutual_induct" | "strong_mutual_induct" |
/// "mutual_fixpoint_induct")`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.initFn._lam_0._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.804172692._hygCtx._hyg.2",
    boxed
)]
pub fn partial_fixpoint_induct_candidate(s: &lean_obj::LString) -> bool {
    crate::meta::startup::is_one_of(
        s,
        &[
            "fixpoint_induct",
            "coinduct",
            "strong_coinduct",
            "induct",
            "strong_induct",
            "mutual_induct",
            "strong_mutual_induct",
            "mutual_fixpoint_induct",
        ],
    )
}

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean`'s `builtin_initialize
/// registerReservedNamePredicate (· matches …) isInductName; registerReservedNameAction fun name =>
/// …`: its `initFn` (the action's fixed argument the closed term's `{}`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.initFn._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.804172692._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_partial_fixpoint_induct_names() -> Result<Obj, IoError> {
    register_reserved_names(
        induct_candidate_pap(),
        is_induct_name_pap(),
        induct_action_pap(Obj::boxed(1)),
    )
}

/// The `…induct` reserved-name action (`initFn._lam_1`): for `p.<s>` that `isInductName`
/// accepts, `deriveInduction p` (mutual for a `mutual_induct`/`mutual_fixpoint_induct` suffix,
/// strong for a `strong_` prefix) under `MetaM.run'`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.initFn._lam_1._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.804172692._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn partial_fixpoint_induct_action(
    m: &mut lean_types::monad::CoreM<'_>,
    _empty: Obj,
    name: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::sym::elab::pre_definition::partial_fixpoint::induction as ind;
    use lean_types::init::prelude::NameView;
    let name = lean_types::init::prelude::Name::from_obj(name);
    if !ind::is_induct_name(&m.env(), &name) {
        return Ok(Obj::boxed(0));
    }
    let NameView::Str { pre, str } = name.view() else {
        return Ok(Obj::boxed(0));
    };
    let s = str.as_str();
    let is_mutual = s.ends_with("mutual_induct") || s.ends_with("mutual_fixpoint_induct");
    let strong = s.starts_with("strong_");
    let p = pre.clone();
    crate::meta::startup::run_meta(m, |mm| ind::call_derive_induction(mm, p, is_mutual, strong))?;
    Ok(Obj::boxed(1))
}

/// The `partial_correctness` candidate filter (`initFn._lam_0`): `(· matches "partial_correctness"
/// | "mutual_partial_correctness")`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.initFn._lam_0._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.3694460880._hygCtx._hyg.2",
    boxed
)]
pub fn partial_fixpoint_partial_correctness_candidate(s: &lean_obj::LString) -> bool {
    crate::meta::startup::is_one_of(s, &["partial_correctness", "mutual_partial_correctness"])
}

/// `src/Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean`'s `builtin_initialize
/// registerReservedNamePredicate (· matches …) isPartialCorrectnessName;
/// registerReservedNameAction fun name => …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.initFn._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.3694460880._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_partial_fixpoint_partial_correctness_names() -> Result<Obj, IoError> {
    register_reserved_names(
        partial_correctness_candidate_pap(),
        is_partial_correctness_name_pap(),
        partial_correctness_action_pap(Obj::boxed(1)),
    )
}

/// The `partial_correctness` reserved-name action (`initFn._lam_1`): for
/// `p.partial_correctness`/`p.mutual_partial_correctness` with `p` an option fixpoint,
/// `derivePartialCorrectness p` under `MetaM.run'`; it answers `false` either way, as the
/// original does.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.initFn._lam_1._@.Lean.Elab.PreDefinition.PartialFixpoint.Induction.3694460880._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn partial_fixpoint_partial_correctness_action(
    m: &mut lean_types::monad::CoreM<'_>,
    _empty: Obj,
    name: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::sym::elab::pre_definition::partial_fixpoint::induction as ind;
    use lean_types::init::prelude::NameView;
    let name = lean_types::init::prelude::Name::from_obj(name);
    let NameView::Str { pre, str } = name.view() else {
        return Ok(Obj::boxed(0));
    };
    let s = str.as_str();
    if s != "partial_correctness" && s != "mutual_partial_correctness" {
        return Ok(Obj::boxed(0));
    }
    if !ind::is_option_fixpoint(&m.env(), pre) {
        return Ok(Obj::boxed(0));
    }
    let mutual = s.starts_with("mutual");
    let p = pre.clone();
    crate::meta::startup::run_meta(m, |mm| ind::derive_partial_correctness(mm, p, mutual))?;
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn is_induct_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Induction_0__Lean_Elab_PartialFixpoint_isInductName___boxed" / 2;
    pap fn is_partial_correctness_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Induction_0__Lean_Elab_PartialFixpoint_isPartialCorrectnessName___boxed" / 2;
    pap fn partial_correctness_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Induction_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Induction_3694460880____hygCtx___hyg_2____boxed" / 1;
    pap fn partial_correctness_action_pap(empty: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Induction_0__Lean_Elab_PartialFixpoint_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Induction_3694460880____hygCtx___hyg_2____boxed" / 5;
}

lean_obj::import! {
    pap fn induct_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Induction_0__Lean_Elab_PartialFixpoint_initFn___lam__0_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Induction_804172692____hygCtx___hyg_2____boxed" / 1;
    pap fn induct_action_pap(empty: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_PreDefinition_PartialFixpoint_Induction_0__Lean_Elab_PartialFixpoint_initFn___lam__1_00___x40_Lean_Elab_PreDefinition_PartialFixpoint_Induction_804172692____hygCtx___hyg_2____boxed" / 5;
}
