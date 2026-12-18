//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, `GrindM`'s context queries
//! (identity, anchors, cheap cases, the issue flag, symbol priorities, the generation bound) and the
//! extension queries (`funCC` modifiers, split annotations, extensionality theorems).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::cases::{cases_types_is_eager_split, cases_types_is_split};
use crate::grind::handles::Res;
use lean_obj::{LArray, Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::grind::config::Config;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::meta::tactic::grind::extension::{ExtensionState, SymbolPriorities};
use lean_types::lean::meta::tactic::grind::types::AnchorRef;
use lean_types::monad::GrindM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashSetExt;

fn ctx<'a>(m: &GrindM<'a>) -> &'a lean_types::lean::meta::tactic::grind::types::Context {
    m.inner().ctx()
}

/// `getConfig`.
#[lean_obj::lean_export("Lean.Meta.Grind.getConfig", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_config(m: &mut GrindM<'_>) -> Res<Config> {
    Ok(ctx(m).config().clone())
}

/// `getIdentity`: the name of the tactic running `grind` (`Context.identity`, e.g. `lia`).
#[lean_obj::lean_export("Lean.Meta.Grind.getIdentity", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_identity(m: &mut GrindM<'_>) -> Res<Name> {
    Ok(ctx(m).identity().clone())
}

/// `anchorsEnabled`: anchors may be observed in this run (`Context.anchors`).
#[lean_obj::lean_export("Lean.Meta.Grind.anchorsEnabled", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn anchors_enabled(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(ctx(m).anchors())
}

/// `getExtensions`.
#[lean_obj::lean_export("Lean.Meta.Grind.getExtensions", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_extensions(m: &mut GrindM<'_>) -> Res<LArray<ExtensionState>> {
    Ok(ctx(m).extensions().clone())
}

/// `getAnchorRefs`.
#[lean_obj::lean_export("Lean.Meta.Grind.getAnchorRefs", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_anchor_refs(m: &mut GrindM<'_>) -> Res<LOption<LArray<AnchorRef>>> {
    Ok(ctx(m).anchor_refs_q().clone())
}

/// `cheapCasesOnly`.
#[lean_obj::lean_export("Lean.Meta.Grind.cheapCasesOnly", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn cheap_cases_only(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(ctx(m).cheap_cases())
}

/// `reportMVarInternalization`.
#[lean_obj::lean_export("Lean.Meta.Grind.reportMVarInternalization", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn report_mvar_internalization(m: &mut GrindM<'_>) -> Res<bool> {
    Ok(ctx(m).report_m_var_issue())
}

/// `getSymbolPriorities`.
#[lean_obj::lean_export("Lean.Meta.Grind.getSymbolPriorities", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_symbol_priorities(m: &mut GrindM<'_>) -> Res<SymbolPriorities> {
    Ok(ctx(m).sym_prios().clone())
}

/// `getMaxGeneration`: the configured generation bound.
#[lean_obj::lean_export("Lean.Meta.Grind.getMaxGeneration", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_max_generation(m: &mut GrindM<'_>) -> Res<Nat> {
    Ok(ctx(m).config().r#gen().clone())
}

fn any_ext(m: &GrindM<'_>, f: impl Fn(&ExtensionState) -> bool) -> bool {
    ctx(m).extensions().iter().any(f)
}

/// `hasFunCCModifier declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.hasFunCCModifier", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn has_fun_cc_modifier(m: &mut GrindM<'_>, decl_name: &Name) -> Res<bool> {
    Ok(any_ext(m, |ext| {
        crate::data::data::name_map::basic::name_set_contains(ext.fun_cc(), decl_name)
    }))
}

/// `isSplit declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.isSplit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_split(m: &mut GrindM<'_>, decl_name: &Name) -> Res<bool> {
    Ok(any_ext(m, |ext| {
        cases_types_is_split(ext.cases_types(), decl_name)
    }))
}

/// `isEagerSplit declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.isEagerSplit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_eager_split(m: &mut GrindM<'_>, decl_name: &Name) -> Res<bool> {
    Ok(any_ext(m, |ext| {
        cases_types_is_eager_split(ext.cases_types(), decl_name)
    }))
}

/// `isExtTheorem declName`.
#[lean_obj::lean_export("Lean.Meta.Grind.isExtTheorem", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_ext_theorem(m: &mut GrindM<'_>, decl_name: &Name) -> Res<bool> {
    Ok(any_ext(m, |ext| {
        PersistentHashSet::<Name>::cast_ref(ext.ext_thms()).contains(decl_name)
    }))
}
