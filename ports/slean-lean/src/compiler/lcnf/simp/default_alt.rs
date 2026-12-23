//! Port of `Lean.Compiler.LCNF.Simp.DefaultAlt` (`src/Lean/Compiler/LCNF/Simp/DefaultAlt.lean`) at
//! Lean's ABI: alternatives equivalent to a root alternative folded into a `default` one, over
//! Lean's `Simp.State` (the Rust driver keeps its own, `simp.rs`).

use crate::compiler::lcnf::simp::used::is_used;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{Alt, AltView, Param};
use lean_types::lean::exception::Exception;
use lean_types::monad::LcnfSimpM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `alt.getParams`.
fn alt_params(alt: &Alt) -> LArray<Param> {
    match alt.view() {
        AltView::Alt { params, .. } => params.clone(),
        _ => LArray::new(),
    }
}

/// `addDefaultAlt.hasNoUsedParams alt`.
pub fn has_no_used_params(s: &LcnfSimpM<'_>, alt: &Alt) -> bool {
    alt_params(alt).iter().all(|p| !is_used(s, p.fvar_id()))
}

/// `addDefaultAlt.chooseRootIdx alts`: the `default` alternative, or the first one whose
/// parameters are all unused.
pub fn choose_root_idx(s: &LcnfSimpM<'_>, alts: &LArray<Alt>) -> Option<usize> {
    if let Some(i) = alts
        .iter()
        .position(|a| matches!(a.view(), AltView::Default { .. }))
    {
        return Some(i);
    }
    alts.iter().position(|a| has_no_used_params(s, a))
}

/// `addDefaultAlt.chooseRootAlt alts`: the root alternative and the others, in order.
pub fn choose_root_alt(s: &LcnfSimpM<'_>, alts: &LArray<Alt>) -> Option<(Alt, Vec<Alt>)> {
    let root_idx = choose_root_idx(s, alts)?;
    let root = alts.iter().nth(root_idx)?.clone();
    let others = alts
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != root_idx)
        .map(|(_, a)| a.clone())
        .collect();
    Some((root, others))
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.addDefaultAlt.chooseRootAlt",
        boxed
    )]
    pub fn choose_root_alt(
        s: &mut LcnfSimpM<'_>,
        alts: &LArray<Alt>,
    ) -> Res<lean_types::Option<lean_types::Prod<Alt, LArray<Alt>>>> {
        Ok(lean_types::Option::from_option(
            super::choose_root_alt(s, alts)
                .map(|(r, o)| lean_types::Prod::new(r, LArray::from_vec(o))),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.addDefaultAlt.chooseRootIdx",
        boxed
    )]
    pub fn choose_root_idx(
        s: &mut LcnfSimpM<'_>,
        alts: &LArray<Alt>,
    ) -> Res<lean_types::Option<Nat>> {
        Ok(lean_types::Option::from_option(
            super::choose_root_idx(s, alts).map(|i| Nat::from_u64(i as u64)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DefaultAlt.0.Lean.Compiler.LCNF.Simp.addDefaultAlt.hasNoUsedParams",
        boxed
    )]
    pub fn has_no_used_params(s: &mut LcnfSimpM<'_>, alt: &Alt) -> Res<bool> {
        Ok(super::has_no_used_params(s, alt))
    }
}
