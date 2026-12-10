//! Port of Lean v4.36.0's `src/Lean/Meta/CollectMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `getMVars` and `getMVarsNoDelayed`, the metavariables of
//! an instantiated expression, following delayed assignments to their pending metavariables.
//! `getMVarsAtDecl` collects over a declaration's expressions in `Declaration.foldExprM`'s order.
//! The `StateRefT` entries (`collectMVars`, `collectMVarsAtDecl`) and the `getMVarDependencies`
//! family stay compiled.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_containers::PersistentHashMapExt as _;
use lean_obj::LArray;
use lean_types::lean::metavar_context::{DelayedMetavarAssignmentApi as _, MetavarContextApi as _};
use lean_types::lean::util::collect_m_vars::{State, StateApi as _};
use slean_core::rt::views::*;

type R<T> = MetaResult<T>;

/// `collectMVars e` on the state `s`.
fn collect_mvars(m: &mut MetaM<'_>, e: Expr, s: State) -> State {
    let e = m.instantiate_mvars(e);
    let saved = s.result().len();
    let s = slean_data::util::collect_mvars::collect_mvars(s, e);
    let new: Vec<MVarId> = s.result().iter().skip(saved).cloned().collect();
    let mut s = s;
    for mvar_id in new {
        let pending = m
            .mctx()
            .d_assignment()
            .find(&mvar_id)
            .map(|d| d.mvar_id_pending().clone());
        if let Some(p) = pending {
            s = collect_mvars(m, Expr::mvar(p), s);
        }
    }
    s
}

/// `getMVars e`.
pub fn get_mvars(m: &mut MetaM<'_>, e: &Expr) -> R<Vec<MVarId>> {
    use lean_containers::HashSetExt as _;
    let s0 = State::mk(
        lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        LArray::from_vec(Vec::new()),
    );
    let s = collect_mvars(m, e.clone(), s0);
    Ok(s.result().iter().cloned().collect())
}

/// `getMVarsNoDelayed e`.
pub fn get_mvars_no_delayed(m: &mut MetaM<'_>, e: &Expr) -> R<Vec<MVarId>> {
    let ids = get_mvars(m, e)?;
    Ok(ids
        .into_iter()
        .filter(|id| !m.mctx().d_assignment().contains(id))
        .collect())
}

/// The expressions `Declaration.foldExprM` visits, in its order: each type, then its value; an
/// inductive's type, then its constructors' types.
pub fn declaration_exprs(d: &lean_types::lean::declaration::Declaration) -> Vec<Expr> {
    use lean_types::lean::declaration::*;
    let mut out = Vec::new();
    match d.view() {
        DeclarationView::QuotDecl => {}
        DeclarationView::AxiomDecl { val } => out.push(val.to_constant_val().r#type().clone()),
        DeclarationView::DefnDecl { val } => {
            out.push(val.to_constant_val().r#type().clone());
            out.push(val.value().clone());
        }
        DeclarationView::OpaqueDecl { val } => {
            out.push(val.to_constant_val().r#type().clone());
            out.push(val.value().clone());
        }
        DeclarationView::ThmDecl { val } => {
            out.push(val.to_constant_val().r#type().clone());
            out.push(val.value().clone());
        }
        DeclarationView::MutualDefnDecl { defns } => {
            for v in defns.iter() {
                out.push(v.to_constant_val().r#type().clone());
                out.push(v.value().clone());
            }
        }
        DeclarationView::InductDecl { types, .. } => {
            for t in types.iter() {
                out.push(t.r#type().clone());
                for c in t.ctors().iter() {
                    out.push(c.r#type().clone());
                }
            }
        }
        _ => unreachable!(),
    }
    out
}

/// `getMVarsAtDecl d`.
pub fn get_mvars_at_decl(
    m: &mut MetaM<'_>,
    d: &lean_types::lean::declaration::Declaration,
) -> R<Vec<MVarId>> {
    use lean_containers::HashSetExt as _;
    let mut s = State::mk(
        lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        LArray::from_vec(Vec::new()),
    );
    for e in declaration_exprs(d) {
        s = collect_mvars(m, e, s);
    }
    Ok(s.result().iter().cloned().collect())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn get_mvars(m: &mut MetaM<'_>, e: Expr) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::get_mvars(m, &e)?))
    }
    pub fn get_mvars_no_delayed(m: &mut MetaM<'_>, e: Expr) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::get_mvars_no_delayed(m, &e)?))
    }
    pub fn get_mvars_at_decl(
        m: &mut MetaM<'_>,
        d: lean_types::lean::declaration::Declaration,
    ) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::get_mvars_at_decl(m, &d)?))
    }
}
