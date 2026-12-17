//! `Lean.Meta.Tactic.Revert` (`Lean/Meta/Tactic/Revert.lean`): moving hypotheses back into the
//! goal.

use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::clear::clear;
use crate::meta::tactic_util::{check_not_assigned, get_tag, set_tag, throw_error};
use lean_obj::LeanStatic;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclKind, LocalDeclView};
use lean_types::lean::metavar_context::MetavarKind;

static NAME_REVERT: LeanStatic<Name> = LeanStatic::new();
static NAME_REVERT_ALL: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REVERT.set(crate::meta::meta_tactic::names::simple("revert"));
    NAME_REVERT_ALL.set(crate::meta::meta_tactic::names::simple("revertAll"));
}

fn decl_kind(d: &LocalDecl) -> LocalDeclKind {
    match d.view() {
        LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => kind,
        _ => unreachable!(),
    }
}

/// `localDecl.isAuxDecl`.
fn is_aux_decl(d: &LocalDecl) -> bool {
    decl_kind(d) == LocalDeclKind::AuxDecl
}

fn decl_index(d: &LocalDecl) -> usize {
    match d.view() {
        LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => index
            .to_small()
            .expect("a local declaration's index is small"),
        _ => unreachable!(),
    }
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a free variable"),
    }
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `mvarId.revert fvarIds preserveOrder clearAuxDeclsInsteadOfRevert`: the reverted free
/// variables (dependencies included) and the new goal.
pub fn revert(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_ids: &[FVarId],
    preserve_order: bool,
    clear_aux_decls_instead_of_revert: bool,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    if fvar_ids.is_empty() {
        return Ok((Vec::new(), mvar_id.clone()));
    }
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_REVERT.get())?;
        if !clear_aux_decls_instead_of_revert {
            for id in fvar_ids {
                if is_aux_decl(&m.get_fvar_decl(id)?) {
                    let msg = m!(
                        "Failed to revert `",
                        Expr::fvar(id.clone()),
                        "`: It is an auxiliary declaration created to represent a recursive \
                         reference to an in-progress definition"
                    );
                    return throw_error(m, msg);
                }
            }
        }
        let fvars: Vec<Expr> = fvar_ids.iter().map(|id| Expr::fvar(id.clone())).collect();
        let to_revert = calls::collect_forward_deps(m, &fvars, preserve_order)?;
        // Auxiliary declarations among them are cleared instead.
        let mut g = mvar_id.clone();
        let mut to_revert_new = Vec::new();
        for x in to_revert {
            if is_aux_decl(&m.get_fvar_decl(&fvar_id_of(&x))?) {
                g = clear(m, &g, &fvar_id_of(&x))?;
            } else {
                to_revert_new.push(x);
            }
        }
        let tag = get_tag(m, &g)?;
        // A natural metavariable, so that `MetavarContext.revert` assigns it.
        calls::set_kind(m, &g, MetavarKind::Natural);
        let r = lean_obj::except::try_finally(
            m,
            |m| calls::metavar_context_revert(m, &to_revert_new, &g, preserve_order),
            |m| {
                calls::set_kind(m, &g, MetavarKind::SyntheticOpaque);
                Ok(())
            },
        )?;
        let (e, reverted) = r;
        let new_g = mvar_id_of(app_fn(&e));
        calls::set_kind(m, &new_g, MetavarKind::SyntheticOpaque);
        set_tag(m, &new_g, tag);
        Ok((reverted.iter().map(fvar_id_of).collect(), new_g))
    })
}

/// `e.getAppFn`.
fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

/// The free variables of the local declarations from position `start` on.
fn fvar_ids_from(m: &MetaM<'_>, start: usize) -> Vec<FVarId> {
    calls::lctx_decls(m.lctx())
        .iter()
        .filter(|d| decl_index(d) >= start)
        .map(|d| d.fvar_id().clone())
        .collect()
}

/// `mvarId.revertAfter fvarId`: reverts every local declaration after `fvarId`.
pub fn revert_after(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        let decl = m.get_fvar_decl(fvar_id)?;
        let ids = fvar_ids_from(m, decl_index(&decl) + 1);
        revert(m, mvar_id, &ids, true, true)
    })
}

/// `mvarId.revertFrom fvarId`: reverts every local declaration from `fvarId` on.
pub fn revert_from(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        let decl = m.get_fvar_decl(fvar_id)?;
        let ids = fvar_ids_from(m, decl_index(&decl));
        revert(m, mvar_id, &ids, true, true)
    })
}

/// `mvarId.revertAll`: reverts every free variable (auxiliary declarations are cleared).
pub fn revert_all(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_REVERT_ALL.get())?;
        let mut to_revert = Vec::new();
        for d in calls::lctx_decls(m.lctx()) {
            if !is_aux_decl(&m.get_fvar_decl(d.fvar_id())?) {
                to_revert.push(d.fvar_id().clone());
            }
        }
        let (_, g) = revert(m, mvar_id, &to_revert, true, true)?;
        Ok(g)
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    use lean_types::Prod;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    fn pair(r: (Vec<FVarId>, MVarId)) -> Prod<LArray<FVarId>, MVarId> {
        Prod::new(LArray::from_vec(r.0), r.1)
    }

    #[lean_obj::lean_export("Lean.MVarId.revert", boxed)]
    pub fn revert(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_ids: LArray<FVarId>,
        preserve_order: bool,
        clear_aux_decls_instead_of_revert: bool,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        let ids: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        Ok(pair(super::revert(
            m,
            &mvar_id,
            &ids,
            preserve_order,
            clear_aux_decls_instead_of_revert,
        )?))
    }

    #[lean_obj::lean_export("Lean.MVarId.revertAfter", boxed)]
    pub fn revert_after(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        Ok(pair(super::revert_after(m, &mvar_id, &fvar_id)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.revertFrom", boxed)]
    pub fn revert_from(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        Ok(pair(super::revert_from(m, &mvar_id, &fvar_id)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.revertAll", boxed)]
    pub fn revert_all(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::revert_all(m, &mvar_id)
    }
}
