//! `Lean.Meta.Tactic.Cleanup` (`Lean/Meta/Tactic/Cleanup.lean`): `MVarId.cleanup`, which drops
//! the hypotheses irrelevant to the target.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{check_not_assigned, get_tag, get_type};
use crate::tactic::names;
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::metavar_context::{LocalInstanceApi, MetavarKind};
use lean_types::monad::MetaM;
use slean_leanobj::fx::FxHashSet;
use std::collections::HashSet;

static NAME_CLEANUP: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CLEANUP.set(names::simple("cleanup"));
}

fn decl_parts(d: &LocalDecl) -> (FVarId, Expr, Option<Expr>) {
    match d.view() {
        LocalDeclView::Cdecl {
            fvar_id, r#type, ..
        } => (fvar_id.clone(), r#type.clone(), None),
        // `value?` (`allowNondep := false`): a nondependent `let` has none.
        LocalDeclView::Ldecl {
            fvar_id,
            r#type,
            value,
            nondep,
            ..
        } => (
            fvar_id.clone(),
            r#type.clone(),
            (!nondep).then(|| value.clone()),
        ),
        _ => unreachable!(),
    }
}

/// The free variables of `e` (`e.collectFVars`, Lean/Util/CollectFVars.lean): a subterm without
/// free variables is skipped, and every other subterm is visited once (`visitedExpr`), so a term
/// that shares its subterms costs its size as a graph, not as a tree. Each variable is reported
/// once per distinct `fvar` node met; the caller's `addUsedFVar` ignores the repeats.
fn collect_fvars(e: &Expr, out: &mut Vec<FVarId>) {
    let mut visited = FxHashSet::default();
    collect_fvars_in(e, &mut visited, out);
}

fn collect_fvars_in(e: &Expr, visited: &mut FxHashSet<usize>, out: &mut Vec<FVarId>) {
    use lean_types::Value as _;
    use lean_types::expr_data::ExprDataApi;
    if !e.has_fvar() || !visited.insert(e.as_obj().addr()) {
        return;
    }
    match e.view() {
        ExprView::Fvar { fvar_id } => out.push(fvar_id.clone()),
        ExprView::App { r#fn, arg } => {
            collect_fvars_in(r#fn, visited, out);
            collect_fvars_in(arg, visited, out);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            collect_fvars_in(binder_type, visited, out);
            collect_fvars_in(body, visited, out);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            collect_fvars_in(r#type, visited, out);
            collect_fvars_in(value, visited, out);
            collect_fvars_in(body, visited, out);
        }
        ExprView::Mdata { expr, .. } => collect_fvars_in(expr, visited, out),
        ExprView::Proj { r#struct, .. } => collect_fvars_in(r#struct, visited, out),
        _ => {}
    }
}

/// The used set and its "changed" flag (`StateRefT (Bool × FVarIdSet) MetaM`). Membership is
/// all the algorithm reads, so the set's order does not matter.
struct Used {
    changed: bool,
    set: HashSet<FVarId>,
}

fn add_used_fvars(m: &mut MetaM<'_>, s: &mut Used, e: Expr) -> MetaResult<()> {
    let e = m.instantiate_mvars(e);
    let mut fvars = Vec::new();
    collect_fvars(&e, &mut fvars);
    for f in fvars {
        add_used_fvar(m, s, &f)?;
    }
    Ok(())
}

fn add_deps(m: &mut MetaM<'_>, s: &mut Used, f: &FVarId) -> MetaResult<()> {
    let d = m.get_fvar_decl(f)?;
    let (_, ty, val) = decl_parts(&d);
    add_used_fvars(m, s, ty)?;
    if let Some(v) = val {
        add_used_fvars(m, s, v)?;
    }
    Ok(())
}

fn add_used_fvar(m: &mut MetaM<'_>, s: &mut Used, f: &FVarId) -> MetaResult<()> {
    if !s.set.contains(f) {
        s.changed = true;
        s.set.insert(f.clone());
        add_deps(m, s, f)?;
    }
    Ok(())
}

/// `collectPropsStep`: propositions (and `let` values) that mention a used variable.
fn collect_props_step(m: &mut MetaM<'_>, s: &mut Used) -> MetaResult<()> {
    let lctx = m.lctx();
    for d in calls::lctx_decls(&lctx) {
        let (f, ty, val) = decl_parts(&d);
        if s.set.contains(&f) {
            continue;
        }
        if calls::is_prop(m, ty.clone())? && calls::depends_on_fvar_set(m, &ty, &s.set)? {
            add_used_fvar(m, s, &f)?;
        }
        if let Some(v) = val {
            if calls::depends_on_fvar_set(m, &v, &s.set)? {
                add_used_fvar(m, s, &f)?;
            }
        }
    }
    Ok(())
}

/// `cleanupCore mvarId toPreserve indirectProps`.
pub fn cleanup_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    to_preserve: &[FVarId],
    indirect_props: bool,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_CLEANUP.get())?;
        let mut s = Used {
            changed: false,
            set: HashSet::new(),
        };
        let target = get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(target);
        add_used_fvars(m, &mut s, target)?;
        for f in to_preserve {
            add_used_fvar(m, &mut s, f)?;
        }
        if indirect_props {
            loop {
                s.changed = false;
                collect_props_step(m, &mut s)?;
                if !s.changed {
                    break;
                }
            }
        }
        let mut lctx = m.lctx().clone();
        for d in calls::lctx_decls(&lctx.clone()) {
            let (f, _, _) = decl_parts(&d);
            if !s.set.contains(&f) {
                lctx = calls::lctx_erase(lctx, &f);
            }
        }
        let local_insts: Vec<_> = m
            .local_instances()
            .iter()
            .filter(|inst| match inst.fvar().view() {
                ExprView::Fvar { fvar_id } => s.set.contains(fvar_id),
                _ => false,
            })
            .cloned()
            .collect();
        let ty = get_type(m, mvar_id)?;
        let ty = m.instantiate_mvars(ty);
        let tag = get_tag(m, mvar_id)?;
        let mvar_new = calls::mk_fresh_expr_mvar_at(
            m,
            lctx,
            LArray::from_vec(local_insts),
            ty,
            MetavarKind::SyntheticOpaque,
            tag,
        )?;
        calls::assign(m, mvar_id, mvar_new.clone());
        match mvar_new.view() {
            ExprView::Mvar { mvar_id } => Ok(mvar_id.clone()),
            _ => unreachable!("a metavariable"),
        }
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.cleanup", boxed)]
    pub fn cleanup(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        to_preserve: LArray<FVarId>,
        indirect_props: bool,
    ) -> MetaResult<MVarId> {
        cleanup_core(m, mvar_id, to_preserve, indirect_props)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cleanup.0.Lean.Meta.cleanupCore", boxed)]
    pub fn cleanup_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        to_preserve: LArray<FVarId>,
        indirect_props: bool,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        let keep: Vec<FVarId> = to_preserve.iter().cloned().collect();
        super::cleanup_core(m, &mvar_id, &keep, indirect_props)
    }
}
