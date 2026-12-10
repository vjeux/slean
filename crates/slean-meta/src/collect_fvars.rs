//! Port of Lean v4.36.0's `src/Lean/Meta/CollectFVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `CollectFVars.State.addDependencies` (the free variables
//! the collected ones' declarations mention, transitively) and `removeUnused`. The `StateRefT`
//! entries (`Expr.collectFVars`, `LocalDecl.collectFVars`) stay compiled; their bodies are
//! `expr_collect_fvars` and `local_decl_collect_fvars` here.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_containers::TreeSetExt as _;
use lean_containers::name::quick_cmp;
use lean_obj::LArray;
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::metavar_context::LocalInstance;
use lean_types::lean::util::collect_f_vars::{State, StateApi as _};
use lean_types::prelude::*;
use slean_core::rt::views::*;

type R<T> = MetaResult<T>;

/// `e.collectFVars` on the state `s`: the instantiated expression's free variables.
pub fn expr_collect_fvars(m: &mut MetaM<'_>, e: Expr, s: State) -> State {
    let e = m.instantiate_mvars(e);
    slean_data::util::collect_fvars::collect_fvars(s, e)
}

/// `localDecl.collectFVars` on the state `s`.
pub fn local_decl_collect_fvars(m: &mut MetaM<'_>, decl: &LocalDecl, s: State) -> State {
    match decl.view() {
        LocalDeclView::Cdecl { r#type, .. } => expr_collect_fvars(m, r#type.clone(), s),
        LocalDeclView::Ldecl { r#type, value, .. } => {
            let s = expr_collect_fvars(m, r#type.clone(), s);
            expr_collect_fvars(m, value.clone(), s)
        }
        _ => s,
    }
}

/// `s.addDependencies`.
pub fn add_dependencies(m: &mut MetaM<'_>, s: State) -> R<State> {
    let mut s = s;
    let mut i = 0;
    loop {
        let Some(fvar_id) = s.fvar_ids().get(i).cloned() else {
            return Ok(s);
        };
        i += 1;
        let Some(decl) = lc::local_context::find_q(m.lctx().clone(), fvar_id)
            .get()
            .cloned()
        else {
            return Ok(s);
        };
        s = local_decl_collect_fvars(m, &decl, s);
    }
}

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
}

/// `removeUnused vars used`.
pub fn remove_unused(
    m: &mut MetaM<'_>,
    vars: &[Expr],
    used: State,
) -> R<(LocalContext, LArray<LocalInstance>, Vec<Expr>)> {
    let mut local_insts = m.local_instances().clone();
    let mut lctx = m.lctx().clone();
    let mut new_vars = Vec::new();
    let mut used = used;
    for var in vars.iter().rev() {
        let ExprView::Fvar { fvar_id } = var.view() else {
            // `var.fvarId!` on a non-variable panics in Lean; it is never reached by callers.
            continue;
        };
        if used.fvar_set().contains(fvar_cmp, fvar_id) {
            let var_type = m.infer_type(var.clone())?;
            used = expr_collect_fvars(m, var_type, used);
            new_vars.push(var.clone());
        } else {
            lctx = lc::local_context::erase(lctx, fvar_id);
            local_insts = lc::metavar_context::erase(local_insts, fvar_id.clone());
        }
    }
    new_vars.reverse();
    Ok((lctx, local_insts, new_vars))
}

/// The compiled entries.
pub mod exports {
    use super::*;
    use lean_types::Prod;

    pub fn add_dependencies(m: &mut MetaM<'_>, s: State) -> R<State> {
        super::add_dependencies(m, s)
    }
    pub fn remove_unused(
        m: &mut MetaM<'_>,
        vars: &LArray<Expr>,
        used: State,
    ) -> R<Prod<LocalContext, Prod<LArray<LocalInstance>, LArray<Expr>>>> {
        let vs: Vec<Expr> = vars.iter().cloned().collect();
        let (lctx, insts, nv) = super::remove_unused(m, &vs, used)?;
        Ok(Prod::new(lctx, Prod::new(insts, LArray::from_vec(nv))))
    }
}
