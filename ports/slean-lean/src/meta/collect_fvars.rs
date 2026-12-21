//! Port of Lean v4.37.0's `src/Lean/Meta/CollectFVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `CollectFVars.State.addDependencies` (the free variables
//! the collected ones' declarations mention, transitively) and `removeUnused`, and the `StateRefT`
//! entries `Expr.collectFVars` and `LocalDecl.collectFVars` (through IR's `CollectFVarsM`
//! handle, spec 016), whose bodies are `expr_collect_fvars` and `local_decl_collect_fvars`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::metavar_context::LocalInstance;
use lean_types::lean::util::collect_f_vars::State;
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::name::quick_cmp;

type R<T> = MetaResult<T>;

/// `e.collectFVars` on the state `s`: the instantiated expression's free variables.
pub fn expr_collect_fvars(m: &mut MetaM<'_>, e: Expr, s: State) -> State {
    let e = m.instantiate_mvars(e);
    crate::data::util::collect_fvars::collect_fvars(s, e)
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
        let Some(decl) = crate::meta::meta_basic::lctx_find(m.lctx(), &fvar_id).cloned() else {
            return Ok(s);
        };
        s = local_decl_collect_fvars(m, &decl, s);
    }
}

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
}

/// `mkFreshRevertedMVarAt lctx linsts ty kind userName` (Lean v4.38.0-rc2): a metavariable of
/// the local context `lctx` (a subprefix of the current one) reverting the free variables of
/// `ty` (and their dependencies) that `lctx` lacks, applied to the reverted ones that are not
/// let-variables: an application of type `ty`.
pub fn mk_fresh_reverted_mvar_at(
    m: &mut MetaM<'_>,
    lctx: &LocalContext,
    linsts: &LArray<LocalInstance>,
    ty: Expr,
    kind: u8,
    user_name: Name,
) -> R<Expr> {
    use lean_types::lean::util::collect_f_vars::StateApi as _;
    let ty = m.instantiate_mvars(ty);
    let cur_lctx = m.lctx().clone();
    let state = crate::data::util::collect_fvars::collect_fvars(
        crate::data::util::collect_fvars::inst_empty_collection_state(),
        ty.clone(),
    );
    let state = add_dependencies(m, state)?;
    let to_revert: Vec<Expr> = crate::meta::basic_misc::sort_fvar_ids(m, state.fvar_ids())
        .into_iter()
        .filter(|f| !crate::data::vocab::local_context::contains(lctx, f))
        .map(Expr::fvar)
        .collect();
    let ty2 = crate::meta::binding::mk_forall_fvars(
        m,
        &LArray::from_vec(to_revert.clone()),
        ty,
        false,
        true,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )?;
    let revert_args: Vec<Expr> = to_revert
        .into_iter()
        .filter(|x| {
            let id = crate::data::vocab::expr::fvar_id_bang(x);
            !crate::meta::meta_basic::lctx_find(&cur_lctx, &id)
                .is_some_and(|d| crate::data::vocab::local_context::is_let(d, false))
        })
        .collect();
    let n = revert_args.len();
    let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar_at(
        m,
        lctx.clone(),
        linsts.clone(),
        ty2,
        kind,
        user_name,
        lean_obj::Nat::small(n),
    );
    Ok(revert_args.into_iter().fold(mvar, Expr::app))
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
            lctx = crate::data::vocab::local_context::erase(lctx, fvar_id);
            local_insts = crate::data::vocab::metavar_context::local_instances_erase(
                local_insts,
                fvar_id.clone(),
            );
        }
    }
    new_vars.reverse();
    Ok((lctx, local_insts, new_vars))
}

/// The compiled entries.
pub mod exports {

    /// The handle's state moved out (the default left behind), so the update below is in place.
    fn take_state(m: &mut lean_types::monad::CollectFVarsM<'_>) -> State {
        let mut taken = None;
        m.state().update(|s| {
            taken = Some(s);
            crate::meta::imports::collect_fvars_state_default()
        });
        taken.unwrap_or_else(|| unreachable!())
    }

    /// `Expr.collectFVars e` (`StateRefT CollectFVars.State MetaM`): `instantiateMVars e`, then
    /// `modify fun used => Lean.collectFVars used e` (the body is [`super::expr_collect_fvars`]).
    #[lean_obj::lean_export("Lean.Expr.collectFVars", boxed)]
    pub fn expr_collect_fvars(
        m: &mut lean_types::monad::CollectFVarsM<'_>,
        e: Expr,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        let s = take_state(m);
        let s = super::expr_collect_fvars(m.inner_mut(), e, s);
        m.state().set(s);
        Ok(())
    }

    /// `LocalDecl.collectFVars localDecl`: its type, then (a let) its value
    /// ([`super::local_decl_collect_fvars`]).
    #[lean_obj::lean_export("Lean.LocalDecl.collectFVars", boxed)]
    pub fn local_decl_collect_fvars(
        m: &mut lean_types::monad::CollectFVarsM<'_>,
        decl: LocalDecl,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        let s = take_state(m);
        let s = super::local_decl_collect_fvars(m.inner_mut(), &decl, s);
        m.state().set(s);
        Ok(())
    }
    use super::*;
    use lean_types::Prod;

    #[lean_obj::lean_export("Lean.CollectFVars.State.addDependencies", boxed)]
    pub fn add_dependencies(m: &mut MetaM<'_>, s: State) -> R<State> {
        super::add_dependencies(m, s)
    }
    #[lean_obj::lean_export("Lean.Meta.removeUnused", boxed)]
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
