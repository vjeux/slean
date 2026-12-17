//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/EqResolution.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): equality resolution, `∀ x y, f x = f (g y y) → g x y = y` to
//! `∀ y, g (g y y) y = y`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::grind::handles::Res;
use crate::grind::meta_calls::mk_eq_refl;
use crate::grind::meta_calls::{infer_type, is_def_eq};
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_containers::{HashSetExt, PersistentHashMapExt};
use lean_obj::LArray;
use lean_types::expr_data::ExprDataApi;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

name! {
    EQ = "Eq",
    FALSE = "False",
    H = "h",
}

fn mvar_id(e: &Expr) -> &MVarId {
    let ExprView::Mvar { mvar_id } = e.view() else {
        unreachable!("forallMetaTelescope creates metavariables");
    };
    mvar_id
}

/// `forallMetaTelescopeReducingAndUnfoldingNot prop` (private): `¬ p` read as `p → False`.
fn forall_meta_telescope_reducing_and_unfolding_not(
    m: &mut MetaM<'_>,
    prop: Expr,
) -> Res<(Vec<Expr>, Expr)> {
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
        m,
        prop,
        LOption::none(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let mut ms: Vec<Expr> = r.fst().iter().cloned().collect();
    let ty = r.snd().snd().clone();
    if let Some(p) = crate::meta::match_util::exports::match_not_q(m, ty.clone())?
        .get()
        .cloned()
    {
        let mv = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
            m,
            LOption::some(p),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            lean_types::init::prelude::Name::anonymous(),
        )?;
        ms.push(mv);
        return Ok((ms, Expr::r#const(FALSE.get().clone(), List::nil())));
    }
    Ok((ms, ty))
}

/// `TopSort.State`.
struct TopSort {
    temp_mark: HashSet<Expr>,
    perm_mark: HashSet<Expr>,
    result: Vec<Expr>,
}

/// `visit m` of `topsortMVars?`; `None` is the `failure` of a cycle.
fn visit(m: &mut MetaM<'_>, ms: &[Expr], st: &mut TopSort, mv: &Expr) -> Res<Option<()>> {
    if st.perm_mark.contains(mv) {
        return Ok(Some(()));
    }
    if st.temp_mark.contains(mv) {
        return Ok(None);
    }
    st.temp_mark = std::mem::replace(&mut st.temp_mark, HashSet::empty()).insert(mv.clone());
    if visit_type_of(m, ms, st, mv)?.is_none() {
        return Ok(None);
    }
    st.result.push(mv.clone());
    st.perm_mark = std::mem::replace(&mut st.perm_mark, HashSet::empty()).insert(mv.clone());
    Ok(Some(()))
}

/// `visitTypeOf m` of `topsortMVars?`: `type.forEach'` (each structurally new subterm once,
/// function before argument) visiting the metavariables of `ms`.
fn visit_type_of(m: &mut MetaM<'_>, ms: &[Expr], st: &mut TopSort, mv: &Expr) -> Res<Option<()>> {
    let ty = infer_type(m, mv.clone())?;
    let ty = m.instantiate_mvars(ty);
    let mut cache: HashSet<Expr> = HashSet::empty();
    for_each(m, ms, st, &mut cache, &ty)
}

fn for_each(
    m: &mut MetaM<'_>,
    ms: &[Expr],
    st: &mut TopSort,
    cache: &mut HashSet<Expr>,
    e: &Expr,
) -> Res<Option<()>> {
    if cache.contains(e) {
        return Ok(Some(()));
    }
    let descend = if e.has_expr_mvar() {
        if matches!(e.view(), ExprView::Mvar { .. })
            && ms
                .iter()
                .any(|x| lean_glue::instances::lean_expr_eqv(x.obj(), e.obj()))
            && visit(m, ms, st, e)?.is_none()
        {
            return Ok(None);
        }
        true
    } else {
        false
    };
    if descend {
        let children: Vec<Expr> = match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                vec![binder_type.clone(), body.clone()]
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => vec![r#type.clone(), value.clone(), body.clone()],
            ExprView::App { r#fn, arg } => vec![r#fn.clone(), arg.clone()],
            ExprView::Mdata { expr, .. } => vec![expr.clone()],
            ExprView::Proj { r#struct, .. } => vec![r#struct.clone()],
            _ => vec![],
        };
        for c in children {
            if for_each(m, ms, st, cache, &c)?.is_none() {
                return Ok(None);
            }
        }
    }
    *cache = std::mem::replace(cache, HashSet::empty()).insert(e.clone());
    Ok(Some(()))
}

/// `topsortMVars? ms` (private): `ms` ordered so that each comes after the metavariables of its
/// type; `None` on a cycle.
fn topsort_mvars_q(m: &mut MetaM<'_>, ms: &[Expr]) -> Res<Option<Vec<Expr>>> {
    let mut st = TopSort {
        temp_mark: HashSet::empty(),
        perm_mark: HashSet::empty(),
        result: Vec::new(),
    };
    for mv in ms {
        if visit(m, ms, &mut st, mv)?.is_none() {
            return Ok(None);
        }
    }
    Ok(Some(st.result))
}

fn is_assigned(m: &MetaM<'_>, id: &MVarId) -> bool {
    m.get_expr_mvar_assignment(id).is_some()
}

/// `eqResCore prop proof` (private).
fn eq_res_core(m: &mut MetaM<'_>, prop: Expr, proof: Expr) -> Res<Option<(Expr, Expr)>> {
    m.with_new_mctx_depth(false, |m| {
        let (ms, ty) = forall_meta_telescope_reducing_and_unfolding_not(m, prop)?;
        if ms.is_empty() {
            return Ok(None);
        }
        let mut progress = false;
        for mv in &ms {
            let t = infer_type(m, mv.clone())?;
            let t = m.instantiate_mvars(t);
            let (head, args) = spine(&t);
            let Some([_, lhs, rhs]) = app_of(&head, &args, EQ.get(), 3) else {
                continue;
            };
            if is_def_eq(m, lhs.clone(), rhs.clone())? {
                let refl = mk_eq_refl(m, lhs.clone())?;
                if !crate::meta::expr_def_eq::exports::checked_assign_impl(
                    m,
                    mvar_id(mv).clone(),
                    refl,
                )? {
                    return Ok(None);
                }
                progress = true;
            }
        }
        if !progress {
            return Ok(None);
        }
        let delayed = m.with_mctx_ref(|mctx| {
            ms.iter()
                .any(|mv| mctx.d_assignment().contains(mvar_id(mv)))
        });
        if delayed {
            return Ok(None);
        }
        let prop2 = m.instantiate_mvars(ty);
        let proof2 = m.instantiate_mvars(ms.iter().cloned().fold(proof, Expr::app));
        let unassigned: Vec<Expr> = ms
            .iter()
            .filter(|mv| !is_assigned(m, mvar_id(mv)))
            .cloned()
            .collect();
        let Some(sorted) = topsort_mvars_q(m, &unassigned)? else {
            return Ok(None);
        };
        let xs = LArray::from_vec(sorted);
        let prop2 = crate::meta::binding::exports::mk_forall_fvars(
            m,
            &xs,
            prop2,
            false,
            true,
            true,
            BinderInfo::Default,
        )?;
        let proof2 = crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &xs,
            proof2,
            false,
            true,
            false,
            true,
            BinderInfo::Implicit,
        )?;
        Ok(Some((prop2, proof2)))
    })
}

/// `eqResolution prop`: `(prop', proof : prop → prop')` with the equality hypotheses resolved.
#[lean_obj::lean_export("Lean.Meta.Grind.eqResolution", boxed)]
pub fn eq_resolution(m: &mut MetaM<'_>, prop: Expr) -> Res<LOption<Prod<Expr, Expr>>> {
    m.with_local_decl(
        H.get().clone(),
        BinderInfo::Default,
        prop.clone(),
        |m, h| {
            let Some((prop2, proof2)) = eq_res_core(m, prop, h.clone())? else {
                return Ok(LOption::none());
            };
            let proof2 = crate::meta::binding::exports::mk_lambda_fvars(
                m,
                &LArray::from_vec(vec![h]),
                proof2,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            Ok(LOption::some(Prod::new(prop2, proof2)))
        },
    )
}
