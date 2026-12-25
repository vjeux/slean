//! `Lean.Meta.Tactic.Generalize` (`Lean/Meta/Tactic/Generalize.lean`): `generalize` (several
//! terms at once, with optional equations) and `generalizeHyp` (within hypotheses too).

use crate::core::rt::message::indent_expr;
use crate::data::vocab::expr::mvar_id_bang as mvar_id_of;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::fvar_subst;
use crate::meta::meta_tactic::{intro, revert};
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar, throw_tactic_ex,
};
use crate::tactic::calls;
use crate::tactic::names;
use lean_obj::LeanStatic;
use lean_types::expr_data::ExprDataApi;
use lean_types::init::meta_types::{Occurrences, OccurrencesApi};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, FVarId, MVarId};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::generalize::{GeneralizeArg, GeneralizeArgApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_GENERALIZE: LeanStatic<Name> = LeanStatic::new();
static NAME_X: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_GENERALIZE.set(names::simple("generalize"));
    NAME_X.set(names::simple("x"));
}

/// `kabstract type e` (all occurrences) at transparency `t`.
fn kabstract_at(m: &mut MetaM<'_>, t: TransparencyMode, ty: Expr, e: Expr) -> MetaResult<Expr> {
    m.with_transparency(t, |m| {
        crate::meta::kabstract::exports::kabstract(m, ty, e, Occurrences::all())
    })
}

/// `generalizeCore mvarId args transparency`: abstracts the arguments' terms (by `kabstract`)
/// into new variables, with an equation `h : e = x` (or `HEq`) for each argument that names one.
fn generalize_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    args: &[GeneralizeArg],
    transparency: TransparencyMode,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_GENERALIZE.get())?;
        let tag = get_tag(m, mvar_id)?;
        let target = get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(target);
        // `go i`: the types from the first argument to the last, then the rest from the last to the first.
        let mut terms = Vec::with_capacity(args.len());
        for arg in args {
            let e = m.instantiate_mvars(arg.expr().clone());
            let e_type = m.infer_type(e.clone())?;
            terms.push((arg, e, m.instantiate_mvars(e_type)));
        }
        let mut target_new = target;
        for (arg, e, e_type) in terms.into_iter().rev() {
            let x_name = match arg.x_name_q().get() {
                Some(n) => n.clone(),
                None => calls::mk_fresh_user_name(m, NAME_X.get().clone())?,
            };
            let body = kabstract_at(m, transparency, target_new, e)?;
            target_new = Expr::forall_e(x_name, e_type, body, BinderInfo::Default);
        }
        if !calls::is_type_correct(m, target_new.clone())? {
            let msg = m!("result is not type correct", indent_expr(&target_new));
            return throw_tactic_ex(m, NAME_GENERALIZE.get(), mvar_id, Some(&msg));
        }
        let es: Vec<Expr> = args.iter().map(|a| a.expr().clone()).collect();
        if !args.iter().any(|a| a.h_name_q().get().is_some()) {
            let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(m, target_new, tag)?;
            calls::assign(
                m,
                mvar_id,
                crate::tactic::expr_util::mk_app_n(mvar_new.clone(), es),
            );
            return intro::intro_np(m, &mvar_id_of(&mvar_new), args.len());
        }
        let n = args.len();
        let (rfls, target_new) =
            m.forall_telescope_aux_aux(false, Some(n), target_new, false, false, |m, xs, ty| {
                let mut rfls = Vec::new();
                let mut hyps = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    let arg = &args[i];
                    let Some(h_name) = arg.h_name_q().get().cloned() else {
                        continue;
                    };
                    let x_type = m.infer_type(x.clone())?;
                    let e = m.instantiate_mvars(arg.expr().clone());
                    let e_type = m.infer_type(e.clone())?;
                    let e_type = m.instantiate_mvars(e_type);
                    let (h_type, r) = if m.is_def_eq(x_type, e_type)? {
                        (
                            calls::mk_eq(m, e.clone(), x.clone())?,
                            calls::mk_eq_refl(m, e)?,
                        )
                    } else {
                        (
                            calls::mk_heq(m, e.clone(), x.clone())?,
                            calls::mk_heq_refl(m, e)?,
                        )
                    };
                    rfls.push(r);
                    hyps.push((h_name, h_type));
                }
                let ty = hyps.into_iter().rev().fold(ty, |body, (h_name, h_type)| {
                    Expr::forall_e(h_name, h_type, body, BinderInfo::Default)
                });
                let ty = calls::mk_forall_fvars(m, xs, ty)?;
                Ok((rfls, ty))
            })?;
        let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(m, target_new, tag)?;
        let num_rfls = rfls.len();
        let app = crate::tactic::expr_util::mk_app_n(
            crate::tactic::expr_util::mk_app_n(mvar_new.clone(), es),
            rfls,
        );
        calls::assign(m, mvar_id, app);
        intro::intro_np(m, &mvar_id_of(&mvar_new), args.len() + num_rfls)
    })
}

/// `mvarId.generalize args transparency`.
pub fn generalize(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    args: &[GeneralizeArg],
    transparency: TransparencyMode,
) -> MetaResult<(Vec<FVarId>, MVarId)> {
    generalize_core(m, mvar_id, args, transparency)
}

/// `mvarId.generalizeHyp args hyps fvarSubst transparency`: `generalize`, after reverting the
/// hypotheses in which some term occurs.
pub fn generalize_hyp(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    args: &[GeneralizeArg],
    hyps: &[FVarId],
    fvar_subst: FVarSubst,
    transparency: TransparencyMode,
) -> MetaResult<(FVarSubst, Vec<FVarId>, MVarId)> {
    if hyps.is_empty() {
        let (vars, g) = generalize(m, mvar_id, args, transparency)?;
        return Ok((fvar_subst, vars, g));
    }
    let mut args2 = Vec::new();
    for a in args {
        let e = m.instantiate_mvars(a.expr().clone());
        args2.push(a.clone().with_expr(e));
    }
    let mut kept = Vec::new();
    for h in hyps {
        let ty = m.get_fvar_decl(h)?;
        let ty = decl_type(&ty);
        let ty = m.instantiate_mvars(ty);
        let mut any = false;
        for a in &args2 {
            if kabstract_at(m, transparency, ty.clone(), a.expr().clone())?.loose_bvar_range() > 0 {
                any = true;
                break;
            }
        }
        if any {
            kept.push(h.clone());
        }
    }
    let (reverted, g) = revert::revert(m, mvar_id, &kept, true, false)?;
    let (new_vars, g) = generalize(m, &g, &args2, transparency)?;
    let (reintros, g) = intro::intro_np(m, &g, reverted.len())?;
    let mut s = fvar_subst;
    for (h, r) in reverted.iter().zip(reintros.iter()) {
        s = fvar_subst::insert(s, h.clone(), Expr::fvar(r.clone()));
    }
    Ok((s, new_vars, g))
}

fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> Expr {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    use lean_types::Prod;

    #[lean_obj::lean_export("Lean.MVarId.generalize", boxed, repr(x2 = u8))]
    pub fn generalize(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        args: LArray<GeneralizeArg>,
        transparency: TransparencyMode,
    ) -> MetaResult<Prod<LArray<FVarId>, MVarId>> {
        let args: Vec<GeneralizeArg> = args.iter().cloned().collect();
        let (vars, g) = super::generalize(m, &mvar_id, &args, transparency)?;
        Ok(Prod::new(LArray::from_vec(vars), g))
    }

    #[lean_obj::lean_export("Lean.MVarId.generalizeHyp", boxed, repr(x4 = u8))]
    pub fn generalize_hyp(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        args: LArray<GeneralizeArg>,
        hyps: &LArray<FVarId>,
        fvar_subst: FVarSubst,
        transparency: TransparencyMode,
    ) -> MetaResult<Prod<FVarSubst, Prod<LArray<FVarId>, MVarId>>> {
        let args: Vec<GeneralizeArg> = args.iter().cloned().collect();
        let hyps: Vec<FVarId> = hyps.iter().cloned().collect();
        let (s, vars, g) =
            super::generalize_hyp(m, &mvar_id, &args, &hyps, fvar_subst, transparency)?;
        Ok(Prod::new(s, Prod::new(LArray::from_vec(vars), g)))
    }
}
