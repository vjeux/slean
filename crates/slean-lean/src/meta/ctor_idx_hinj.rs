//! Port of Lean v4.36.0's `src/Lean/Meta/CtorIdxHInj.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `mkHInjectiveTheorem?`, the theorem `T.ctorIdx.hinj` that equal
//! constructor indices of two (heterogeneously typed) values force their parameters and indices to
//! be equal, proved by repeated `intro`/`subst`/`rfl`. The reserved-name predicate and action
//! stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::app_builder::{mk_eq, mk_eq_heq};
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat};
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi as _, InductiveVal, InductiveValApi as _, TheoremVal,
    TheoremValApi as _,
};
use lean_types::lean::metavar_context::{MetavarDeclApi as _, MetavarKind};

type R<T> = MetaResult<T>;

crate::static_name! {
    N_X = "x";
    N_X_PRIME = "x'";
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn usize_of(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

fn fvar_id(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a telescope variable"),
    }
}

/// `withImplicitBinderInfos xs k`.
fn with_implicit_binder_infos<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let mut lctx = m.lctx().clone();
    for x in xs {
        lctx = crate::data::vocab::local_context::lctx_set_binder_info(
            lctx,
            fvar_id(x),
            BinderInfo::Implicit,
        );
    }
    m.with_lctx(lctx, k)
}

/// `withPrimedNames xs k`: the user names of `xs` get a `'` appended.
fn with_primed_names<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let mut lctx = m.lctx().clone();
    for decl in crate::meta::expr_def_eq::local_decls(&lctx.clone()) {
        let id = crate::data::vocab::local_context::fvar_id(&decl);
        if xs
            .iter()
            .any(|x| matches!(x.view(), ExprView::Fvar { fvar_id } if *fvar_id == id))
        {
            let n = slean_init::core_data::init::meta::defs::name_append_after(
                crate::data::vocab::local_context::user_name(&decl),
                LString::new("'"),
            );
            lctx = crate::data::vocab::local_context::lctx_set_user_name(lctx, id, n);
        }
    }
    m.with_lctx(lctx, k)
}

/// `repeatIntroSubstRefl mvarId`.
fn repeat_intro_subst_refl(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<()> {
    let mut mvar_id = mvar_id;
    loop {
        let ty = m.get_mvar_decl(&mvar_id)?.r#type().clone();
        if !ty.is_forall() {
            crate::meta::meta_tactic::refl::exports::refl(m, mvar_id, true)?;
            return Ok(());
        }
        let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
        let (h, g) = (r.fst().clone(), r.snd().clone());
        let r = crate::meta::meta_tactic::subst::exports::heq_to_eq(m, g, h, true)?;
        let (h, g) = (r.fst().clone(), r.snd().clone());
        let empty = lean_types::lean::meta::tactic::f_var_subst::FVarSubst::from_obj(
            lean_obj::Obj::boxed(0),
        );
        let r = crate::meta::meta_tactic::subst::exports::subst_eq(m, g, h, empty)?;
        mvar_id = r.snd().clone();
    }
}

/// `mkHInjectiveTheorem? thmName indVal`.
pub fn mk_hinjective_theorem_q(
    m: &mut MetaM<'_>,
    thm_name: &Name,
    ind: &InductiveVal,
) -> R<TheoremVal> {
    let cval = ind.to_constant_val().clone();
    let lps = cval.level_params().clone();
    let us: Vec<Level> = lps.iter().map(|p| Level::param(p.clone())).collect();
    let us = us
        .into_iter()
        .rev()
        .fold(List::nil(), |l, u| List::cons(u, l));
    let ind_name = cval.name().clone();
    let ctor_idx_name =
        crate::meta_match::constructions::ctor_idx::exports::mk_ctor_idx_name(ind_name.clone());
    let n = usize_of(ind.num_params()) + usize_of(ind.num_indices());
    let ty = cval.r#type().clone();
    let thm_type =
        m.forall_telescope_reducing_aux(ty.clone(), Some(n), false, false, |m, xs1, _| {
            let xs1 = xs1.to_vec();
            m.forall_telescope_reducing_aux(ty.clone(), Some(n), false, false, |m, xs2, _| {
                let xs2 = xs2.to_vec();
                with_implicit_binder_infos(m, &xs1.clone(), |m| {
                    with_implicit_binder_infos(m, &xs2.clone(), |m| {
                        with_primed_names(m, &xs2.clone(), |m| {
                            let t1 = app_n(Expr::r#const(ind_name.clone(), us.clone()), &xs1);
                            m.with_local_decl(
                                N_X.get().clone(),
                                BinderInfo::Default,
                                t1,
                                |m, x1| {
                                    let t2 =
                                        app_n(Expr::r#const(ind_name.clone(), us.clone()), &xs2);
                                    m.with_local_decl(
                                        N_X_PRIME.get().clone(),
                                        BinderInfo::Default,
                                        t2,
                                        |m, x2| {
                                            let mut a1s = xs1.clone();
                                            a1s.push(x1.clone());
                                            let mut a2s = xs2.clone();
                                            a2s.push(x2.clone());
                                            let c1 = app_n(
                                                Expr::r#const(ctor_idx_name.clone(), us.clone()),
                                                &a1s,
                                            );
                                            let c2 = app_n(
                                                Expr::r#const(ctor_idx_name.clone(), us.clone()),
                                                &a2s,
                                            );
                                            let mut thm_type = mk_eq(m, c1, c2)?;
                                            for (a1, a2) in a1s.iter().rev().zip(a2s.iter().rev()) {
                                                if crate::meta::infer_type::exports::is_proof(m, a1.clone())? {
                                                    continue;
                                                }
                                                let un =
                                                    crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar_id(a1))?;
                                                let name =
                                                    slean_init::core_data::init::meta::defs::name_append_after(
                                                        un,
                                                        LString::new("_eq"),
                                                    );
                                                let eq = mk_eq_heq(m, a1.clone(), a2.clone())?;
                                                thm_type = Expr::forall_e(
                                                    name,
                                                    eq,
                                                    thm_type,
                                                    BinderInfo::Default,
                                                );
                                            }
                                            let mut all = a1s.clone();
                                            all.extend(a2s.iter().cloned());
                                            crate::meta::imports::mk_forall_fvars(
                                                m,
                                                &LArray::from_vec(all),
                                                thm_type,
                                                false,
                                                true,
                                                true,
                                                BinderInfo::Implicit,
                                            )
                                        },
                                    )
                                },
                            )
                        })
                    })
                })
            })
        })?;
    let thm_val = crate::meta::imports::mk_fresh_expr_mvar(
        m,
        Some(thm_type.clone()),
        MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )?;
    let ExprView::Mvar { mvar_id } = thm_val.view() else {
        unreachable!("a fresh metavariable")
    };
    let r = crate::meta::meta_tactic::intro::exports::intro_n(
        m,
        mvar_id.clone(),
        Nat::small(2 * (n + 1)),
        List::nil(),
        false,
    )?;
    repeat_intro_subst_refl(m, r.snd().clone())?;
    let thm_val = m.instantiate_mvars(thm_val);
    Ok(TheoremVal::mk(
        ConstantVal::mk(thm_name.clone(), lps, thm_type),
        thm_val,
        List::cons(thm_name.clone(), List::nil()),
    ))
}

/// The compiled entries.
/// `mkCtorIdxHInjTheoremNameFor indName`: `indName.ctorIdx.hinj`.
pub fn mk_ctor_idx_hinj_theorem_name_for(ind_name: &Name) -> Name {
    let ctor_idx = Name::str(ind_name.clone(), lean_obj::LString::new("ctorIdx"));
    Name::str(ctor_idx, lean_obj::LString::new("hinj"))
}

pub mod exports {

    #[lean_obj::lean_export("Lean.Meta.mkCtorIdxHInjTheoremNameFor")]
    pub fn mk_ctor_idx_hinj_theorem_name_for(ind_name: Name) -> Name {
        super::mk_ctor_idx_hinj_theorem_name_for(&ind_name)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.CtorIdxHInj.0.Lean.Meta.mkHInjectiveTheorem?.repeatIntroSubstRefl",
        boxed
    )]
    pub fn repeat_intro_subst_refl(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<()> {
        super::repeat_intro_subst_refl(m, mvar_id)
    }
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.CtorIdxHInj.0.Lean.Meta.mkHInjectiveTheorem?",
        boxed
    )]
    pub fn mk_hinjective_theorem_q(
        m: &mut MetaM<'_>,
        thm_name: Name,
        ind: InductiveVal,
    ) -> R<TheoremVal> {
        super::mk_hinjective_theorem_q(m, &thm_name, &ind)
    }
}
