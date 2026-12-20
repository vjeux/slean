//! `Lean.Meta.Constructions.SparseCasesOnEq` (`Lean/Meta/Constructions/SparseCasesOnEq.lean`):
//! the `else_eq` theorem of a sparse `casesOn`, realized on demand.

use super::*;
use crate::meta::expr_match::safe::app_args;
use lean_types::lean::declaration::{ConstantValApi, TheoremVal, TheoremValApi};
use lean_types::lean::level::Level;
use lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfoApi;
use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;

crate::meta_match_name! {
    NAT = "Nat",
    NAT_HAS_NOT_BIT = "Lean.HasNotBit",
    IDX = "idx",
    HIDX = "hidx",
    H = "h",
}

/// `getSparseCasesOnEq sparseCasesOnName`: the name of the realized `else_eq` theorem.
pub fn get_sparse_cases_on_eq(m: &mut MetaM<'_>, sparse_cases_on_name: &Name) -> R<Name> {
    use lean_obj::Value;
    let thm_name = Name::str(
        sparse_cases_on_name.clone(),
        lean_obj::LString::new("else_eq"),
    );
    let (a, b) = (
        lean_obj::Shared::new(sparse_cases_on_name.clone()),
        lean_obj::Shared::new(thm_name.clone()),
    );
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        0,
        move |m, _| {
            realize(m, a.get(), b.get())
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(Value::into_obj)
        },
    );
    crate::meta::realize::exports::realize_const(
        m,
        sparse_cases_on_name.clone(),
        thm_name.clone(),
        k.into_obj(),
    )?;
    Ok(thm_name)
}

/// `getSparseCasesOnEq.realize sparseCasesOnName thmName`: proves and declares the theorem.
pub fn realize(m: &mut MetaM<'_>, sparse_cases_on_name: &Name, thm_name: &Name) -> R<()> {
    let info_q =
        crate::meta_match::constructions::sparse_cases_on::queries::get_sparse_cases_on_info(
            m.inner_mut(),
            sparse_cases_on_name.clone(),
        )?;
    let Some(cases_on_info) = info_q.get().cloned() else {
        return throw_error(
            m,
            m!(
                "mkSparseCasesOnEq: ",
                sparse_cases_on_name,
                " is not a sparse casesOn combinator"
            ),
        );
    };
    let info = get_const_val(m, sparse_cases_on_name)?;
    let us = list(
        vec_of(info.level_params())
            .into_iter()
            .map(Level::param)
            .collect(),
    );
    m.forall_telescope(info.r#type().clone(), false, |m, xs, _| {
        let xs = xs.to_vec();
        let other_alt = xs.last().cloned().unwrap_or_else(default_expr);
        let oat = infer_type(m, &other_alt)?;
        m.forall_telescope(oat, false, |m, hyps, _| {
            let hyp = hyps.first().cloned().unwrap_or_else(default_expr);
            let lhs = mk_app_n(mk_const(sparse_cases_on_name.clone(), us.clone()), &xs);
            let rhs = mk_app_n(other_alt.clone(), hyps);
            let eq = mk_eq(m, lhs, rhs)?;
            let val = mk_fresh_expr_synthetic_opaque_mvar(
                m,
                eq.clone(),
                crate::meta_match::names::anonymous(),
            )?;
            let mvar_id = mvar_id_of(&val);
            let hyp_type = infer_type(m, &hyp)?;
            let Some(a) = app_args(&hyp_type, NAT_HAS_NOT_BIT.get(), 2) else {
                let t = infer_type(m, &hyp)?;
                return throw_error(m, m!("mkSparseCasesOnEq: unexpected hyp type ", t));
            };
            let (mask, ctor_idx_app) = (a[0].clone(), a[1].clone());
            let mvar_id = crate::meta::meta_tactic::assert::exports::assert_ext(
                m,
                mvar_id,
                IDX.get().clone(),
                mk_const0(NAT.get()),
                ctor_idx_app,
                HIDX.get().clone(),
            )?;
            let r = crate::meta::meta_tactic::intro::exports::intro1p(m, mvar_id)?;
            let (ctor_idx_app, mvar_id) = (r.fst().clone(), r.snd().clone());
            let r = crate::meta::meta_tactic::intro::exports::intro1p(m, mvar_id)?;
            let (ctor_idx_app_eq, mvar_id) = (r.fst().clone(), r.snd().clone());
            m.with_mvar_context(&mvar_id, |m| {
                let hyp2_type = mk_app_n(
                    mk_const0(NAT_HAS_NOT_BIT.get()),
                    &[mask.clone(), mk_fvar(&ctor_idx_app)],
                );
                let hyp2_val = {
                    let v = mk_fresh_expr_synthetic_opaque_mvar(
                        m,
                        hyp2_type.clone(),
                        crate::meta_match::names::anonymous(),
                    )?;
                    let r = crate::meta::meta_tactic::subst::exports::subst_eq(
                        m,
                        mvar_id_of(&v),
                        ctor_idx_app_eq.clone(),
                        subst_empty(),
                    )?;
                    let (subst, hyp_mvar_id) = (r.fst().clone(), r.snd().clone());
                    assign(m, &hyp_mvar_id, expr_apply_fvar_subst(&subst, &hyp));
                    v
                };
                let r = crate::meta::meta_tactic::assert::exports::note(
                    m,
                    mvar_id.clone(),
                    H.get().clone(),
                    hyp2_val,
                    lean_types::Option::some(hyp2_type),
                )?;
                let (hyp2, mvar_id) = (r.fst().clone(), r.snd().clone());
                let major = xs
                    .get(small(cases_on_info.major_pos()))
                    .cloned()
                    .unwrap_or_else(default_expr);
                let subgoals = crate::tactic::meta::tactic::cases::exports::mvar_cases(
                    m,
                    mvar_id,
                    fvar_id_of(&major),
                    lean_obj::LArray::new(),
                    false,
                    lean_types::Option::none(),
                )?;
                for s in subgoals.iter() {
                    let s_mvar = s.to_induction_subgoal().mvar_id().clone();
                    m.with_mvar_context(&s_mvar, |m| {
                        let ctor_name = s
                            .ctor_name()
                            .get()
                            .cloned()
                            .unwrap_or_else(crate::meta_match::names::anonymous);
                        if cases_on_info
                            .insteresting_ctors()
                            .iter()
                            .any(|c| *c == ctor_name)
                        {
                            let subst0 = s.to_induction_subgoal().subst().clone();
                            let hyp = subst_get(&subst0, &hyp2);
                            let eqv = subst_get(&subst0, &ctor_idx_app_eq);
                            let r = crate::meta::meta_tactic::subst::exports::subst_eq(
                                m,
                                s_mvar.clone(),
                                fvar_id_of(&eqv),
                                subst_empty(),
                            )?;
                            let (subst, mvar_id) = (r.fst().clone(), r.snd().clone());
                            let hyp = expr_apply_fvar_subst(&subst, &hyp);
                            m.with_mvar_context(&mvar_id, |m| {
                                let ht = infer_type(m, &hyp)?;
                                let Some(prf) =
                                    crate::meta::small_utils::exports::refutable_has_not_bit_q(
                                        m, ht,
                                    )?
                                    .get()
                                    .cloned()
                                else {
                                    let ht = infer_type(m, &hyp)?;
                                    return throw_error(
                                        m,
                                        m!("mkSparseCasesOnEq: not refutable ", ht),
                                    );
                                };
                                let target = get_mvar_type(m, &mvar_id)?;
                                let v = crate::meta::app_builder::exports::mk_absurd(
                                    m,
                                    target,
                                    prf,
                                    hyp.clone(),
                                )?;
                                assign(m, &mvar_id, v);
                                Ok(())
                            })
                        } else {
                            crate::meta::meta_tactic::refl::exports::refl(m, s_mvar.clone(), true)
                                .map(drop)
                        }
                    })?;
                }
                let val = instantiate_mvars(m, val.clone());
                let mut fv = xs.clone();
                fv.extend(hyps.iter().cloned());
                let ty = mk_forall_fvars(m, &fv, eq.clone())?;
                let val = mk_lambda_fvars(m, &fv, val)?;
                add_decl(
                    m,
                    Declaration::thm_decl(TheoremVal::mk(
                        ConstantVal::mk(thm_name.clone(), info.level_params().clone(), ty),
                        val,
                        List::cons(thm_name.clone(), List::nil()),
                    )),
                )
            })
        })
    })
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.SparseCasesOnEq.0.Lean.Meta.getSparseCasesOnEq.realize",
        boxed
    )]
    pub fn realize(m: &mut MetaM<'_>, sparse_cases_on_name: Name, thm_name: Name) -> R<()> {
        super::realize(m, &sparse_cases_on_name, &thm_name)
    }

    /// `isName env n`: `n` is `p ++ else_eq` for a sparse `casesOn` `p` (the reserved-name
    /// predicate of the `else_eq` theorems).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.SparseCasesOnEq.0.Lean.Meta.isName",
        boxed
    )]
    pub fn is_name(env: lean_types::lean::environment::LeanEnvironment, n: Name) -> bool {
        use lean_types::init::prelude::NameView;
        match n.view() {
            NameView::Str { pre, str } if str.as_str() == "else_eq" => {
                crate::meta_match::constructions::sparse_cases_on::get_sparse_cases_on_info_core(
                    &env, pre,
                )
                .is_some()
            }
            _ => false,
        }
    }

    #[lean_obj::lean_export("Lean.Meta.getSparseCasesOnEq", boxed)]
    pub fn get_sparse_cases_on_eq(m: &mut MetaM<'_>, sparse_cases_on_name: Name) -> R<Name> {
        super::get_sparse_cases_on_eq(m, &sparse_cases_on_name)
    }
}
