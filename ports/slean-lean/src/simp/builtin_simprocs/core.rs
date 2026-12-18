//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): `ite`/`dite` reduction on a decided condition
//! (`reduceIte`, `reduceDIte`, their `dsimp` versions) and disequalities of different constructors
//! (`reduceCtorEq`).

use super::*;
use crate::meta::basic::MetaOps as _;
use crate::meta::basic::TransparencyMode;
use lean_types::lean::declaration::{ConstantValApi as _, ConstructorVal, ConstructorValApi as _};
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi as _};

crate::static_name! {
    N_ITE = "ite";
    N_DITE = "dite";
    N_OF_EQ_TRUE = "of_eq_true";
    N_OF_EQ_FALSE = "of_eq_false";
    N_DECIDABLE_IS_TRUE = "Decidable.isTrue";
    N_DECIDABLE_IS_FALSE = "Decidable.isFalse";
    N_EQ = "Eq";
    N_H = "h";
}
// spec 036 FR4: `ite_cond_eq_{true,false}` / `dite_cond_eq_{true,false}` were renamed to
// `ite_eq_{left_of_eq_true,right_of_eq_false}` in v4.34.

crate::static_name! {
    N_ITE_EQ_LEFT = "ite_eq_left_of_eq_true";
    N_ITE_EQ_RIGHT = "ite_eq_right_of_eq_false";
    N_DITE_EQ_LEFT = "dite_eq_left_of_eq_true";
    N_DITE_EQ_RIGHT = "dite_eq_right_of_eq_false";
}

fn is_true(e: &Expr) -> bool {
    crate::meta::imports::expr_is_true(&e)
}

fn is_false(e: &Expr) -> bool {
    crate::meta::imports::expr_is_false(&e)
}

/// `let_expr f@c a₁ … aₙ ← e`: the head constant's universe levels and the arguments.
fn let_expr_levels(
    m: &mut SimpM<'_>,
    e: &Expr,
    c: &Name,
    n: usize,
) -> Option<(List<Level>, Vec<Expr>)> {
    // `f` is the head constant as `match_expr` reaches it (spec 027).
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(m.meta_m(), e);
    let (head, args) = crate::meta::expr_match::safe::spine(&e);
    crate::meta::expr_match::safe::app_of(&head, &args, c, n)?;
    let us = match head.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => return None,
    };
    Some((us, args))
}

fn mk_app5(f: Expr, a: &[Expr]) -> Expr {
    a.iter().fold(f, |f, x| Expr::app(f, x.clone()))
}

fn proof_of(m: &mut SimpM<'_>, r: &SimpResult) -> R<Expr> {
    crate::simp::types::result_get_proof(m.meta_m(), r)
}

/// The `Decidable` instance `i` reduced with default transparency (`whnfD i`), matched against its
/// constructors: `isTrue`'s (`true`) or `isFalse`'s (`false`) proof.
fn decided_ctor(m: &mut SimpM<'_>, i: &Expr) -> R<Option<(bool, Expr)>> {
    let d = m
        .meta_m()
        .with_transparency(TransparencyMode::Default, |m| m.whnf(i.clone()))?;
    // `match_expr (← whnfD i) with` as a `do` element: `instantiateMVarsIfMVarApp` first.
    let d = super::inst_if_mvar_app(m, &d);
    Ok(
        if let Some(args) = match_expr(&d, N_DECIDABLE_IS_TRUE.get(), 2) {
            Some((true, args[1].clone()))
        } else if let Some(args) = match_expr(&d, N_DECIDABLE_IS_FALSE.get(), 2) {
            Some((false, args[1].clone()))
        } else {
            None
        },
    )
}

fn ctor_name(v: &ConstructorVal) -> Name {
    v.to_constant_val().name().clone()
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `reduceIte`.
    #[lean_obj::builtin_simproc(
        decl = "reduceIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:15",
        keys = "c:ite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("reduceIte", monad = MetaSimpM, boxed)]
    pub fn reduce_ite(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        // The lemma names are v4.34's or v4.33's (`if_ge_4_34!`/`if_lt_4_34!` above, spec 036 FR4).
        let Some((us, args)) = let_expr_levels(m, &e, N_ITE.get(), 5) else {
            return Ok(scontinue());
        };
        let c = args[1].clone();
        let r = crate::simp::types::simp(m, c)?;
        if is_true(r.expr()) {
            let p = proof_of(m, &r)?;
            let pr = Expr::app(
                mk_app5(Expr::r#const(N_ITE_EQ_LEFT.get().clone(), us), &args),
                p,
            );
            return Ok(Step::visit(mk_result(args[3].clone(), Some(pr), true)));
        }
        if is_false(r.expr()) {
            let p = proof_of(m, &r)?;
            let pr = Expr::app(
                mk_app5(Expr::r#const(N_ITE_EQ_RIGHT.get().clone(), us), &args),
                p,
            );
            return Ok(Step::visit(mk_result(args[4].clone(), Some(pr), true)));
        }
        Ok(scontinue())
    }

    /// `reduceDIte`.
    #[lean_obj::builtin_simproc(
        decl = "reduceDIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:27",
        keys = "c:dite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("reduceDIte", monad = MetaSimpM, boxed)]
    pub fn reduce_dite(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        // The lemma names are v4.34's or v4.33's (`if_ge_4_34!`/`if_lt_4_34!` above, spec 036 FR4).
        let Some((us, args)) = let_expr_levels(m, &e, N_DITE.get(), 5) else {
            return Ok(scontinue());
        };
        let c = args[1].clone();
        let r = crate::simp::types::simp(m, c.clone())?;
        if is_true(r.expr()) {
            let pr = proof_of(m, &r)?;
            let h = Expr::app(Expr::app(mk_const(N_OF_EQ_TRUE.get()), c), pr.clone());
            let e_new = crate::data::vocab::expr2::head_beta(Expr::app(args[3].clone(), h));
            let pr_new = Expr::app(
                mk_app5(Expr::r#const(N_DITE_EQ_LEFT.get().clone(), us), &args),
                pr,
            );
            return Ok(Step::visit(mk_result(e_new, Some(pr_new), true)));
        }
        if is_false(r.expr()) {
            let pr = proof_of(m, &r)?;
            let h = Expr::app(Expr::app(mk_const(N_OF_EQ_FALSE.get()), c), pr.clone());
            let e_new = crate::data::vocab::expr2::head_beta(Expr::app(args[4].clone(), h));
            let pr_new = Expr::app(
                mk_app5(Expr::r#const(N_DITE_EQ_RIGHT.get().clone(), us), &args),
                pr,
            );
            return Ok(Step::visit(mk_result(e_new, Some(pr_new), true)));
        }
        Ok(scontinue())
    }

    /// `dreduceIte`.
    #[lean_obj::builtin_dsimproc(
        decl = "dreduceIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:45",
        keys = "c:ite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("dreduceIte", monad = MetaSimpM, boxed)]
    pub fn dreduce_ite(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if !m.simp_ctx().in_d_simp() {
            return Ok(dcontinue());
        }
        let Some(args) = let_expr_m(m, &e, N_ITE.get(), 5) else {
            return Ok(dcontinue());
        };
        let r = crate::simp::types::simp(m, args[1].clone())?;
        if is_true(r.expr()) || is_false(r.expr()) {
            return Ok(match decided_ctor(m, &args[2])? {
                Some((true, _)) => TransformStep::visit(args[3].clone()),
                Some((false, _)) => TransformStep::visit(args[4].clone()),
                None => dcontinue(),
            });
        }
        Ok(dcontinue())
    }

    /// `dreduceDIte`.
    #[lean_obj::builtin_dsimproc(
        decl = "dreduceDIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:72",
        keys = "c:dite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("dreduceDIte", monad = MetaSimpM, boxed)]
    pub fn dreduce_dite(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if !m.simp_ctx().in_d_simp() {
            return Ok(dcontinue());
        }
        let Some(args) = let_expr_m(m, &e, N_DITE.get(), 5) else {
            return Ok(dcontinue());
        };
        let c = args[1].clone();
        let i = args[2].clone();
        let r = crate::simp::types::simp(m, c.clone())?;
        if is_true(r.expr()) || is_false(r.expr()) {
            let branch = |b: &Expr, h: Expr| {
                TransformStep::visit(crate::data::vocab::expr2::head_beta(Expr::app(
                    b.clone(),
                    h,
                )))
            };
            return Ok(match decided_ctor(m, &i)? {
                Some((true, h)) => branch(&args[3], h),
                Some((false, h)) => branch(&args[4], h),
                None => dcontinue(),
            });
        }
        Ok(dcontinue())
    }

    /// `reduceCtorEq`.
    #[lean_obj::builtin_simproc(
        decl = "reduceCtorEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:88",
        keys = "c:Eq:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("reduceCtorEq", monad = MetaSimpM, boxed)]
    pub fn reduce_ctor_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        // `withReducibleAndInstances do let_expr Eq _ lhs rhs ← e | …`: the transparency does not
        // reach `instantiateMVarsIfMVarApp`, so the match runs first.
        let Some(args) = let_expr_m(m, &e, N_EQ.get(), 3) else {
            return Ok(scontinue());
        };
        let lhs = args[1].clone();
        let rhs = args[2].clone();
        m.meta_m()
            .with_transparency(TransparencyMode::Instances, |mm| {
                let l = crate::meta::dec_level::constructor_app_prime_q(mm, &lhs)?;
                let r = crate::meta::dec_level::constructor_app_prime_q(mm, &rhs)?;
                let (Some((c1, _)), Some((c2, _))) = (l, r) else {
                    return Ok(scontinue());
                };
                if ctor_name(&c1) == ctor_name(&c2) {
                    return Ok(scontinue());
                }
                mm.with_local_decl(
                    N_H.get().clone(),
                    lean_types::lean::expr::BinderInfo::Default,
                    e.clone(),
                    |mm, h| {
                        let nc = crate::meta::app_builder::exports::mk_no_confusion(
                            mm,
                            mk_const(N_FALSE.get()),
                            h.clone(),
                        )?;
                        let xs = LArray::from_vec(vec![h]);
                        let lam = crate::meta::imports::mk_lambda_fvars(
                            mm,
                            &xs,
                            nc,
                            false,
                            true,
                            false,
                            true,
                            lean_types::lean::expr::BinderInfo::Implicit,
                        )?;
                        let p = mm.with_transparency(TransparencyMode::Default, |mm| {
                            crate::meta::app_builder::mk_eq_false_prime(mm, lam)
                        })?;
                        Ok(Step::done(mk_result(
                            mk_const(N_FALSE.get()),
                            Some(p),
                            true,
                        )))
                    },
                )
            })
    }
}
