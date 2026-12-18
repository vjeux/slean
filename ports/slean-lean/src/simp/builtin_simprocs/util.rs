//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Util.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): `evalPropStep`.

use super::*;

/// `evalPropStep p result`.
pub fn eval_prop_step(m: &mut SimpM<'_>, p: &Expr, result: bool) -> R<Step> {
    let d = crate::meta::app_builder::mk_decide(m.meta_m(), p.clone())?;
    let d_arg = crate::data::vocab::expr::app_arg_bang(&d);
    let (c, lemma, b) = if result {
        (N_TRUE.get(), N_EQ_TRUE_OF_DECIDE.get(), N_BOOL_TRUE.get())
    } else {
        (
            N_FALSE.get(),
            N_EQ_FALSE_OF_DECIDE.get(),
            N_BOOL_FALSE.get(),
        )
    };
    let refl = crate::meta::app_builder::mk_eq_refl(m.meta_m(), mk_const(b))?;
    let proof = Expr::app(
        Expr::app(Expr::app(mk_const(lemma), p.clone()), d_arg),
        refl,
    );
    Ok(Step::done(mk_result(mk_const(c), Some(proof), true)))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.Simp.evalPropStep p result`.
    #[lean_obj::lean_export("Lean.Meta.Simp.evalPropStep", monad = MetaSimpM, boxed, red_arg(x0, x1, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_prop_step(m: &mut SimpM<'_>, p: Expr, result: bool) -> R<Step> {
        super::eval_prop_step(m, &p, result)
    }

    /// The `SimpM Expr` action `mkNeProof`, run.
    fn run_proof(m: &mut SimpM<'_>, k: &lean_obj::Obj) -> R<Expr> {
        use lean_obj::Value as _;
        lean_obj::closure::Closure::cast_ref(k)
            .call(m, Vec::new())
            .map(Expr::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }

    /// `evalEqPropStep e eq mkNeProof`.
    #[lean_obj::lean_export("Lean.Meta.Simp.evalEqPropStep", monad = MetaSimpM, boxed)]
    pub fn eval_eq_prop_step(m: &mut SimpM<'_>, e: Expr, eq: bool, k: lean_obj::Obj) -> R<Step> {
        super::eval_eq_prop_step(m, &e, eq, |m| run_proof(m, &k))
    }

    /// `evalNePropStep e ne mkNeProof`.
    #[lean_obj::lean_export("Lean.Meta.Simp.evalNePropStep", monad = MetaSimpM, boxed)]
    pub fn eval_ne_prop_step(m: &mut SimpM<'_>, e: Expr, ne: bool, k: lean_obj::Obj) -> R<Step> {
        super::eval_ne_prop_step(m, &e, ne, |m| run_proof(m, &k))
    }
}

crate::static_name! {
    N_EQ_TRUE = "eq_true";
    N_EQ_FALSE = "eq_false";
    N_EQ_REFL = "Eq.refl";
    N_EQ_C = "Eq";
    N_NOT_NOT_INTRO = "not_not_intro";
}

/// `e.appFn!.appFn!.appArg!`, `e.appFn!.appArg!` and the universe of `@Eq.{u} α a b` / `@Ne.{u} α a b`.
fn eq_parts(e: &Expr) -> (Expr, Expr, Level) {
    let f = crate::data::vocab::expr::app_fn_bang(e);
    let ff = crate::data::vocab::expr::app_fn_bang(&f);
    let alpha = crate::data::vocab::expr::app_arg_bang(&ff);
    let a = crate::data::vocab::expr::app_arg_bang(&f);
    let head = crate::data::vocab::expr::app_fn_bang(&ff);
    // `constLevels!.head!`: `Eq`/`Ne` have one universe.
    let u = match head.view() {
        ExprView::Const { us, .. } => lean_types::ListApi::iter(us).next().cloned(),
        _ => None,
    }
    .unwrap_or_else(Level::zero);
    (alpha, a, u)
}

/// `evalEqPropStep e eq mkNeProof`.
pub fn eval_eq_prop_step(
    m: &mut SimpM<'_>,
    e: &Expr,
    eq: bool,
    mk_ne_proof: impl FnOnce(&mut SimpM<'_>) -> R<Expr>,
) -> R<Step> {
    let (alpha, a, u) = eq_parts(e);
    if eq {
        let refl = Expr::app(
            Expr::app(
                Expr::r#const(N_EQ_REFL.get().clone(), List::cons(u, List::nil())),
                alpha,
            ),
            a,
        );
        let proof = Expr::app(Expr::app(mk_const(N_EQ_TRUE.get()), e.clone()), refl);
        Ok(Step::done(mk_result(
            mk_const(N_TRUE.get()),
            Some(proof),
            true,
        )))
    } else {
        let ne_proof = mk_ne_proof(m)?;
        let proof = Expr::app(Expr::app(mk_const(N_EQ_FALSE.get()), e.clone()), ne_proof);
        Ok(Step::done(mk_result(
            mk_const(N_FALSE.get()),
            Some(proof),
            true,
        )))
    }
}

/// `evalNePropStep e ne mkNeProof`.
pub fn eval_ne_prop_step(
    m: &mut SimpM<'_>,
    e: &Expr,
    ne: bool,
    mk_ne_proof: impl FnOnce(&mut SimpM<'_>) -> R<Expr>,
) -> R<Step> {
    if ne {
        let ne_proof = mk_ne_proof(m)?;
        let proof = Expr::app(Expr::app(mk_const(N_EQ_TRUE.get()), e.clone()), ne_proof);
        Ok(Step::done(mk_result(
            mk_const(N_TRUE.get()),
            Some(proof),
            true,
        )))
    } else {
        let (alpha, a, u) = eq_parts(e);
        let us = List::cons(u, List::nil());
        let eq_prop = Expr::app(
            Expr::app(
                Expr::app(
                    Expr::r#const(N_EQ_C.get().clone(), us.clone()),
                    alpha.clone(),
                ),
                a.clone(),
            ),
            a.clone(),
        );
        let rfl = Expr::app(
            Expr::app(Expr::r#const(N_EQ_REFL.get().clone(), us), alpha),
            a,
        );
        let nn = Expr::app(Expr::app(mk_const(N_NOT_NOT_INTRO.get()), eq_prop), rfl);
        let proof = Expr::app(Expr::app(mk_const(N_EQ_FALSE.get()), e.clone()), nn);
        Ok(Step::done(mk_result(
            mk_const(N_FALSE.get()),
            Some(proof),
            true,
        )))
    }
}
