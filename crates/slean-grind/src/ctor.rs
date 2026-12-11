//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Ctor.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): two equal constructor applications: the injectivity equalities of
//! one constructor, or the contradiction of two.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::handles::{Res, core, meta, report_issue, sym, throw_error};
use lean_calls::lean::environment::{
    contains as env_contains, contains_on_branch, environment_find_q_,
};
use lean_calls::lean::expr::get_forall_arity;
use lean_calls::lean::meta::app_builder::{
    mk_app_opt_m, mk_eq, mk_expected_prop_hint, mk_expected_type_hint, mk_h_eq, mk_no_confusion,
};
use lean_calls::lean::meta::basic::{infer_type, is_def_eq_d, is_level_def_eq, whnf_d};
use lean_calls::lean::meta::injective::{
    get_ctor_app_indices_q, mk_h_injective_theorem_name_for, mk_injective_theorem_name_for,
};
use lean_calls::lean::meta::sym::sym_m::get_false_expr;
use lean_calls::lean::meta::tactic::grind::simp::preprocess_light;
use lean_calls::lean::meta::tactic::grind::types::{
    add_new_raw_fact, close_goal, grind_get_generation, grind_internalize, mk_eq_proof, push_eq,
    push_h_eq,
};
use lean_calls::lean::reserved_name_action::execute_reserved_name_action;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use lean_types::lean::meta::tactic::grind::types::{EMatchDiagSource, SplitSource};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::MetaOps;
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;

name! {
    AND = "And",
    EQ = "Eq",
    HEQ = "HEq",
}

/// `propagateInjEqs eqs proof generation` (private): the equalities of an injectivity theorem's
/// conjunction.
fn propagate_inj_eqs(g: &mut GoalM<'_>, eqs: &Expr, proof: Expr, generation: &Nat) -> Res<()> {
    let (head, args) = spine(eqs);
    if let Some([left, right]) = app_of(&head, &args, AND.get(), 2) {
        let (left, right) = (left.clone(), right.clone());
        propagate_inj_eqs(
            g,
            &left,
            Expr::proj(AND.get().clone(), Nat::small(0), proof.clone()),
            generation,
        )?;
        return propagate_inj_eqs(
            g,
            &right,
            Expr::proj(AND.get().clone(), Nat::small(1), proof),
            generation,
        );
    }
    let heq = if let Some([_, lhs, rhs]) = app_of(&head, &args, EQ.get(), 3) {
        Some((lhs.clone(), rhs.clone(), false))
    } else if let Some([_, lhs, _, rhs]) = app_of(&head, &args, HEQ.get(), 4) {
        Some((lhs.clone(), rhs.clone(), true))
    } else {
        None
    };
    let Some((lhs, rhs, is_heq)) = heq else {
        return report_issue(
            g,
            m!(
                "unexpected injectivity theorem result type",
                indent_expr(eqs)
            ),
        );
    };
    let lhs = preprocess_light(g, lhs)?;
    let rhs = preprocess_light(g, rhs)?;
    grind_internalize(g, lhs.clone(), generation.clone(), LOption::none())?;
    grind_internalize(g, rhs.clone(), generation.clone(), LOption::none())?;
    if is_heq {
        let t = mk_h_eq(meta(g), lhs.clone(), rhs.clone())?;
        push_h_eq(g, lhs, rhs, mk_expected_prop_hint(proof, t))?;
    } else {
        let t = mk_eq(meta(g), lhs.clone(), rhs.clone())?;
        push_eq(g, lhs, rhs, mk_expected_prop_hint(proof, t))?;
    }
    Ok(())
}

/// `e.getAppFn` and `e.getAppArgs`.
fn app_spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    (f.clone(), args)
}

/// `getConstInfo n`: the declaration of `n`. Ctor's callers name only constants of the
/// environment (a constructor applied in a term, a theorem checked by `contains`), so the
/// unknown-constant error of Lean's `throwUnknownConstant` is never reached.
pub(crate) fn get_const_info(g: &mut GoalM<'_>, n: &Name) -> Res<ConstantInfo> {
    let env = slean_core::rt::core_m::CoreOps::env(core(g));
    match environment_find_q_(env, n.clone(), false).get().cloned() {
        Some(info) => Ok(info),
        None => throw_error(g, m!("Unknown constant `", n.clone(), "`")),
    }
}

/// `info.type`.
pub(crate) fn const_type(info: &ConstantInfo) -> Expr {
    match info.view() {
        ConstantInfoView::AxiomInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::DefnInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::ThmInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::OpaqueInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::QuotInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::InductInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::CtorInfo { val } => val.to_constant_val().r#type().clone(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val().r#type().clone(),
    }
}

fn max_generation(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<Nat> {
    let ga = grind_get_generation(g, a)?;
    let gb = grind_get_generation(g, b)?;
    Ok(if ga > gb { ga } else { gb })
}

/// `propagateCtorHomo α a b` (private): `a` and `b` of the same type.
fn propagate_ctor_homo(g: &mut GoalM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<()> {
    let (ctor1, _) = app_spine(a);
    let (ctor2, _) = app_spine(b);
    if lean_glue::instances::lean_expr_eqv(ctor1.obj(), ctor2.obj()) {
        let ExprView::Const {
            decl_name: ctor_name,
            ..
        } = ctor1.view()
        else {
            return Ok(());
        };
        let inj_decl_name = mk_injective_theorem_name_for(ctor_name.clone());
        let env = slean_core::rt::core_m::CoreOps::env(core(g));
        if !env_contains(env, inj_decl_name.clone(), true) {
            return Ok(());
        }
        let info = get_const_info(g, &inj_decl_name)?;
        let n = get_forall_arity(const_type(&info)).to_small().unwrap_or(0);
        let mut mask: Vec<LOption<Expr>> = vec![LOption::none(); n];
        let h = mk_eq_proof(g, a.clone(), b.clone())?;
        let t = mk_eq(meta(g), a.clone(), b.clone())?;
        let hint = mk_expected_type_hint(meta(g), h, t)?;
        // `mask.set! (n-1) …`: out of bounds (n = 0) leaves the array unchanged.
        if n > 0 {
            mask[n - 1] = LOption::some(hint);
        }
        let mask = LArray::from_vec(mask);
        let inj_lemma = meta(g).with_transparency(TransparencyMode::Default, |m| {
            mk_app_opt_m(m, inj_decl_name, mask)
        })?;
        let inj_type = infer_type(meta(g), inj_lemma.clone())?;
        let generation = max_generation(g, a, b)?;
        return propagate_inj_eqs(g, &inj_type, inj_lemma, &generation);
    }
    let (alpha_fn, _) = app_spine(alpha);
    let ExprView::Const { decl_name, .. } = alpha_fn.view() else {
        return Ok(());
    };
    let no_confusion = Name::str(decl_name.clone(), LString::new("noConfusion"));
    let env = slean_core::rt::core_m::CoreOps::env(core(g));
    if !env_contains(env, no_confusion, true) {
        return Ok(());
    }
    let false_expr = get_false_expr(sym(g))?;
    let h = mk_eq_proof(g, a.clone(), b.clone())?;
    let p = mk_no_confusion(meta(g), false_expr, h)?;
    close_goal(g, p)?;
    Ok(())
}

/// `propagateCtorHetero a b` (private): `a` and `b` of different types.
fn propagate_ctor_hetero(g: &mut GoalM<'_>, a: &Expr, b: &Expr) -> Res<()> {
    let (ctor1, args1) = app_spine(a);
    let (ctor2, args2) = app_spine(b);
    let ExprView::Const {
        decl_name: n1,
        us: us1,
    } = ctor1.view()
    else {
        return Ok(());
    };
    let ExprView::Const {
        decl_name: n2,
        us: us2,
    } = ctor2.view()
    else {
        return Ok(());
    };
    let info1 = get_const_info(g, n1)?;
    let ConstantInfoView::CtorInfo { val: v1 } = info1.view() else {
        return Ok(());
    };
    let info2 = get_const_info(g, n2)?;
    let ConstantInfoView::CtorInfo { val: v2 } = info2.view() else {
        return Ok(());
    };
    if v1.induct() != v2.induct() {
        return Ok(());
    }
    let np1 = v1
        .num_params()
        .to_small()
        .unwrap_or(usize::MAX)
        .min(args1.len());
    let np2 = v2
        .num_params()
        .to_small()
        .unwrap_or(usize::MAX)
        .min(args2.len());
    let (params1, params2) = (&args1[..np1], &args2[..np2]);
    if params1.len() != params2.len() {
        return Ok(());
    }
    let us1v: Vec<Level> = us1.iter().cloned().collect();
    let us2v: Vec<Level> = us2.iter().cloned().collect();
    if us1v.len() != us2v.len() {
        return Ok(());
    }
    for (u1, u2) in us1v.iter().zip(us2v.iter()) {
        if !is_level_def_eq(meta(g), u1.clone(), u2.clone())? {
            return Ok(());
        }
    }
    let generation = max_generation(g, a, b)?;
    if n1 == n2 {
        let hinj = mk_h_injective_theorem_name_for(n1.clone());
        let env = slean_core::rt::core_m::CoreOps::env(core(g));
        if !contains_on_branch(&env, &hinj) {
            execute_reserved_name_action(core(g), hinj.clone())?;
        }
        let proof = Expr::r#const(hinj.clone(), us1.clone());
        let proof = args1
            .iter()
            .chain(args2.iter())
            .cloned()
            .fold(proof, Expr::app);
        let prop = infer_type(meta(g), proof.clone())?;
        add_new_raw_fact(
            g,
            proof,
            prop,
            generation,
            SplitSource::inj(Origin::decl(hinj)),
            EMatchDiagSource::other(),
        )?;
        return Ok(());
    }
    let Some(indices1) = get_ctor_app_indices_q(meta(g), a.clone())?.get().cloned() else {
        return Ok(());
    };
    let Some(indices2) = get_ctor_app_indices_q(meta(g), b.clone())?.get().cloned() else {
        return Ok(());
    };
    let nc_name = Name::str(v1.induct().clone(), LString::new("noConfusion"));
    let mut levels = vec![Level::zero()];
    levels.extend(us1v);
    let nc = Expr::app(
        Expr::r#const(nc_name.clone(), List::from_vec(levels)),
        get_false_expr(sym(g))?,
    );
    let nc = params1
        .iter()
        .cloned()
        .chain(indices1.iter().cloned())
        .fold(nc, Expr::app);
    let nc = Expr::app(nc, a.clone());
    let nc = params2
        .iter()
        .cloned()
        .chain(indices2.iter().cloned())
        .fold(nc, Expr::app);
    let proof = Expr::app(nc, b.clone());
    let prop = infer_type(meta(g), proof.clone())?;
    add_new_raw_fact(
        g,
        proof,
        prop,
        generation,
        SplitSource::inj(Origin::decl(nc_name)),
        EMatchDiagSource::other(),
    )?;
    Ok(())
}

/// `propagateCtor a b`: equal constructor applications `a` and `b`.
pub fn propagate_ctor(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    let ta = infer_type(meta(g), a.clone())?;
    let a_type = whnf_d(meta(g), ta)?;
    let tb = infer_type(meta(g), b.clone())?;
    let b_type = whnf_d(meta(g), tb)?;
    if is_def_eq_d(meta(g), a_type.clone(), b_type)? {
        propagate_ctor_homo(g, &a_type, &a, &b)
    } else {
        propagate_ctor_hetero(g, &a, &b)
    }
}
