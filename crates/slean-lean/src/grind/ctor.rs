//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Ctor.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): two equal constructor applications: the injectivity equalities of
//! one constructor, or the contradiction of two.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{Res, core, meta, report_issue, sym};
use crate::grind::meta_calls::infer_type;
use crate::grind::meta_calls::{mk_eq, mk_expected_prop_hint};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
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
    let lhs = crate::grind::simp::preprocess_light(g, lhs)?;
    let rhs = crate::grind::simp::preprocess_light(g, rhs)?;
    crate::grind::internalize::internalize_impl(
        g,
        lhs.clone(),
        generation.clone(),
        LOption::none(),
    )?;
    crate::grind::internalize::internalize_impl(
        g,
        rhs.clone(),
        generation.clone(),
        LOption::none(),
    )?;
    if is_heq {
        let t = crate::meta::app_builder::exports::mk_heq(meta(g), lhs.clone(), rhs.clone())?;
        crate::grind::goal_types::push_heq(g, lhs, rhs, mk_expected_prop_hint(proof, t))?;
    } else {
        let t = mk_eq(meta(g), lhs.clone(), rhs.clone())?;
        crate::grind::goal_types::push_eq(g, lhs, rhs, mk_expected_prop_hint(proof, t))?;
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
    let ga = crate::grind::goal_types::get_generation(g, a)?;
    let gb = crate::grind::goal_types::get_generation(g, b)?;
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
        let inj_decl_name =
            crate::meta::injective::exports::mk_injective_theorem_name_for(ctor_name.clone());
        let env = crate::core::rt::core_m::CoreOps::env(core(g));
        if !crate::env::environment::contains(env, inj_decl_name.clone(), true) {
            return Ok(());
        }
        let info = crate::core::rt::monad_env::get_const_info(
            crate::grind::handles::meta(g),
            inj_decl_name.clone(),
        )?;
        let n = crate::data::vocab::expr2::get_forall_arity(const_type(&info))
            .to_small()
            .unwrap_or(0);
        let mut mask: Vec<LOption<Expr>> = vec![LOption::none(); n];
        let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
        let t = mk_eq(meta(g), a.clone(), b.clone())?;
        let hint = crate::meta::app_builder::exports::mk_expected_type_hint(meta(g), h, t)?;
        // `mask.set! (n-1) …`: out of bounds (n = 0) leaves the array unchanged.
        if n > 0 {
            mask[n - 1] = LOption::some(hint);
        }
        let mask = LArray::from_vec(mask);
        let inj_lemma = meta(g).with_transparency(TransparencyMode::Default, |m| {
            crate::meta::app_builder::exports::mk_app_opt_m(m, inj_decl_name, mask)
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
    let env = crate::core::rt::core_m::CoreOps::env(core(g));
    if !crate::env::environment::contains(env, no_confusion, true) {
        return Ok(());
    }
    let false_expr = crate::sym::sym_m::get_false_expr(sym(g))?;
    let h = crate::grind::proof::mk_eq_proof(g, a.clone(), b.clone())?;
    let p = crate::meta::app_builder::exports::mk_no_confusion(meta(g), false_expr, h)?;
    crate::grind::types_misc::close_goal(g, p)?;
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
    let info1 =
        crate::core::rt::monad_env::get_const_info(crate::grind::handles::meta(g), n1.clone())?;
    let ConstantInfoView::CtorInfo { val: v1 } = info1.view() else {
        return Ok(());
    };
    let info2 =
        crate::core::rt::monad_env::get_const_info(crate::grind::handles::meta(g), n2.clone())?;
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
        if !crate::meta::meta_basic::exports::is_level_def_eq(meta(g), u1.clone(), u2.clone())? {
            return Ok(());
        }
    }
    let generation = max_generation(g, a, b)?;
    if n1 == n2 {
        let hinj = crate::meta::injective::exports::mk_h_injective_theorem_name_for(n1.clone());
        let env = crate::core::rt::core_m::CoreOps::env(core(g));
        if !crate::env::environment::contains_on_branch(&env, &hinj) {
            crate::meta::reserved_name_action::execute_reserved_name_action(core(g), hinj.clone())?;
        }
        let proof = Expr::r#const(hinj.clone(), us1.clone());
        let proof = args1
            .iter()
            .chain(args2.iter())
            .cloned()
            .fold(proof, Expr::app);
        let prop = infer_type(meta(g), proof.clone())?;
        crate::grind::goal_limits::add_new_raw_fact(
            g,
            proof,
            prop,
            generation,
            SplitSource::inj(Origin::decl(hinj)),
            EMatchDiagSource::other(),
        )?;
        return Ok(());
    }
    let Some(indices1) =
        crate::meta::injective::exports::get_ctor_app_indices_q(meta(g), a.clone())?
            .get()
            .cloned()
    else {
        return Ok(());
    };
    let Some(indices2) =
        crate::meta::injective::exports::get_ctor_app_indices_q(meta(g), b.clone())?
            .get()
            .cloned()
    else {
        return Ok(());
    };
    let nc_name = Name::str(v1.induct().clone(), LString::new("noConfusion"));
    let mut levels = vec![Level::zero()];
    levels.extend(us1v);
    let nc = Expr::app(
        Expr::r#const(nc_name.clone(), List::from_vec(levels)),
        crate::sym::sym_m::get_false_expr(sym(g))?,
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
    crate::grind::goal_limits::add_new_raw_fact(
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
    let a_type = crate::meta::meta_basic::exports::whnf_d(meta(g), ta)?;
    let tb = infer_type(meta(g), b.clone())?;
    let b_type = crate::meta::meta_basic::exports::whnf_d(meta(g), tb)?;
    // v4.37: `isDefEqI` (types equal only with `default` transparency take the heterogeneous case).
    let homo = slean_version::if_else_ge_4_37!({
        crate::meta::meta_basic::exports::is_def_eq_i(meta(g), a_type.clone(), b_type)?
    } else {
        crate::grind::meta_calls::is_def_eq_d(meta(g), a_type.clone(), b_type)?
    });
    if homo {
        propagate_ctor_homo(g, &a_type, &a, &b)
    } else {
        propagate_ctor_hetero(g, &a, &b)
    }
}
