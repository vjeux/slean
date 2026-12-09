//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/CtorIdx.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `T.ctorIdx a` propagated upward once `a`'s class holds a constructor
//! application (cf. the `reduceCtorIdx` simproc).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; written for
//! export! (`ports.pending.txt` until the batch's landing gate).

use crate::handles::{Res, core, meta, panic_m, sym};
use lean_calls::lean::environment::contains_on_branch;
use lean_calls::lean::expr::mk_nat_lit;
use lean_calls::lean::meta::app_builder::{mk_congr_arg, mk_eq, mk_expected_prop_hint};
use lean_calls::lean::meta::basic::{infer_type, whnf_d};
use lean_calls::lean::meta::constructions::ctor_idx::is_ctor_idx_q;
use lean_calls::lean::meta::ctor_idx_h_inj::mk_ctor_idx_h_inj_theorem_name_for;
use lean_calls::lean::meta::ctor_recognizer::is_constructor_app_q;
use lean_calls::lean::meta::sym::sym_m::share_common;
use lean_calls::lean::meta::tactic::grind::types::{
    add_new_raw_fact, get_root_e_node, grind_get_generation, grind_internalize, has_same_type,
    mk_eq_proof, push_eq,
};
use lean_calls::lean::reserved_name_action::execute_reserved_name_action;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::theorems::Origin as TheoremOrigin;
use lean_types::lean::meta::tactic::grind::types::SplitSource;
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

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

/// `e.isAppOfArity n k`.
fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    let (f, args) = app_spine(e);
    args.len() == k && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `propagateCtorIdxUp e`.
pub fn propagate_ctor_idx_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let (f, xs) = app_spine(&e);
    let ExprView::Const {
        decl_name: fn_name, ..
    } = f.view()
    else {
        return Ok(());
    };
    let Some(ind_info) = is_ctor_idx_q(meta(g), fn_name.clone())?.get().cloned() else {
        return Ok(());
    };
    let arity = ind_info.num_params().add(ind_info.num_indices());
    if Nat::small(xs.len()) != arity.add(&Nat::small(1)) {
        return Ok(());
    }
    let a = xs.last().cloned().expect("an application");
    let a_node = get_root_e_node(g, a.clone())?;
    if !a_node.ctor() {
        return Ok(());
    }
    let Some(con_info) = is_constructor_app_q(meta(g), a_node.self_().clone())?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    if a_node.heq_proofs() && !has_same_type(meta(g), a.clone(), a_node.self_().clone())? {
        let b = a_node.self_().clone();
        let ga = grind_get_generation(g, &a)?;
        let gb = grind_get_generation(g, &b)?;
        let generation = if ga > gb { ga } else { gb };
        let a_ty = infer_type(meta(g), a.clone())?;
        let a_type = whnf_d(meta(g), a_ty)?;
        let b_ty = infer_type(meta(g), b.clone())?;
        let b_type = whnf_d(meta(g), b_ty)?;
        let ind_name = ind_info.to_constant_val().name().clone();
        let k = arity.to_small().unwrap_or(usize::MAX);
        if !is_app_of_arity(&a_type, &ind_name, k) {
            panic_m::<()>(
                "PANIC at Lean.Meta.Grind.propagateCtorIdxUp Lean.Meta.Tactic.Grind.CtorIdx:37:6: assertion violation: aType.isAppOfArity indInfo.name (indInfo.numParams + indInfo.numIndices)\n      -- both types should be headed by the same type former\n      ",
            )?;
        }
        if !is_app_of_arity(&b_type, &ind_name, k) {
            return Ok(());
        }
        let (a_fn, a_args) = app_spine(&a_type);
        let ExprView::Const { us, .. } = a_fn.view() else {
            unreachable!("constLevels! of an inductive application");
        };
        let us: List<lean_types::lean::level::Level> = us.clone();
        let hinj_name = mk_ctor_idx_h_inj_theorem_name_for(ind_name);
        if !contains_on_branch(&slean_core::rt::core_m::CoreOps::env(core(g)), &hinj_name) {
            execute_reserved_name_action(core(g), hinj_name.clone())?;
        }
        let proof = Expr::r#const(hinj_name.clone(), us);
        let proof = Expr::app(a_args.into_iter().fold(proof, Expr::app), a.clone());
        let (_, b_args) = app_spine(&b_type);
        let proof = Expr::app(b_args.into_iter().fold(proof, Expr::app), b);
        let prop = infer_type(meta(g), proof.clone())?;
        let origin = TheoremOrigin::decl(hinj_name);
        add_new_raw_fact(
            g,
            proof,
            prop,
            generation,
            SplitSource::inj(origin),
            lean_types::lean::meta::tactic::grind::types::EMatchDiagSource::other(),
        )?;
        return Ok(());
    }
    let e2 = share_common(sym(g), mk_nat_lit(con_info.cidx().clone()))?;
    grind_internalize(g, e2.clone(), Nat::small(0), LOption::none())?;
    let ExprView::App { r#fn: e_fn, .. } = e.view() else {
        unreachable!("an application");
    };
    let h = mk_eq_proof(g, a, a_node.self_().clone())?;
    let h = mk_congr_arg(meta(g), e_fn.clone(), h)?;
    let eq = mk_eq(meta(g), e.clone(), e2.clone())?;
    push_eq(g, e, e2, mk_expected_prop_hint(h, eq))?;
    Ok(())
}
