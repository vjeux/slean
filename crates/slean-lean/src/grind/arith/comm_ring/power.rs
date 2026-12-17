//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/Power.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the propagator splitting `a ^ (b₁ + b₂)` into
//! `a ^ b₁ * a ^ b₂` for every sum in the exponent's equivalence class.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::grind::handles::get_enode;
use crate::grind::handles::{Res, meta};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    HPOW = "HPow.hPow",
    HADD = "HAdd.hAdd",
    NAT = "Nat",
    POW_ADD_CONGR = "Lean.Grind.Semiring.pow_add_congr",
}

fn app_fn(e: &Expr) -> Option<&Expr> {
    match e.view() {
        ExprView::App { r#fn, .. } => Some(r#fn),
        _ => None,
    }
}

/// `propagatePower e`.
#[lean_obj::builtin_grind_propagator(
    "HPow.hPow",
    decl = "Lean.Meta.Grind.Arith.CommRing.propagatePower",
    lean_src = "Lean/Meta/Tactic/Grind/Arith/CommRing/Power.lean:19",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.propagatePower", boxed)]
pub fn propagate_power(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let ec = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let (head, args) = spine(&ec);
    let Some([alpha, n, alpha2, _, a, b]) = app_of(&head, &args, HPOW.get(), 6) else {
        return Ok(());
    };
    let (alpha, n, alpha2, a, b) = (
        alpha.clone(),
        n.clone(),
        alpha2.clone(),
        a.clone(),
        b.clone(),
    );
    let nc = crate::data::vocab::expr2::cleanup_annotations(n.clone());
    if !matches!(nc.view(), ExprView::Const { decl_name, .. } if decl_name == NAT.get()) {
        return Ok(());
    }
    if !alpha.ptr_eq(&alpha2) {
        return Ok(());
    }
    // `traverseEqc b f`: `f` on each node of `b`'s class, from `b` around its `next` ring.
    let mut curr = b.clone();
    loop {
        let node = get_enode(g, curr.clone())?;
        let b2 = node.self_().clone();
        let bc = crate::data::vocab::expr2::cleanup_annotations(b2.clone());
        let (h2, a2) = spine(&bc);
        if let Some([n1, n2, n3, inst, b1, b22]) = app_of(&h2, &a2, HADD.get(), 6)
            && n.ptr_eq(n1)
            && n.ptr_eq(n2)
            && n.ptr_eq(n3)
        {
            let (inst, b1, b22) = (inst.clone(), b1.clone(), b22.clone());
            if crate::meta::inst_testers::exports::nat_s_is_inst_h_add_nat(meta(g), inst)? {
                // `e.appFn!.appFn!`: `HPow.hPow α Nat α inst` (on `e` itself, not its cleanup).
                let pw_fn = app_fn(&e)
                    .and_then(app_fn)
                    .cloned()
                    .unwrap_or_else(|| e.clone());
                let l = Expr::app(Expr::app(pw_fn.clone(), a.clone()), b1.clone());
                let r = Expr::app(Expr::app(pw_fn, a.clone()), b22.clone());
                let r = crate::meta::app_builder::exports::mk_mul(meta(g), l, r)?;
                let r = crate::grind::simp::preprocess_impl(g, r)?;
                let generation = crate::grind::goal_types::get_generation(g, &e)?;
                crate::grind::internalize::internalize_impl(
                    g,
                    r.expr().clone(),
                    generation,
                    LOption::none(),
                )?;
                if let Some(h) = crate::grind::arith::simproc::mk_semiring_thm(
                    meta(g),
                    POW_ADD_CONGR.get().clone(),
                    alpha.clone(),
                )?
                .get()
                .cloned()
                {
                    let hb = crate::grind::proof::mk_eq_proof(g, b.clone(), b2.clone())?;
                    let hr = crate::simp::types::exports::result_get_proof(meta(g), r.clone())?;
                    let h = [a.clone(), r.expr().clone(), b.clone(), b1, b22, hb, hr]
                        .into_iter()
                        .fold(h, Expr::app);
                    crate::grind::goal_types::push_eq(g, e.clone(), r.expr().clone(), h)?;
                }
            }
        }
        let next = node.next().clone();
        if next.ptr_eq(&b) {
            return Ok(());
        }
        curr = next;
    }
}
