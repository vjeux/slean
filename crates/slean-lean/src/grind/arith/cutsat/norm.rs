//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Norm.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): `Int` terms converted inside cutsat to
//! `Int.Internal.Linear.Expr` (terms of other types reach cutsat after the preprocessor ran).
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from export!.

use super::var::mk_var;
use crate::grind::handles::{Res, meta, sym};
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::Nat;
use lean_types::Option as LOption;
use lean_types::init::data::int::linear::Expr as LinExpr;
use lean_types::lean::expr::Expr;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;

name! {
    OF_NAT = "OfNat.ofNat",
    NEG = "Neg.neg",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
}

/// `toLinearExpr e generation`: `e` as a linear expression; other terms become variables
/// (internalized first when new).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.toLinearExpr", boxed)]
pub fn to_linear_expr(g: &mut GoalM<'_>, e: Expr, generation: Nat) -> Res<LinExpr> {
    let to_var = |g: &mut GoalM<'_>, e: &Expr| -> Res<LinExpr> {
        let e = crate::sym::sym_m::share_common(sym(g), e.clone())?;
        if !crate::grind::goal_types::already_internalized(g, &e)? {
            crate::grind::internalize::internalize_impl(
                g,
                e.clone(),
                generation.clone(),
                LOption::none(),
            )?;
        }
        Ok(LinExpr::var(mk_var(g, e)?))
    };
    let (head, args) = spine(&e);
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        return match crate::meta::lit_values::exports::get_int_value_q(meta(g), e.clone())?.get() {
            Some(n) => Ok(LinExpr::num(n.clone())),
            None => to_var(g, &e),
        };
    }
    if let Some([_, i, a]) = app_of(&head, &args, NEG.get(), 3) {
        if crate::meta::inst_testers::exports::int_s_is_inst_neg_int(meta(g), i.clone())? {
            return Ok(LinExpr::neg(to_linear_expr(g, a.clone(), Nat::small(0))?));
        }
        return to_var(g, &e);
    }
    type Tester = fn(&mut MetaM<'_>, Expr) -> Res<bool>;
    let bins: [(&_, Tester); 2] = [
        (
            HADD.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_add_int,
        ),
        (
            HSUB.get(),
            crate::meta::inst_testers::exports::int_s_is_inst_h_sub_int,
        ),
    ];
    for (i, (op, tester)) in bins.into_iter().enumerate() {
        if let Some([_, _, _, inst, a, b]) = app_of(&head, &args, op, 6) {
            if !tester(meta(g), inst.clone())? {
                return to_var(g, &e);
            }
            let la = to_linear_expr(g, a.clone(), Nat::small(0))?;
            let lb = to_linear_expr(g, b.clone(), Nat::small(0))?;
            return Ok(if i == 0 {
                LinExpr::add(la, lb)
            } else {
                LinExpr::sub(la, lb)
            });
        }
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if !crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(meta(g), inst.clone())? {
            return to_var(g, &e);
        }
        if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), a.clone())?
            .get()
            .cloned()
        {
            return Ok(LinExpr::mul_l(
                k,
                to_linear_expr(g, b.clone(), Nat::small(0))?,
            ));
        }
        if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(meta(g), b.clone())?
            .get()
            .cloned()
        {
            return Ok(LinExpr::mul_r(
                to_linear_expr(g, a.clone(), Nat::small(0))?,
                k,
            ));
        }
        return to_var(g, &e);
    }
    to_var(g, &e)
}
