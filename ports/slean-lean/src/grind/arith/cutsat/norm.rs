//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/Norm.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): `Int` terms converted inside cutsat to
//! `Int.Internal.Linear.Expr` (terms of other types reach cutsat after the preprocessor ran).
//!
//! Safe code over lean-types handles; entries from export!.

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

/// The callbacks of `toLinearExprAux` (Lean's `@[specialize]` monad parameter): the monad's
/// `MetaM` and its `toVar`.
pub(crate) trait LinearExprCtx<'a> {
    fn meta(&mut self) -> &mut MetaM<'a>;
    /// `toVar e generation`: the opaque subterm `e` as a linear expression.
    fn to_var(&mut self, e: &Expr, generation: &Nat) -> Res<LinExpr>;
}

/// `toLinearExprAux toVar e generation` (private): `e` reified as a linear integer expression,
/// the opaque subterms through `toVar`.
fn to_linear_expr_aux<'a, C: LinearExprCtx<'a>>(
    c: &mut C,
    e: &Expr,
    generation: &Nat,
) -> Res<LinExpr> {
    let zero = Nat::small(0);
    let t = if e.has_expr_mvar() {
        crate::meta::offset::instantiate_mvars_if_mvar_app(c.meta(), e)
    } else {
        e.clone()
    };
    let (head, args) = spine(&t);
    if app_of(&head, &args, OF_NAT.get(), 3).is_some() {
        return match crate::meta::lit_values::exports::get_int_value_q(c.meta(), e.clone())?.get() {
            Some(n) => Ok(LinExpr::num(n.clone())),
            None => c.to_var(e, generation),
        };
    }
    if let Some([_, i, a]) = app_of(&head, &args, NEG.get(), 3) {
        if crate::meta::inst_testers::exports::int_s_is_inst_neg_int(c.meta(), i.clone())? {
            return Ok(LinExpr::neg(to_linear_expr_aux(c, a, &zero)?));
        }
        return c.to_var(e, generation);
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
            if !tester(c.meta(), inst.clone())? {
                return c.to_var(e, generation);
            }
            let la = to_linear_expr_aux(c, a, &zero)?;
            let lb = to_linear_expr_aux(c, b, &zero)?;
            return Ok(if i == 0 {
                LinExpr::add(la, lb)
            } else {
                LinExpr::sub(la, lb)
            });
        }
    }
    if let Some([_, _, _, inst, a, b]) = app_of(&head, &args, HMUL.get(), 6) {
        if !crate::meta::inst_testers::exports::int_s_is_inst_h_mul_int(c.meta(), inst.clone())? {
            return c.to_var(e, generation);
        }
        if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(c.meta(), a.clone())?
            .get()
            .cloned()
        {
            return Ok(LinExpr::mul_l(k, to_linear_expr_aux(c, b, &zero)?));
        }
        if let Some(k) = crate::meta::lit_values::exports::get_int_value_q(c.meta(), b.clone())?
            .get()
            .cloned()
        {
            return Ok(LinExpr::mul_r(to_linear_expr_aux(c, a, &zero)?, k));
        }
        return c.to_var(e, generation);
    }
    c.to_var(e, generation)
}

/// `toLinearExprWith toVar e`: `e` reified with the caller's variables for its opaque subterms.
pub(crate) fn to_linear_expr_with<'a>(c: &mut impl LinearExprCtx<'a>, e: &Expr) -> Res<LinExpr> {
    to_linear_expr_aux(c, e, &Nat::small(0))
}

/// `toLinearExpr`'s `toVar`: the atom maximally shared, internalized when new, and a cutsat
/// variable.
struct GoalVars<'g, 'a>(&'g mut GoalM<'a>);

impl<'g, 'a> LinearExprCtx<'a> for GoalVars<'g, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        meta(self.0)
    }
    fn to_var(&mut self, e: &Expr, generation: &Nat) -> Res<LinExpr> {
        let g = &mut *self.0;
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
    }
}

/// `toLinearExpr e generation`: `e` as a linear expression; other terms become variables
/// (internalized first when new).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.toLinearExpr", boxed)]
pub fn to_linear_expr(g: &mut GoalM<'_>, e: Expr, generation: Nat) -> Res<LinExpr> {
    to_linear_expr_aux(&mut GoalVars(g), &e, &generation)
}
