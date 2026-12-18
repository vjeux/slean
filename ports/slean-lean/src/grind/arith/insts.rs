//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/Insts.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): a type's optional `IsCharP`, `PowIdentity` and
//! `NoNatZeroDivisors` instances, at `GoalM` (`Grind.synthInstance?` is `Sym.synthInstance?`,
//! the numerals are evaluated by `Grind.Arith.evalNat?`).
//!
//! Safe code over lean-types handles.

use crate::grind::handles::{Res, meta, sym, with_new_mctx_depth};
use crate::meta::basic::MetaOps;
use crate::name;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::GoalM;
use lean_types::prelude::*;

name! {
    NAT = "Nat",
    IS_CHAR_P = "Lean.Grind.IsCharP",
    COMM_SEMIRING = "Lean.Grind.CommSemiring",
    POW_IDENTITY = "Lean.Grind.PowIdentity",
    NAT_MODULE = "Lean.Grind.NatModule",
    NO_NAT_ZERO_DIVISORS = "Lean.Grind.NoNatZeroDivisors",
}

/// `mkConst n [u]`.
fn c1(n: &Name, u: &Level) -> Expr {
    Expr::r#const(
        n.clone(),
        lean_types::List::cons(u.clone(), lean_types::List::nil()),
    )
}

/// `mkApp f a₁ … aₙ`.
fn app(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

/// `mkFreshExprMVar type` (a natural metavariable, no user name).
fn fresh_mvar(g: &mut GoalM<'_>, ty: Expr) -> Res<Expr> {
    crate::meta::imports::mk_fresh_expr_mvar(
        meta(g),
        Some(ty),
        MetavarKind::Natural,
        Name::anonymous(),
    )
}

/// `synthInstance? type` (`Sym.synthInstance?`).
fn synth_instance_q(g: &mut GoalM<'_>, ty: Expr) -> Res<Option<Expr>> {
    Ok(crate::sym::synth_instance::synth_instance_q(sym(g), ty)?
        .get()
        .cloned())
}

/// `getIsCharInst? u type semiringInst`: the `IsCharP` instance of the semiring and its
/// characteristic.
pub fn get_is_char_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    semiring_inst: &Expr,
) -> Res<Option<(Expr, Nat)>> {
    with_new_mctx_depth(g, false, |g| {
        let n = fresh_mvar(g, Expr::r#const(NAT.get().clone(), lean_types::List::nil()))?;
        let char_type = app(c1(IS_CHAR_P.get(), u), &[ty, semiring_inst, &n]);
        let Some(char_inst) = synth_instance_q(g, char_type)? else {
            return Ok(None);
        };
        let n = meta(g).instantiate_mvars(n);
        let Some(n) = crate::grind::arith::eval_num::eval_nat_q(g.inner_mut(), &n)? else {
            return Ok(None);
        };
        Ok(Some((char_inst, n)))
    })
}

/// `getPowIdentityInst? u type`: a `PowIdentity` instance, the `CommSemiring` instance it was
/// declared against, and its exponent.
pub fn get_pow_identity_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
) -> Res<Option<(Expr, Expr, Nat)>> {
    with_new_mctx_depth(g, false, |g| {
        let cs_inst = fresh_mvar(g, app(c1(COMM_SEMIRING.get(), u), &[ty]))?;
        let p = fresh_mvar(g, Expr::r#const(NAT.get().clone(), lean_types::List::nil()))?;
        let pow_identity_type = app(c1(POW_IDENTITY.get(), u), &[ty, &cs_inst, &p]);
        let Some(inst) = synth_instance_q(g, pow_identity_type)? else {
            return Ok(None);
        };
        let cs_inst = meta(g).instantiate_mvars(cs_inst);
        let p = meta(g).instantiate_mvars(p);
        let Some(p_val) = crate::grind::arith::eval_num::eval_nat_q(g.inner_mut(), &p)? else {
            return Ok(None);
        };
        Ok(Some((inst, cs_inst, p_val)))
    })
}

/// `getNoZeroDivInst? u type`: the `NoNatZeroDivisors` instance of `type`'s synthesized
/// `NatModule`.
pub fn get_no_zero_div_inst_q(g: &mut GoalM<'_>, u: &Level, ty: &Expr) -> Res<Option<Expr>> {
    let nat_module_type = app(c1(NAT_MODULE.get(), u), &[ty]);
    let Some(nat_module_inst) = synth_instance_q(g, nat_module_type)? else {
        return Ok(None);
    };
    let no_zero_div_type = app(c1(NO_NAT_ZERO_DIVISORS.get(), u), &[ty, &nat_module_inst]);
    synth_instance_q(g, no_zero_div_type)
}

// ----- C entries (the compiled signatures' argument forms)

/// `getIsCharInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.getIsCharInst?", boxed)]
pub fn entry_get_is_char_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    semiring_inst: Expr,
) -> Res<lean_types::Option<lean_types::Prod<Expr, Nat>>> {
    Ok(lean_types::Option::from_option(
        get_is_char_inst_q(g, &u, &ty, &semiring_inst)?.map(|(i, n)| lean_types::Prod::new(i, n)),
    ))
}

/// `getPowIdentityInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.getPowIdentityInst?", boxed)]
pub fn entry_get_pow_identity_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
) -> Res<lean_types::Option<lean_types::Prod<Expr, lean_types::Prod<Expr, Nat>>>> {
    Ok(lean_types::Option::from_option(
        get_pow_identity_inst_q(g, &u, &ty)?
            .map(|(i, cs, p)| lean_types::Prod::new(i, lean_types::Prod::new(cs, p))),
    ))
}

/// `getNoZeroDivInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.getNoZeroDivInst?", boxed, red_arg(x0, x1, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_get_no_zero_div_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(get_no_zero_div_inst_q(
        g, &u, &ty,
    )?))
}
