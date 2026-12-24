//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/OrderInsts.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): a type's optional order instances (lawful `<`, preorder,
//! partial order, linear order, linear preorder), each missing one reported as a debug issue.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::{Res, meta, sym};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::GoalM;
use lean_types::prelude::*;

names! {
    LAWFUL_ORDER_LT = "Std.LawfulOrderLT";
    IS_PREORDER = "Std.IsPreorder";
    IS_PARTIAL_ORDER = "Std.IsPartialOrder";
    IS_LINEAR_ORDER = "Std.IsLinearOrder";
    IS_LINEAR_PREORDER = "Std.IsLinearPreorder";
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

/// `let some inst ← synthInstance? type | reportDbgIssue! "{what}{indentExpr type}"; return none`.
fn synth_or_issue(g: &mut GoalM<'_>, ty: Expr, what: &str) -> Res<Option<Expr>> {
    // (`Meta.synthInstance?`, not `Sym`'s, though Lean's file is in `namespace Lean.Meta.Grind`: it asks no table of
    // instances first, and a type with an unknown metavariable ends it.)
    match crate::tactic::calls::synth_instance_q(meta(g), ty.clone())? {
        Some(inst) => Ok(Some(inst)),
        None => {
            let msg = crate::m!(what, crate::core::rt::message::indent_expr(&ty));
            crate::sym::sym_m::report_dbg_issue(sym(g), msg)?;
            Ok(None)
        }
    }
}

/// `mkLawfulOrderLTInst? u type ltInst? leInst?`.
pub fn mk_lawful_order_lt_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    lt_inst: Option<&Expr>,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(lt_inst) = lt_inst else {
        return Ok(None);
    };
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(LAWFUL_ORDER_LT.get(), u), &[ty, lt_inst, le_inst]);
    synth_or_issue(
        g,
        t,
        "type has `LE` and `LT`, but the `LT` instance is not lawful, failed to synthesize",
    )
}

/// `mkIsPreorderInst? u type leInst?`.
pub fn mk_is_preorder_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_PREORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        g,
        t,
        "type has `LE`, but is not a preorder, failed to synthesize",
    )
}

/// `mkIsPartialOrderInst? u type leInst?`.
pub fn mk_is_partial_order_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_PARTIAL_ORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        g,
        t,
        "type has `LE`, but is not a partial order, failed to synthesize",
    )
}

/// `mkIsLinearOrderInst? u type leInst?`.
pub fn mk_is_linear_order_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_LINEAR_ORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        g,
        t,
        "type has `LE`, but is not a linear order, failed to synthesize",
    )
}

/// `mkIsLinearPreorderInst? u type leInst?`.
pub fn mk_is_linear_preorder_inst_q(
    g: &mut GoalM<'_>,
    u: &Level,
    ty: &Expr,
    le_inst: Option<&Expr>,
) -> Res<Option<Expr>> {
    let Some(le_inst) = le_inst else {
        return Ok(None);
    };
    let t = app(c1(IS_LINEAR_PREORDER.get(), u), &[ty, le_inst]);
    synth_or_issue(
        g,
        t,
        "type has `LE`, but is not a linear preorder, failed to synthesize",
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkLawfulOrderLTInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkLawfulOrderLTInst?", boxed, red_arg(x0, x1, x2, x3, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_mk_lawful_order_lt_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    lt_inst: LOption<Expr>,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_lawful_order_lt_inst_q(
        g,
        &u,
        &ty,
        lt_inst.get(),
        le_inst.get(),
    )?))
}

/// `mkIsPreorderInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkIsPreorderInst?", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_mk_is_preorder_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_preorder_inst_q(
        g,
        &u,
        &ty,
        le_inst.get(),
    )?))
}

/// `mkIsPartialOrderInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkIsPartialOrderInst?", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_mk_is_partial_order_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_partial_order_inst_q(
        g,
        &u,
        &ty,
        le_inst.get(),
    )?))
}

/// `mkIsLinearOrderInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkIsLinearOrderInst?", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_mk_is_linear_order_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_linear_order_inst_q(
        g,
        &u,
        &ty,
        le_inst.get(),
    )?))
}

/// `mkIsLinearPreorderInst?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkIsLinearPreorderInst?", boxed, red_arg(x0, x1, x2, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_mk_is_linear_preorder_inst_q(
    g: &mut GoalM<'_>,
    u: Level,
    ty: Expr,
    le_inst: LOption<Expr>,
) -> Res<LOption<Expr>> {
    Ok(LOption::from_option(mk_is_linear_preorder_inst_q(
        g,
        &u,
        &ty,
        le_inst.get(),
    )?))
}
