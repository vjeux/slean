//! `Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Core` (`Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/Core.lean`):
//! short-circuit evaluation of `Or` and `And` (only the left argument is simplified first).
//!
//! The `builtin_cbv_simproc` registrations stay the module's compiled initializer.

use crate::meta::expr_match::safe::app_args;
use crate::sym::simp::simp_m::{Res, simp, sym};
use crate::sym::sym_m::{get_false_expr, get_true_expr, is_false_expr, is_true_expr};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;

crate::name! {
    OR = "Or",
    AND = "And",
    OR_EQ_TRUE_LEFT = "Lean.Sym.or_eq_true_left",
    OR_EQ_RIGHT = "Lean.Sym.or_eq_right",
    AND_EQ_FALSE_LEFT = "Lean.Sym.and_eq_false_left",
    AND_EQ_LEFT = "Lean.Sym.and_eq_left",
}

crate::const_exprs! {
    TRUE_OR = "true_or",
    FALSE_OR = "false_or",
    FALSE_AND = "false_and",
    TRUE_AND = "true_and",
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `simpOr e`: `a ∨ b` with `a` simplified first; `True` without evaluating `b` when `a` is.
pub fn simp_or(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(args) = app_args(e, OR.get(), 2) else {
        return Ok(rfl());
    };
    let (a, b) = (&args[0], &args[1]);
    match simp(d, a.clone())?.view() {
        ResultView::Rfl { .. } => {
            if is_true_expr(sym(d), a)? {
                let t = get_true_expr(sym(d))?;
                Ok(SResult::step(
                    t,
                    Expr::app(TRUE_OR.get().clone(), b.clone()),
                    true,
                    false,
                ))
            } else if is_false_expr(sym(d), a)? {
                Ok(SResult::step(
                    b.clone(),
                    Expr::app(FALSE_OR.get().clone(), b.clone()),
                    false,
                    false,
                ))
            } else {
                Ok(rfl())
            }
        }
        ResultView::Step { e_prime, proof, .. } => {
            let (a2, ha) = (e_prime.clone(), proof.clone());
            if is_true_expr(sym(d), &a2)? {
                let t = get_true_expr(sym(d))?;
                let f =
                    crate::data::vocab::expr3::replace_fn(e.clone(), OR_EQ_TRUE_LEFT.get().clone());
                Ok(SResult::step(t, Expr::app(f, ha), true, false))
            } else if is_false_expr(sym(d), &a2)? {
                let f = crate::data::vocab::expr3::replace_fn(e.clone(), OR_EQ_RIGHT.get().clone());
                Ok(SResult::step(b.clone(), Expr::app(f, ha), false, false))
            } else {
                Ok(rfl())
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `simpAnd e`: `a ∧ b` with `a` simplified first; `False` without evaluating `b` when `a` is.
pub fn simp_and(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(args) = app_args(e, AND.get(), 2) else {
        return Ok(rfl());
    };
    let (a, b) = (&args[0], &args[1]);
    match simp(d, a.clone())?.view() {
        ResultView::Rfl { .. } => {
            if is_false_expr(sym(d), a)? {
                let f = get_false_expr(sym(d))?;
                Ok(SResult::step(
                    f,
                    Expr::app(FALSE_AND.get().clone(), b.clone()),
                    true,
                    false,
                ))
            } else if is_true_expr(sym(d), a)? {
                Ok(SResult::step(
                    b.clone(),
                    Expr::app(TRUE_AND.get().clone(), b.clone()),
                    false,
                    false,
                ))
            } else {
                Ok(rfl())
            }
        }
        ResultView::Step { e_prime, proof, .. } => {
            let (a2, ha) = (e_prime.clone(), proof.clone());
            if is_false_expr(sym(d), &a2)? {
                let f = get_false_expr(sym(d))?;
                let g = crate::data::vocab::expr3::replace_fn(
                    e.clone(),
                    AND_EQ_FALSE_LEFT.get().clone(),
                );
                Ok(SResult::step(f, Expr::app(g, ha), true, false))
            } else if is_true_expr(sym(d), &a2)? {
                let g = crate::data::vocab::expr3::replace_fn(e.clone(), AND_EQ_LEFT.get().clone());
                Ok(SResult::step(b.clone(), Expr::app(g, ha), false, false))
            } else {
                Ok(rfl())
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Core.0.Lean.Meta.Sym.Simp.simpOr",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/Core.lean:17",
        keys = "c:Or:2 * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Core.0.Lean.Meta.Sym.Simp.simpOr",
        boxed
    )]
    pub fn simp_or(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_or(d, &e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Core.0.Lean.Meta.Sym.Simp.simpAnd",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/Core.lean:37",
        keys = "c:And:2 * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Core.0.Lean.Meta.Sym.Simp.simpAnd",
        boxed
    )]
    pub fn simp_and(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_and(d, &e)
    }
}
