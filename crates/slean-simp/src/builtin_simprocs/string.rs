//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): folding of `String` literals (`++`, `ofList`, `toList`,
//! `push`, `singleton`, comparisons, `==`/`!=`) and `reduceToSingleton`.

use super::char::{string_to_expr, to_expr as char_to_expr};
use super::util::{eval_eq_prop_step, eval_ne_prop_step, eval_prop_step};
use super::*;
use lean_obj::LString;

slean_core::static_name! {
    N_HAPPEND = "HAppend.hAppend";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_OF_LIST = "String.ofList";
    N_TO_LIST = "String.toList";
    N_PUSH = "String.push";
    N_SINGLETON = "String.singleton";
    N_LT = "LT.lt";
    N_LE = "LE.le";
    N_GT = "GT.gt";
    N_GE = "GE.ge";
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BEQ = "BEq.beq";
    N_BNE = "bne";
    N_CHAR = "Char";
}

fn from_expr(e: &Expr) -> Option<LString> {
    slean_meta::lit_values::get_string_value_q(e)
}

fn bin_args(e: &Expr, decl: &Name, arity: usize) -> Option<(LString, LString)> {
    if !is_app_of_arity(e, decl, arity) {
        return None;
    }
    let a = from_expr(&app_fn_arg(e))?;
    let b = from_expr(&lc::expr::app_arg_bang(e))?;
    Some((a, b))
}

fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&[u8], &[u8]) -> bool,
) -> R<Step> {
    match bin_args(e, decl, arity) {
        Some((a, b)) => eval_prop_step(m, e, op(a.as_bytes(), b.as_bytes())),
        None => Ok(scontinue()),
    }
}

fn reduce_bool_pred(e: &Expr, decl: &Name, op: impl Fn(&[u8], &[u8]) -> bool) -> R<TransformStep> {
    Ok(match bin_args(e, decl, 4) {
        Some((a, b)) => TransformStep::done(to_expr_bool(op(a.as_bytes(), b.as_bytes()))),
        None => dcontinue(),
    })
}

/// `toExpr (cs : List Char)`: `List.cons.{0} Char c (… (List.nil.{0} Char))`.
fn char_list_to_expr(s: &str) -> Expr {
    let char_ty = mk_const(N_CHAR.get());
    let us = List::cons(Level::zero(), List::nil());
    let nil = Expr::app(
        Expr::r#const(N_LIST_NIL.get().clone(), us.clone()),
        char_ty.clone(),
    );
    let cons = Expr::app(Expr::r#const(N_LIST_CONS.get().clone(), us), char_ty);
    let cs: Vec<char> = s.chars().collect();
    cs.iter().rev().fold(nil, |acc, c| {
        Expr::app(Expr::app(cons.clone(), char_to_expr(*c as u32)), acc)
    })
}

/// `reduceListChar e s`.
fn reduce_list_char(m: &mut SimpM<'_>, e: &Expr, mut s: String) -> R<TransformStep> {
    let mut e = e.clone();
    loop {
        if is_app_of_arity(&e, N_LIST_NIL.get(), 1) {
            return Ok(TransformStep::done(string_to_expr(&s)));
        }
        if !is_app_of_arity(&e, N_LIST_CONS.get(), 3) {
            return Ok(dcontinue());
        }
        let Some(c) = super::char::from_expr(m, &app_fn_arg(&e))? else {
            return Ok(dcontinue());
        };
        s.push(char::from_u32(c).unwrap_or('\0'));
        e = lc::expr::app_arg_bang(&e);
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn reduce_append(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        Ok(match bin_args(e, N_HAPPEND.get(), 6) {
            Some((a, b)) => {
                TransformStep::done(string_to_expr(&format!("{}{}", a.as_str(), b.as_str())))
            }
            None => dcontinue(),
        })
    }
    pub fn reduce_of_list(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_OF_LIST.get(), 1) {
            return Ok(dcontinue());
        }
        reduce_list_char(m, &lc::expr::app_arg_bang(e), String::new())
    }
    pub fn reduce_to_list(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_TO_LIST.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(s) = from_expr(&lc::expr::app_arg_bang(e)) else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(char_list_to_expr(s.as_str())))
    }
    pub fn reduce_push(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_PUSH.get(), 2) {
            return Ok(dcontinue());
        }
        let Some(s) = from_expr(&app_fn_arg(e)) else {
            return Ok(dcontinue());
        };
        let Some(c) = super::super::char::from_expr(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        let mut r = s.as_str().to_string();
        r.push(char::from_u32(c).unwrap_or('\0'));
        Ok(TransformStep::done(string_to_expr(&r)))
    }
    pub fn reduce_singleton(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_SINGLETON.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(c) = super::super::char::from_expr(m, &lc::expr::app_arg_bang(e))? else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(string_to_expr(
            &char::from_u32(c).unwrap_or('\0').to_string(),
        )))
    }
    pub fn reduce_to_singleton(_m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(s) = from_expr(&e) else {
            return Ok(dcontinue());
        };
        let mut cs = s.as_str().chars();
        let (Some(c), None) = (cs.next(), cs.next()) else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(Expr::app(
            mk_const(N_SINGLETON.get()),
            char_to_expr(c as u32),
        )))
    }
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |a, b| a <= b)
    }
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |a, b| a >= b)
    }
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_EQ.get(), 3) {
            return Ok(scontinue());
        }
        let Some((a, b)) = bin_args(&e, N_EQ.get(), 3) else {
            return Ok(scontinue());
        };
        let eq = a.as_bytes() == b.as_bytes();
        eval_eq_prop_step(m, &e, eq, |m| {
            lc::meta::string_lit_proof::mk_string_lit_ne_proof(m.meta_m(), a, b)
        })
    }
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some((a, b)) = bin_args(&e, N_NE.get(), 3) else {
            return Ok(scontinue());
        };
        let ne = a.as_bytes() != b.as_bytes();
        eval_ne_prop_step(m, &e, ne, |m| {
            lc::meta::string_lit_proof::mk_string_lit_ne_proof(m.meta_m(), a, b)
        })
    }
    pub fn reduce_beq(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(e, N_BEQ.get(), |a, b| a == b)
    }
    pub fn reduce_bne(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(e, N_BNE.get(), |a, b| a != b)
    }
}
