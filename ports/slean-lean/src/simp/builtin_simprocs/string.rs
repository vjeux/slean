//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean` (Copyright Amazon.com, Inc. or its affiliates,
//! Apache 2.0): folding of `String` literals (`++`, `ofList`, `toList`,
//! `push`, `singleton`, comparisons, `==`/`!=`) and `reduceToSingleton`.

use super::char::{string_to_expr, to_expr as char_to_expr};
use super::util::{eval_eq_prop_step, eval_ne_prop_step, eval_prop_step};
use super::*;
use lean_obj::LString;

crate::static_name! {
    N_HAPPEND = "HAppend.hAppend";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_OF_LIST = "String.ofList";
    N_TO_LIST = "String.toList";
    N_LENGTH = "String.length";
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
    crate::meta::lit_values::get_string_value_q(e)
}

fn bin_args(e: &Expr, decl: &Name, arity: usize) -> Option<(LString, LString)> {
    if !is_app_of_arity(e, decl, arity) {
        return None;
    }
    let a = from_expr(&app_fn_arg(e))?;
    let b = from_expr(&crate::data::vocab::expr::app_arg_bang(e))?;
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
        e = crate::data::vocab::expr::app_arg_bang(&e);
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceAppend",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:22",
        keys = "c:HAppend.hAppend:6 c:String:0 c:String:0 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceAppend", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn reduce_append(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        Ok(match bin_args(e, N_HAPPEND.get(), 6) {
            Some((a, b)) => {
                TransformStep::done(string_to_expr(&format!("{}{}", a.as_str(), b.as_str())))
            }
            None => dcontinue(),
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceOfList",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:38",
        keys = "c:String.ofList:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceOfList", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_of_list(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_OF_LIST.get(), 1) {
            return Ok(dcontinue());
        }
        reduce_list_char(m, &crate::data::vocab::expr::app_arg_bang(e), String::new())
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceToList",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:43",
        keys = "c:String.toList:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceToList", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn reduce_to_list(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_TO_LIST.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(s) = from_expr(&crate::data::vocab::expr::app_arg_bang(e)) else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(char_list_to_expr(s.as_str())))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceLength",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:49",
        keys = "c:String.length:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceLength", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn reduce_length(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_LENGTH.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(s) = from_expr(&crate::data::vocab::expr::app_arg_bang(e)) else {
            return Ok(dcontinue());
        };
        let n = lean_obj::Nat::from_u64(s.as_str().chars().count() as u64);
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(n)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reducePush",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:49",
        keys = "c:String.push:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reducePush", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_push(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_PUSH.get(), 2) {
            return Ok(dcontinue());
        }
        let Some(s) = from_expr(&app_fn_arg(e)) else {
            return Ok(dcontinue());
        };
        let Some(c) = super::super::char::from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))?
        else {
            return Ok(dcontinue());
        };
        let mut r = s.as_str().to_string();
        r.push(char::from_u32(c).unwrap_or('\0'));
        Ok(TransformStep::done(string_to_expr(&r)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceSingleton",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:56",
        keys = "c:String.singleton:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceSingleton", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_singleton(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_SINGLETON.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(c) = super::super::char::from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))?
        else {
            return Ok(dcontinue());
        };
        Ok(TransformStep::done(string_to_expr(
            &char::from_u32(c).unwrap_or('\0').to_string(),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceToSingleton",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:62",
        keys = "*",
        sets = ""
    )]
    #[lean_obj::lean_export("String.reduceToSingleton", monad = MetaSimpM, boxed, red_arg(x0, void), red_arg_boxed)]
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
    #[lean_obj::builtin_simproc(
        decl = "String.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:82",
        keys = "c:LT.lt:4 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    #[lean_obj::builtin_simproc(
        decl = "String.reduceLE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:84",
        keys = "c:LE.le:4 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceLE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LE.get(), 4, |a, b| a <= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "String.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:86",
        keys = "c:LT.lt:4 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    #[lean_obj::builtin_simproc(
        decl = "String.reduceGE",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:88",
        keys = "c:LE.le:4 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceGE", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_ge(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GE.get(), 4, |a, b| a >= b)
    }
    #[lean_obj::builtin_simproc(
        decl = "String.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:91",
        keys = "c:Eq:3 c:String:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceEq", monad = MetaSimpM, boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_EQ.get(), 3) {
            return Ok(scontinue());
        }
        let Some((a, b)) = bin_args(&e, N_EQ.get(), 3) else {
            return Ok(scontinue());
        };
        let eq = a.as_bytes() == b.as_bytes();
        eval_eq_prop_step(m, &e, eq, |m| {
            crate::meta::string_lit_proof::exports::mk_string_lit_ne_proof(m.meta_m(), a, b)
        })
    }
    #[lean_obj::builtin_simproc(
        decl = "String.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:98",
        keys = "c:Not:1 c:Eq:3 c:String:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceNe", monad = MetaSimpM, boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some((a, b)) = bin_args(&e, N_NE.get(), 3) else {
            return Ok(scontinue());
        };
        let ne = a.as_bytes() != b.as_bytes();
        eval_ne_prop_step(m, &e, ne, |m| {
            crate::meta::string_lit_proof::exports::mk_string_lit_ne_proof(m.meta_m(), a, b)
        })
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:104",
        keys = "c:BEq.beq:4 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(e, N_BEQ.get(), |a, b| a == b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/String.lean:106",
        keys = "c:bne:4 c:String:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("String.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(e, N_BNE.get(), |a, b| a != b)
    }
}
