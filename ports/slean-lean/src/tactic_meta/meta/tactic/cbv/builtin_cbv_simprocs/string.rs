//! `Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String` (`Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/String.lean`):
//! string operations on literal strings and characters.
//!
//! The `builtin_cbv_simproc` registrations stay the module's compiled initializer.

use crate::sym::lit_values::{get_char_value, get_string_value};
use crate::sym::simp::simp_m::{Res, sym};
use lean_obj::{LString, Nat};
use lean_types::List;
use lean_types::lean::expr::{Expr, Literal, LiteralApi};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::SimpM;
use lean_types::prelude::*;

use super::super::util::get_list_lit_elems;

crate::name! {
    LIST_NIL = "List.nil",
    LIST_CONS = "List.cons",
}

crate::const_exprs! {
    CHAR = "Char",
    CHAR_OF_NAT = "Char.ofNat",
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `e.appFn!.appArg!` and `e.appArg!` (Lean's panics give the default expression).
fn app_arg(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_arg_bang(e)
}

fn app_fn(e: &Expr) -> Expr {
    crate::data::vocab::expr::app_fn_bang(e)
}

/// `toExpr s` for a string (`mkStrLit`).
fn str_to_expr(s: &str) -> Expr {
    Expr::lit(Literal::str_val(LString::new(s)))
}

/// `toExpr c` for a character: `Char.ofNat (mkRawNatLit c.toNat)`.
fn char_to_expr(c: u32) -> Expr {
    Expr::app(
        CHAR_OF_NAT.get().clone(),
        Expr::lit(Literal::nat_val(Nat::small(c as usize))),
    )
}

fn push_char(s: &mut String, c: u32) {
    s.push(char::from_u32(c).unwrap_or('\0'));
}

/// `.step result rfl` with `result` shared.
fn step_rfl(d: &mut SimpM<'_>, result: Expr) -> Res<SResult> {
    let result = crate::sym::sym_m::share(sym(d), result)?;
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), result.clone())?;
    Ok(SResult::step(result, h, false, false))
}

/// `simpStringAppend e`: `"abc" ++ "def"` is `"abcdef"`.
pub fn simp_string_append(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(a) = get_string_value(&app_arg(&app_fn(e))) else {
        return Ok(rfl());
    };
    let Some(b) = get_string_value(&app_arg(e)) else {
        return Ok(rfl());
    };
    let s = format!("{}{}", a.as_str(), b.as_str());
    step_rfl(d, str_to_expr(&s))
}

/// `simpStringPush e`: `String.push "abc" 'd'` is `"abcd"`.
pub fn simp_string_push(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(s) = get_string_value(&app_arg(&app_fn(e))) else {
        return Ok(rfl());
    };
    let Some(c) = get_char_value(&app_arg(e)) else {
        return Ok(rfl());
    };
    let mut s = s.as_str().to_string();
    push_char(&mut s, c);
    step_rfl(d, str_to_expr(&s))
}

/// `simpStringSingleton e`: `String.singleton 'a'` is `"a"`.
pub fn simp_string_singleton(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(c) = get_char_value(&app_arg(e)) else {
        return Ok(rfl());
    };
    let mut s = String::new();
    push_char(&mut s, c);
    step_rfl(d, str_to_expr(&s))
}

/// `simpStringOfList e`: `String.ofList ['a', 'b', 'c']` is `"abc"`.
pub fn simp_string_of_list(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(elems) = get_list_lit_elems(&app_arg(e), Vec::new()) else {
        return Ok(rfl());
    };
    let mut s = String::new();
    for elem in &elems {
        let Some(c) = get_char_value(elem) else {
            return Ok(rfl());
        };
        push_char(&mut s, c);
    }
    step_rfl(d, str_to_expr(&s))
}

/// `simpStringToList e`: `String.toList "abc"` is `['a', 'b', 'c']` (`toExpr` of a `List Char`:
/// `List.cons.{0} Char` and `List.nil.{0} Char` around the characters).
pub fn simp_string_to_list(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(s) = get_string_value(&app_arg(e)) else {
        return Ok(rfl());
    };
    let zero = List::<Level>::cons(Level::zero(), List::nil());
    let nil = Expr::app(
        Expr::r#const(LIST_NIL.get().clone(), zero.clone()),
        CHAR.get().clone(),
    );
    let cons = Expr::app(
        Expr::r#const(LIST_CONS.get().clone(), zero),
        CHAR.get().clone(),
    );
    let chars: Vec<u32> = s.as_str().chars().map(|c| c as u32).collect();
    let list = chars.iter().rev().fold(nil, |acc, &c| {
        Expr::app(Expr::app(cons.clone(), char_to_expr(c)), acc)
    });
    step_rfl(d, list)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringAppend",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/String.lean:19",
        keys = "c:HAppend.hAppend:6 c:String:0 c:String:0 c:String:0 * * *",
        phase = "eval"
    )]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringAppend", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn simp_string_append(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_string_append(d, e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringPush",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/String.lean:26",
        keys = "c:String.push:2 * *",
        phase = "eval"
    )]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringPush", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn simp_string_push(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_string_push(d, e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringSingleton",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/String.lean:33",
        keys = "c:String.singleton:1 *",
        phase = "eval"
    )]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringSingleton", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn simp_string_singleton(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_string_singleton(d, e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringOfList",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/String.lean:39",
        keys = "c:String.ofList:1 *",
        phase = "eval"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringOfList",
        boxed
    )]
    pub fn simp_string_of_list(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_string_of_list(d, e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringToList",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/String.lean:49",
        keys = "c:String.toList:1 *",
        phase = "eval"
    )]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String.0.Lean.Meta.Tactic.Cbv.simpStringToList", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn simp_string_to_list(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_string_to_list(d, e)
    }
}
