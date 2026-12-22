//! `Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array` (`Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/Array.lean`):
//! `#[...][n]` and `#[...][n]?` on literal arrays and literal indices.
//!
//! The `builtin_cbv_simproc` registrations stay the module's compiled initializer.

use crate::meta::expr_match::safe::app_args;
use crate::sym::simp::simp_m::{Res, sym};
use lean_types::List;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::{Level, LevelView};
use lean_types::lean::meta::sym::simp::simp_m::Result as SResult;
use lean_types::monad::SimpM;
use lean_types::prelude::*;

use super::super::util::get_list_lit_elems;

crate::name! {
    ARRAY_MK = "Array.mk",
    GET_ELEM = "GetElem.getElem",
    GET_ELEM_Q = "GetElem?.getElem?",
    OPTION_SOME = "Option.some",
    OPTION_NONE = "Option.none",
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `getArrayLitElems? e`: the elements of `Array.mk` applied to a list literal.
pub fn get_array_lit_elems_q(e: &Expr) -> Option<Vec<Expr>> {
    let args = app_args(e, ARRAY_MK.get(), 2)?;
    get_list_lit_elems(&args[1], Vec::new())
}

/// `simpArrayGetElem e`: `#[...][n]` for a literal array and a literal `Nat` index.
pub fn simp_array_get_elem(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(args) = app_args(e, GET_ELEM.get(), 8) else {
        return Ok(rfl());
    };
    let (xs, n) = (&args[5], &args[6]);
    let Some(elems) = get_array_lit_elems_q(xs) else {
        return Ok(rfl());
    };
    let Some(idx) = crate::sym::lit_values::get_nat_value(n) else {
        return Ok(rfl());
    };
    match idx.to_small().filter(|&i| i < elems.len()) {
        Some(i) => {
            let result = elems[i].clone();
            let h = crate::sym::infer_type::mk_eq_refl(sym(d), result.clone())?;
            Ok(SResult::step(result, h, false, false))
        }
        None => Ok(rfl()),
    }
}

/// `simpArrayGetElem? e`: `#[...][n]?` for a literal array and a literal `Nat` index.
pub fn simp_array_get_elem_q(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let Some(args) = app_args(e, GET_ELEM_Q.get(), 7) else {
        return Ok(rfl());
    };
    let (alpha, xs, n) = (&args[2], &args[5], &args[6]);
    let Some(elems) = get_array_lit_elems_q(xs) else {
        return Ok(rfl());
    };
    let Some(idx) = crate::sym::lit_values::get_nat_value(n) else {
        return Ok(rfl());
    };
    let sort_level = crate::sym::infer_type::get_level(sym(d), alpha.clone())?;
    let LevelView::Succ { a0: u } = sort_level.view() else {
        return Ok(rfl());
    };
    let us = List::<Level>::cons(u.clone(), List::nil());
    let result = match idx.to_small().filter(|&i| i < elems.len()) {
        Some(i) => crate::sym::sym_m::share(
            sym(d),
            Expr::app(
                Expr::app(Expr::r#const(OPTION_SOME.get().clone(), us), alpha.clone()),
                elems[i].clone(),
            ),
        )?,
        None => crate::sym::sym_m::share(
            sym(d),
            Expr::app(Expr::r#const(OPTION_NONE.get().clone(), us), alpha.clone()),
        )?,
    };
    let h = crate::sym::infer_type::mk_eq_refl(sym(d), result.clone())?;
    Ok(SResult::step(result, h, false, false))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

<<<<<<< branch
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array.0.Lean.Meta.Tactic.Cbv.getArrayLitElems?",
        boxed
    )]
    pub fn get_array_lit_elems_q(e: &Expr) -> lean_types::Option<lean_obj::LArray<Expr>> {
        lean_types::Option::from_option(
            super::get_array_lit_elems_q(e).map(lean_obj::LArray::from_vec),
        )
    }

||||||| base
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array.0.Lean.Meta.Tactic.Cbv.getArrayLitElems?"
    )]
    pub fn get_array_lit_elems_q(e: Expr) -> lean_types::Option<lean_obj::LArray<Expr>> {
        lean_types::Option::from_option(
            super::get_array_lit_elems_q(&e).map(lean_obj::LArray::from_vec),
        )
    }

=======
>>>>>>> main
    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array.0.Lean.Meta.Tactic.Cbv.simpArrayGetElem",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/Array.lean:26",
        keys = "c:GetElem.getElem:8 c:Array:1 * c:Nat:0 * o * * * *",
        phase = "eval"
    )]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array.0.Lean.Meta.Tactic.Cbv.simpArrayGetElem", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn simp_array_get_elem(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_array_get_elem(d, e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array.0.Lean.Meta.Tactic.Cbv.simpArrayGetElem?",
        lean_src = "Lean/Meta/Tactic/Cbv/BuiltinCbvSimprocs/Array.lean:37",
        keys = "c:GetElem?.getElem?:7 c:Array:1 * c:Nat:0 * o * * *",
        phase = "eval"
    )]
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array.0.Lean.Meta.Tactic.Cbv.simpArrayGetElem?", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn simp_array_get_elem_q(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_array_get_elem_q(d, e)
    }
}
