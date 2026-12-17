//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Array.lean` (Copyright Lean FRO,
//! Apache 2.0): `Array.reduceGetElem`, `Array.reduceGetElem?` and
//! `Array.reduceGetElem!`.

use super::*;

crate::static_name! {
    N_GET_ELEM = "GetElem.getElem";
    N_GET_ELEM_Q = "GetElem?.getElem?";
    N_GET_ELEM_BANG = "GetElem?.getElem!";
}

fn literal(m: &mut SimpM<'_>, xs: &Expr, n: &Expr) -> R<Option<(Vec<Expr>, usize)>> {
    let Some(n) = super::nat::from_expr(m, n)? else {
        return Ok(None);
    };
    let Some(xs) = crate::meta::lit_values::get_array_lit_q(m.meta_m(), xs)? else {
        return Ok(None);
    };
    Ok(Some((xs, n.to_u64().map_or(usize::MAX, |n| n as usize))))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Array.reduceGetElem`: `#[...][n]` for a literal `n`. Out of bounds, `xs[n]!` reports the
    /// runtime's panic (`lean_array_get_panic`) and gives `default`.
    #[lean_obj::builtin_dsimproc(
        decl = "Array.reduceGetElem",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Array.lean:18",
        keys = "c:GetElem.getElem:8 c:Array:1 * c:Nat:0 * * * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Array.reduceGetElem", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_get_elem(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_GET_ELEM.get(), 8) else {
            return Ok(dcontinue());
        };
        let Some((xs, n)) = literal(m, &args[5], &args[6])? else {
            return Ok(dcontinue());
        };
        let r = if n < xs.len() {
            xs[n].clone()
        } else {
            ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                ::lean_obj::retype_ref(crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get()),
                lean_obj::LString::new("Error: index out of bounds"),
            ))
        };
        Ok(TransformStep::done(r))
    }

    /// `Array.reduceGetElem?`.
    #[lean_obj::builtin_dsimproc(
        decl = "Array.reduceGetElem?",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Array.lean:26",
        keys = "c:GetElem?.getElem?:7 c:Array:1 * c:Nat:0 * * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Array.reduceGetElem?", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_get_elem_q(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_GET_ELEM_Q.get(), 7) else {
            return Ok(dcontinue());
        };
        let Some((xs, n)) = literal(m, &args[5], &args[6])? else {
            return Ok(dcontinue());
        };
        let alpha = args[2].clone();
        let r = if n < xs.len() {
            crate::meta::app_builder::mk_some(m.meta_m(), alpha, xs[n].clone())?
        } else {
            crate::meta::app_builder::mk_none(m.meta_m(), alpha)?
        };
        Ok(TransformStep::done(r))
    }

    /// `Array.reduceGetElem!`.
    #[lean_obj::builtin_dsimproc(
        decl = "Array.reduceGetElem!",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Array.lean:35",
        keys = "c:GetElem?.getElem!:8 c:Array:1 * c:Nat:0 * * * * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Array.reduceGetElem!", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_get_elem_bang(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_GET_ELEM_BANG.get(), 8) else {
            return Ok(dcontinue());
        };
        let Some((xs, n)) = literal(m, &args[6], &args[7])? else {
            return Ok(dcontinue());
        };
        let r = if n < xs.len() {
            xs[n].clone()
        } else {
            crate::meta::app_builder::mk_default(m.meta_m(), args[2].clone())?
        };
        Ok(TransformStep::done(r))
    }
}
