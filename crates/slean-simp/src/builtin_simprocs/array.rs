//! Port of `BuiltinSimprocs/Array.lean`: `Array.reduceGetElem?` and `Array.reduceGetElem!`.
//! `Array.reduceGetElem` stays compiled: its `xs[n]!` panics through the runtime when the index is
//! out of bounds.

use super::*;

slean_core::static_name! {
    N_GET_ELEM_Q = "GetElem?.getElem?";
    N_GET_ELEM_BANG = "GetElem?.getElem!";
}

fn literal(m: &mut SimpM<'_>, xs: &Expr, n: &Expr) -> R<Option<(Vec<Expr>, usize)>> {
    let Some(n) = super::nat::from_expr(m, n)? else {
        return Ok(None);
    };
    let Some(xs) = slean_meta::lit_values::get_array_lit_q(m.meta_m(), xs)? else {
        return Ok(None);
    };
    Ok(Some((xs, n.to_u64().map_or(usize::MAX, |n| n as usize))))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Array.reduceGetElem?`.
    pub fn reduce_get_elem_q(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        let Some(args) = let_expr_m(m, &e, N_GET_ELEM_Q.get(), 7) else {
            return Ok(dcontinue());
        };
        let Some((xs, n)) = literal(m, &args[5], &args[6])? else {
            return Ok(dcontinue());
        };
        let alpha = args[2].clone();
        let r = if n < xs.len() {
            slean_meta::app_builder::mk_some(m.meta_m(), alpha, xs[n].clone())?
        } else {
            slean_meta::app_builder::mk_none(m.meta_m(), alpha)?
        };
        Ok(TransformStep::done(r))
    }

    /// `Array.reduceGetElem!`.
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
            slean_meta::app_builder::mk_default(m.meta_m(), args[2].clone())?
        };
        Ok(TransformStep::done(r))
    }
}
