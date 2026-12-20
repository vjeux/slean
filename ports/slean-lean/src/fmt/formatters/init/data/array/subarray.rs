//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Array/Subarray.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_BOUNDS = "Array.term__[_:_]";
    K_LOWER_BOUND = "Array.term__[_:]";
    K_UPPER_BOUND = "Array.term__[:_]";
}

/// `fmtSubarraySlice`
pub fn fmt_subarray_slice(
    a: TaggedDoc,
    lb_tk: TaggedDoc,
    bounds: TaggedDoc,
    rb_tk: TaggedDoc,
) -> TaggedDoc {
    let slice = l::bracketed(lb_tk, bounds, rb_tk, l::BracketFormat::dense());
    p::mk_self_delimited(l::atomic(&[a, slice]), false)
}

#[lean_obj::builtin_fmt(
    "Array.term__[_:_]",
    decl = "Lean.Fmt.fmtSubarrayBounds",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Array/Subarray.lean:21"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubarrayBounds", boxed)]
pub fn fmt_subarray_bounds(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BOUNDS.get()))?;
        let a = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let start = fmt(m, arg(&stx, 2))?;
        let colon_tk = fmt(m, arg(&stx, 3))?;
        let stop = fmt(m, arg(&stx, 4))?;
        let rb_tk = fmt(m, arg(&stx, 5))?;
        let format = l::InfixOperatorFormat::Sparse {
            hard_nested_first_operand: true,
            trailing_operator: false,
            spacing: false,
            aligned_operators: false,
            separate_final_operand: false,
        };
        let bounds = l::infix_operator(&[start, colon_tk, stop], format);
        Ok(fmt_subarray_slice(a, lb_tk, bounds, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Array.term__[_:]",
    decl = "Lean.Fmt.fmtSubarrayLowerBound",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Array/Subarray.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubarrayLowerBound", boxed)]
pub fn fmt_subarray_lower_bound(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LOWER_BOUND.get()))?;
        let a = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let start = fmt(m, arg(&stx, 2))?;
        let colon_tk = fmt(m, arg(&stx, 3))?;
        let rb_tk = fmt(m, arg(&stx, 4))?;
        let bounds = l::atomic(&[start, colon_tk]);
        Ok(fmt_subarray_slice(a, lb_tk, bounds, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Array.term__[:_]",
    decl = "Lean.Fmt.fmtSubarrayUpperBound",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Array/Subarray.lean:46"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSubarrayUpperBound", boxed)]
pub fn fmt_subarray_upper_bound(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UPPER_BOUND.get()))?;
        let a = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let colon_tk = fmt(m, arg(&stx, 2))?;
        let stop = fmt(m, arg(&stx, 3))?;
        let rb_tk = fmt(m, arg(&stx, 4))?;
        let bounds = l::atomic(&[colon_tk, stop]);
        Ok(fmt_subarray_slice(a, lb_tk, bounds, rb_tk))
    })
}
