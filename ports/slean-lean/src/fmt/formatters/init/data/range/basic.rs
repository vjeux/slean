//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Range/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_UPPER_BOUND = "Std.Legacy.Range.term[:_]";
    K_BOUNDS = "Std.Legacy.Range.term[_:_]";
    K_UPPER_BOUND_WITH_STEP = "Std.Legacy.Range.term[:_:_]";
    K_BOUNDS_WITH_STEP = "Std.Legacy.Range.term[_:_:_]";
}

/// `.sparse (spacing := false)`
fn sparse_without_spacing() -> l::InfixOperatorFormat {
    l::InfixOperatorFormat::Sparse {
        hard_nested_first_operand: true,
        trailing_operator: false,
        spacing: false,
        aligned_operators: false,
        separate_final_operand: false,
    }
}

#[lean_obj::builtin_fmt(
    "Std.Legacy.Range.term[:_]",
    decl = "Lean.Fmt.fmtLegacyRangeUpperBound",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Basic.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLegacyRangeUpperBound", boxed)]
pub fn fmt_legacy_range_upper_bound(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UPPER_BOUND.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let colon_tk = fmt(m, arg(&stx, 1))?;
        let stop = fmt(m, arg(&stx, 2))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let bounds = l::atomic(&[colon_tk, stop]);
        Ok(l::bracketed(
            lb_tk,
            bounds,
            rb_tk,
            l::BracketFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Std.Legacy.Range.term[_:_]",
    decl = "Lean.Fmt.fmtLegacyRangeBounds",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Basic.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLegacyRangeBounds", boxed)]
pub fn fmt_legacy_range_bounds(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BOUNDS.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let start = fmt(m, arg(&stx, 1))?;
        let colon_tk = fmt(m, arg(&stx, 2))?;
        let stop = fmt(m, arg(&stx, 3))?;
        let rb_tk = fmt(m, arg(&stx, 4))?;
        let bounds = l::infix_operator(&[start, colon_tk, stop], sparse_without_spacing());
        Ok(l::bracketed(
            lb_tk,
            bounds,
            rb_tk,
            l::BracketFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Std.Legacy.Range.term[:_:_]",
    decl = "Lean.Fmt.fmtLegacyRangeUpperBoundWithStep",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Basic.lean:40"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLegacyRangeUpperBoundWithStep", boxed)]
pub fn fmt_legacy_range_upper_bound_with_step(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UPPER_BOUND_WITH_STEP.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let lower_colon_tk = fmt(m, arg(&stx, 1))?;
        let stop = fmt(m, arg(&stx, 2))?;
        let upper_colon_tk = fmt(m, arg(&stx, 3))?;
        let step = fmt(m, arg(&stx, 4))?;
        let rb_tk = fmt(m, arg(&stx, 5))?;
        let bounds = l::infix_operator(&[stop, upper_colon_tk, step], sparse_without_spacing());
        let bounds = l::atomic(&[lower_colon_tk, bounds]);
        Ok(l::bracketed(
            lb_tk,
            bounds,
            rb_tk,
            l::BracketFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Std.Legacy.Range.term[_:_:_]",
    decl = "Lean.Fmt.fmtLegacyRangeBoundsWithStep",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Basic.lean:54"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLegacyRangeBoundsWithStep", boxed)]
pub fn fmt_legacy_range_bounds_with_step(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BOUNDS_WITH_STEP.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let start = fmt(m, arg(&stx, 1))?;
        let lower_colon_tk = fmt(m, arg(&stx, 2))?;
        let stop = fmt(m, arg(&stx, 3))?;
        let upper_colon_tk = fmt(m, arg(&stx, 4))?;
        let step = fmt(m, arg(&stx, 5))?;
        let rb_tk = fmt(m, arg(&stx, 6))?;
        let bounds = l::infix_operator(
            &[start, lower_colon_tk, stop, upper_colon_tk, step],
            sparse_without_spacing(),
        );
        Ok(l::bracketed(
            lb_tk,
            bounds,
            rb_tk,
            l::BracketFormat::dense(),
        ))
    })
}
