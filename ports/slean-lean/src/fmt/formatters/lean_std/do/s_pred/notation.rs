//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Do/SPred/Notation.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the notations of `Std.Do.SPred`.

use crate::fmt::formatters::prelude::*;

pub mod basic;

crate::static_name! {
    K_PURE = "Std.Do.term⌜_⌝";
    K_TAUTOLOGY = "Std.Do.term⊢ₛ_";
}

#[lean_obj::builtin_fmt(
    "Std.Do.term⌜_⌝",
    decl = "Lean.Fmt.fmtSPredPure",
    lean_src = "Lean/Fmt/Formatters/Std/Do/SPred/Notation.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSPredPure", boxed)]
pub fn fmt_s_pred_pure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PURE.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let p = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, p, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Std.Do.term⊢ₛ_",
    decl = "Lean.Fmt.fmtSPredTautology",
    lean_src = "Lean/Fmt/Formatters/Std/Do/SPred/Notation.lean:29"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSPredTautology", boxed)]
pub fn fmt_s_pred_tautology(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TAUTOLOGY.get()))?;
        let entails_tk = fmt(m, arg(&stx, 0))?;
        let p = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            entails_tk,
            p,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

#[lean_obj::builtin_infix_fmt(
    "Std.Do.term_⊣⊢ₛ_",
    decl = "Lean.Fmt.fmtSPredBientails",
    lean_src = "Lean/Fmt/Formatters/Std/Do/SPred/Notation.lean:37"
)]
#[lean_obj::lean_export(
    "Lean.Fmt.fmtSPredBientails",
    module = "Lean.Fmt.Formatters.Std.Do.SPred.Notation"
)]
pub fn fmt_s_pred_bientails() -> InfixOperation {
    infix_operation(true, Some((25, 25, 25)))
}
