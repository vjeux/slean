//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Level.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of universe levels.

use crate::fmt::common_formatters::fmt_app_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_PAREN = "Lean.Parser.Level.paren";
    K_MAX = "Lean.Parser.Level.max";
    K_IMAX = "Lean.Parser.Level.imax";
}

/// `tk $levels:level*`: the keyword at argument 0 applied to the levels at argument 1.
fn keyword_app(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let mut terms = vec![arg(stx, 0)];
    terms.extend(args(&arg(stx, 1)));
    fmt_app_like(m, &terms)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Level.paren",
    decl = "Lean.Fmt.fmtLevelParen",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Level.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLevelParen", boxed)]
pub fn fmt_level_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PAREN.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let level = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, level, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Level.max",
    decl = "Lean.Fmt.fmtLevelMax",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Level.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLevelMax", boxed)]
pub fn fmt_level_max(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MAX.get()))?;
        keyword_app(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Level.imax",
    decl = "Lean.Fmt.fmtLevelIMax",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Level.lean:33"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLevelIMax", boxed)]
pub fn fmt_level_i_max(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IMAX.get()))?;
        keyword_app(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Level.hole",
    decl = "Lean.Fmt.fmtLevelHole",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Level.lean:38"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLevelHole", boxed)]
pub fn fmt_level_hole(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Level.addLit",
    decl = "Lean.Fmt.fmtAddLit",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Level.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAddLit", module = "Lean.Fmt.Formatters.Lean.Parser.Level")]
pub fn fmt_add_lit() -> InfixOperation {
    infix_operation(false, None)
}
