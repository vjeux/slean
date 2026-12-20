//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/List/Notation.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_array_lit;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_LIST_LIT = "term[_]";
    K_LIST_TREE_LIT = "listTreeLit";
}

#[lean_obj::builtin_fmt(
    "term[_]",
    decl = "Lean.Fmt.fmtListLit",
    lean_src = "Lean/Fmt/Formatters/Init/Data/List/Notation.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtListLit", boxed)]
pub fn fmt_list_lit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIST_LIT.get()))?;
        fmt_array_lit(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}

#[lean_obj::builtin_fmt(
    "listTreeLit",
    decl = "Lean.Fmt.fmtListTreeLit",
    lean_src = "Lean/Fmt/Formatters/Init/Data/List/Notation.lean:23"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtListTreeLit", boxed)]
pub fn fmt_list_tree_lit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIST_TREE_LIT.get()))?;
        fmt_array_lit(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}
