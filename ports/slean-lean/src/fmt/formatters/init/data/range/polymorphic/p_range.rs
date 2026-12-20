//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean` (Copyright Lean FRO, Apache 2.0).

use crate::core::rt::names::name;
use crate::fmt::formatters::prelude::*;
use lean_obj::LeanLazy;

// The range notations' kinds: each last component contains dots, which `static_name!` would split.
static K_RCO: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_..._"]));
static K_RCO_EXCL: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_...<_"]));
static K_RCC: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_...=_"]));
static K_ROO: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_<..._"]));
static K_ROO_EXCL: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_<...<_"]));
static K_ROC: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_<...=_"]));
static K_RIO: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term*..._"]));
static K_RIO_EXCL: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term*...<_"]));
static K_RIC: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term*...=_"]));
static K_RCI: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_...*"]));
static K_ROI: LeanLazy<Name> = LeanLazy::new(|| name(&["Std", "term_<...*"]));

/// `fmtRange`
pub fn fmt_range(m: &mut FmtM<'_>, lhs: Syntax, op: Syntax, rhs: Syntax) -> R<TaggedDoc> {
    let lhs = fmt(m, lhs)?;
    let op = fmt(m, op)?;
    let rhs = fmt(m, rhs)?;
    let format = l::InfixOperatorFormat::Dense {
        hard_nested_first_operand: true,
        trailing_operator: false,
        spacing: false,
        respect_pseudo_alignment: true,
    };
    Ok(p::mk_self_delimited(
        l::infix_operator(&[lhs, op, rhs], format),
        false,
    ))
}

/// `fmtPrefixRange`
pub fn fmt_prefix_range(m: &mut FmtM<'_>, op: Syntax, rhs: Syntax) -> R<TaggedDoc> {
    let op = fmt(m, op)?;
    let rhs = fmt(m, rhs)?;
    Ok(p::mk_self_delimited(
        l::prefix_operator(op, rhs, l::PrefixOperatorFormat::WithoutSpacing),
        false,
    ))
}

/// `fmtPostfixRange`
pub fn fmt_postfix_range(m: &mut FmtM<'_>, lhs: Syntax, op: Syntax) -> R<TaggedDoc> {
    let lhs = fmt(m, lhs)?;
    let op = fmt(m, op)?;
    Ok(p::mk_self_delimited(
        l::postfix_operator(lhs, op, l::PostfixOperatorFormat::WithoutSpacing),
        false,
    ))
}

/// `$a:term <op> $b:term`, the node of kind `k`.
fn range(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    fmt_range(m, arg(stx, 0), arg(stx, 1), arg(stx, 2))
}

/// `<op> $b:term`, the node of kind `k`.
fn prefix_range(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    fmt_prefix_range(m, arg(stx, 0), arg(stx, 1))
}

/// `$a:term <op>`, the node of kind `k`.
fn postfix_range(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    fmt_postfix_range(m, arg(stx, 0), arg(stx, 1))
}

#[lean_obj::builtin_fmt(
    "Std.«term_..._»",
    decl = "Lean.Fmt.fmtRangeRco",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:33"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRco", boxed)]
pub fn fmt_range_rco(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| range(m, &stx, K_RCO.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_...<_»",
    decl = "Lean.Fmt.fmtRangeRcoExcl",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:38"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRcoExcl", boxed)]
pub fn fmt_range_rco_excl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| range(m, &stx, K_RCO_EXCL.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_...=_»",
    decl = "Lean.Fmt.fmtRangeRcc",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRcc", boxed)]
pub fn fmt_range_rcc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| range(m, &stx, K_RCC.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_<..._»",
    decl = "Lean.Fmt.fmtRangeRoo",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:48"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRoo", boxed)]
pub fn fmt_range_roo(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| range(m, &stx, K_ROO.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_<...<_»",
    decl = "Lean.Fmt.fmtRangeRooExcl",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:53"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRooExcl", boxed)]
pub fn fmt_range_roo_excl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| range(m, &stx, K_ROO_EXCL.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_<...=_»",
    decl = "Lean.Fmt.fmtRangeRoc",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:58"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRoc", boxed)]
pub fn fmt_range_roc(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| range(m, &stx, K_ROC.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term*..._»",
    decl = "Lean.Fmt.fmtRangeRio",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:63"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRio", boxed)]
pub fn fmt_range_rio(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| prefix_range(m, &stx, K_RIO.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term*...<_»",
    decl = "Lean.Fmt.fmtRangeRioExcl",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:68"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRioExcl", boxed)]
pub fn fmt_range_rio_excl(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| prefix_range(m, &stx, K_RIO_EXCL.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term*...=_»",
    decl = "Lean.Fmt.fmtRangeRic",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:73"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRic", boxed)]
pub fn fmt_range_ric(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| prefix_range(m, &stx, K_RIC.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_...*»",
    decl = "Lean.Fmt.fmtRangeRci",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:78"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRci", boxed)]
pub fn fmt_range_rci(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| postfix_range(m, &stx, K_RCI.get()))
}

#[lean_obj::builtin_fmt(
    "Std.«term_<...*»",
    decl = "Lean.Fmt.fmtRangeRoi",
    lean_src = "Lean/Fmt/Formatters/Init/Data/Range/Polymorphic/PRange.lean:83"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRangeRoi", boxed)]
pub fn fmt_range_roi(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| postfix_range(m, &stx, K_ROI.get()))
}
