//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Attr.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the builtin attributes.

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SIMPLE = "Lean.Parser.Attr.simple";
    K_MACRO = "Lean.Parser.Attr.macro";
    K_EXPORT = "Lean.Parser.Attr.export";
    K_RECURSOR = "Lean.Parser.Attr.recursor";
    K_INSTANCE = "Lean.Parser.Attr.instance";
    K_DEFAULT_INSTANCE = "Lean.Parser.Attr.default_instance";
    K_SPECIALIZE = "Lean.Parser.Attr.specialize";
    K_EXTERN_ENTRY = "Lean.Parser.Attr.externEntry";
    K_EXTERN = "Lean.Parser.Attr.extern";
    K_TACTIC_ALT = "Lean.Parser.Attr.tactic_alt";
    K_TACTIC_TAG = "Lean.Parser.Attr.tactic_tag";
    K_TACTIC_NAME = "Lean.Parser.Attr.tactic_name";
    K_IDENT = "ident";
    K_NUM = "num";
    K_STR = "str";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `tk t`: the keyword at argument 0 applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, t]))
}

/// `tk args*`: the keyword at argument 0 applied to the formatted array at argument 1.
fn keyword_applied_to_array(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let args = fmt_array(m, &args(&arg(stx, 1)))?;
    let mut terms = vec![tk];
    terms.extend(args);
    Ok(pseudo_app(&terms))
}

/// `tk $[$prio?:prio]?`: the keyword at argument 0 applied to the optional priority.
fn keyword_with_prio(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let prio = opt_of(stx, 1, None)?;
    let tk = fmt(m, arg(stx, 0))?;
    let prio = fmt_opt(m, prio)?;
    Ok(pseudo_app(&[tk, prio]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.simple",
    decl = "Lean.Fmt.fmtSimpleAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpleAttr", boxed)]
pub fn fmt_simple_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPLE.get()))?;
        let id = arg_of(&stx, 0, K_IDENT.get())?;
        let arg_q = opt_of(&stx, 1, None)?;
        let id = fmt(m, id)?;
        let arg_q = fmt_opt(m, arg_q)?;
        Ok(pseudo_app(&[id, arg_q]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.macro",
    decl = "Lean.Fmt.fmtMacroAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:26"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMacroAttr", boxed)]
pub fn fmt_macro_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MACRO.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.export",
    decl = "Lean.Fmt.fmtExportAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExportAttr", boxed)]
pub fn fmt_export_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXPORT.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.recursor",
    decl = "Lean.Fmt.fmtRecursorAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:42"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRecursorAttr", boxed)]
pub fn fmt_recursor_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RECURSOR.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_NUM.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.class",
    decl = "Lean.Fmt.fmtClassAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:50"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClassAttr", boxed)]
pub fn fmt_class_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.instance",
    decl = "Lean.Fmt.fmtInstanceAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:53"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInstanceAttr", boxed)]
pub fn fmt_instance_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INSTANCE.get()))?;
        keyword_with_prio(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.default_instance",
    decl = "Lean.Fmt.fmtDefaultInstanceAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:61"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDefaultInstanceAttr", boxed)]
pub fn fmt_default_instance_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEFAULT_INSTANCE.get()))?;
        keyword_with_prio(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.specialize",
    decl = "Lean.Fmt.fmtSpecializeAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:69"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSpecializeAttr", boxed)]
pub fn fmt_specialize_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SPECIALIZE.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.externEntry",
    decl = "Lean.Fmt.fmtExternEntry",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:77"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExternEntry", boxed)]
pub fn fmt_extern_entry(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXTERN_ENTRY.get()))?;
        let id = opt_of(&stx, 0, None)?;
        let inline_tk = opt_of(&stx, 1, None)?;
        let val = arg_of(&stx, 2, K_STR.get())?;
        let id = fmt_opt(m, id)?;
        let inline_tk = fmt_opt(m, inline_tk)?;
        let val = fmt(m, val)?;
        Ok(pseudo_app(&[id, inline_tk, val]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.extern",
    decl = "Lean.Fmt.fmtExternAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:86"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExternAttr", boxed)]
pub fn fmt_extern_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXTERN.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.tactic_alt",
    decl = "Lean.Fmt.fmtTacticAltAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:94"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticAltAttr", boxed)]
pub fn fmt_tactic_alt_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_ALT.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.tactic_tag",
    decl = "Lean.Fmt.fmtTacticTagAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:102"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticTagAttr", boxed)]
pub fn fmt_tactic_tag_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_TAG.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.tactic_name",
    decl = "Lean.Fmt.fmtTacticNameAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Attr.lean:110"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticNameAttr", boxed)]
pub fn fmt_tactic_name_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_NAME.get()))?;
        keyword_applied(m, &stx)
    })
}
