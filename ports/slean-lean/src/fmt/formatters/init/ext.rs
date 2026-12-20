//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Ext.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_named_argument_term;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_EXT_IFF = "Lean.Parser.Attr.extIff";
    K_EXT_FLAT = "Lean.Parser.Attr.extFlat";
    K_EXT_ATTR = "Lean.Parser.Attr.ext";
    K_TACTIC_EXT = "Lean.Elab.Tactic.Ext.ext";
    K_TACTIC_EXT1 = "Lean.Elab.Tactic.Ext.tacticExt1___";
    K_NUM = "num";
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.extIff",
    decl = "Lean.Fmt.fmtExtIff",
    lean_src = "Lean/Fmt/Formatters/Init/Ext.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExtIff", boxed)]
pub fn fmt_ext_iff(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXT_IFF.get()))?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            arg(&stx, 1),
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.extFlat",
    decl = "Lean.Fmt.fmtExtFlat",
    lean_src = "Lean/Fmt/Formatters/Init/Ext.lean:24"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExtFlat", boxed)]
pub fn fmt_ext_flat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXT_FLAT.get()))?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            arg(&stx, 1),
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.ext",
    decl = "Lean.Fmt.fmtExtAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Ext.lean:30"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExtAttr", boxed)]
pub fn fmt_ext_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXT_ATTR.get()))?;
        let ext_iff = opt_of(&stx, 1, Some(K_EXT_IFF.get()))?;
        let ext_flat = opt_of(&stx, 2, Some(K_EXT_FLAT.get()))?;
        let prio = opt_of(&stx, 3, None)?;
        let ext_tk = fmt(m, arg(&stx, 0))?;
        let ext_iff = fmt_opt(m, ext_iff)?;
        let ext_flat = fmt_opt(m, ext_flat)?;
        let prio = fmt_opt(m, prio)?;
        Ok(l::pseudo_application(
            &[ext_tk, ext_iff, ext_flat, prio],
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Tactic.Ext.ext",
    decl = "Lean.Fmt.fmtTacticExt",
    lean_src = "Lean/Fmt/Formatters/Init/Ext.lean:40"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticExt", boxed)]
pub fn fmt_tactic_ext(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_EXT.get()))?;
        let (colon_tk, depth) = match opt_group(&stx, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_NUM.get())?)),
            None => (None, None),
        };
        let ext_tk = fmt(m, arg(&stx, 0))?;
        let pats = fmt_array(m, &args(&arg(&stx, 1)))?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let depth = fmt_opt(m, depth)?;
        let pats = l::fill(&pats);
        let annotated_pats =
            l::type_ascription(pats, colon_tk, depth, l::InfixOperatorFormat::dense());
        Ok(l::pseudo_application(
            &[ext_tk, annotated_pats],
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Tactic.Ext.tacticExt1___",
    decl = "Lean.Fmt.fmtTacticExt1",
    lean_src = "Lean/Fmt/Formatters/Init/Ext.lean:52"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticExt1", boxed)]
pub fn fmt_tactic_ext1(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TACTIC_EXT1.get()))?;
        let ext1_tk = fmt(m, arg(&stx, 0))?;
        let pats = fmt_array(m, &args(&arg(&stx, 1)))?;
        let mut terms = vec![ext1_tk];
        terms.extend(pats);
        Ok(l::pseudo_application(
            &terms,
            l::PseudoApplicationFormat::default(),
        ))
    })
}
