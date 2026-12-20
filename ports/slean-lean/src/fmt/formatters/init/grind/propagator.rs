//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Grind/Propagator.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::init::simproc::fmt_simproc_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_GRIND_PROPAGATOR = "Lean.Parser.command_Grind_propagator___(_):=_";
    K_BUILTIN_GRIND_PROPAGATOR = "Lean.Parser.command_Builtin_grind_propagator____:=_";
    K_GRIND_PROPAGATOR_BUILTIN_ATTR = "Lean.Parser.grindPropagatorBuiltinAttr";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Grind_propagator___(_):=_",
    decl = "Lean.Fmt.fmtGrindPropagator",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Propagator.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindPropagator", boxed)]
pub fn fmt_grind_propagator(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_PROPAGATOR.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let decl_id = arg_of(&stx, 3, K_IDENT.get())?;
        let op = arg_of(&stx, 5, K_IDENT.get())?;
        fmt_simproc_like(
            m,
            doc_comment,
            &[],
            arg(&stx, 1),
            Some(arg(&stx, 2)),
            None,
            None,
            None,
            decl_id,
            arg(&stx, 4),
            op,
            arg(&stx, 6),
            arg(&stx, 7),
            arg(&stx, 8),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.command_Builtin_grind_propagator____:=_",
    decl = "Lean.Fmt.fmtBuiltinGrindPropagator",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Propagator.lean:29"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinGrindPropagator", boxed)]
pub fn fmt_builtin_grind_propagator(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BUILTIN_GRIND_PROPAGATOR.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let decl_id = arg_of(&stx, 2, K_IDENT.get())?;
        let op = arg_of(&stx, 4, K_IDENT.get())?;
        let builtin_grind_propagator_tk = fmt(m, arg(&stx, 1))?;
        let decl_id = fmt(m, decl_id)?;
        let direction = fmt(m, arg(&stx, 3))?;
        let op = fmt(m, op)?;
        let colon_eq_tk = fmt(m, arg(&stx, 5))?;
        let body = fmt(m, arg(&stx, 6))?;
        let trigger = l::prefix_operator(direction, op, l::PrefixOperatorFormat::WithSpacing);
        let signature = l::pseudo_application(
            &[builtin_grind_propagator_tk, decl_id, trigger],
            l::PseudoApplicationFormat::default(),
        );
        let decl = l::assignment_declaration(signature, colon_eq_tk, body, false);
        fmt_decl_with_modifiers(m, doc_comment, None, &[], decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.grindPropagatorBuiltinAttr",
    decl = "Lean.Fmt.fmtGrindPropagatorBuiltinAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Propagator.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindPropagatorBuiltinAttr", boxed)]
pub fn fmt_grind_propagator_builtin_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_PROPAGATOR_BUILTIN_ATTR.get()))?;
        let op = arg_of(&stx, 2, K_IDENT.get())?;
        let builtin_grind_propagator_tk = fmt(m, arg(&stx, 0))?;
        let direction = fmt(m, arg(&stx, 1))?;
        let op = fmt(m, op)?;
        let keyword = l::spaced_atomic(&[builtin_grind_propagator_tk, direction]);
        Ok(l::pseudo_application(
            &[keyword, op],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
