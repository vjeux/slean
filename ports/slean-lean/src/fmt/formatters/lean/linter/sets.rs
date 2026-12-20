//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Linter/Sets.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REGISTER_LINTER_SET = "Lean.Linter.command_Register_linter_set_:=_";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.Linter.command_Register_linter_set_:=_",
    decl = "Lean.Fmt.fmtRegisterLinterSet",
    lean_src = "Lean/Fmt/Formatters/Lean/Linter/Sets.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterLinterSet", boxed)]
pub fn fmt_register_linter_set(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_LINTER_SET.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let name = arg_of(&stx, 2, K_IDENT.get())?;
        let register_tk = fmt(m, arg(&stx, 1))?;
        let name = fmt(m, name)?;
        let colon_eq_tk = fmt(m, arg(&stx, 3))?;
        let decls = fmt_array(m, &args(&arg(&stx, 4)))?;
        let decls = l::fill(&decls);
        let signature =
            l::pseudo_application(&[register_tk, name], l::PseudoApplicationFormat::default());
        let decl = l::assignment_declaration(signature, colon_eq_tk, decls, false);
        fmt_decl_with_modifiers(m, doc_comment, None, &[], decl)
    })
}
