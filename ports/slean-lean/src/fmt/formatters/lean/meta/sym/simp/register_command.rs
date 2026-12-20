//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Sym/Simp/RegisterCommand.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    // `macro (name := _root_.…)` keeps `_root_` in the node kind; the quotation checks this kind.
    K_REGISTER_SYM_SIMP_ATTR = "Lean.Meta.Sym.Simp._root_.Lean.Parser.Command.registerSymSimpAttr";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Sym.Simp._root_.Lean.Parser.Command.registerSymSimpAttr",
    decl = "Lean.Fmt.fmtRegisterSymSimpAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Sym/Simp/RegisterCommand.lean:21"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterSymSimpAttr", boxed)]
pub fn fmt_register_sym_simp_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_SYM_SIMP_ATTR.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let id = arg_of(&stx, 2, K_IDENT.get())?;
        let register_tk = fmt(m, arg(&stx, 1))?;
        let id = fmt(m, id)?;
        let decl = l::pseudo_application(&[register_tk, id], l::PseudoApplicationFormat::default());
        fmt_decl_with_modifiers(m, doc_comment, None, &[], decl)
    })
}
