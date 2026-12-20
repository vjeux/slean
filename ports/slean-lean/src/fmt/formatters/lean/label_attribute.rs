//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/LabelAttribute.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_REGISTER_LABEL_ATTR = "Lean._root_.Lean.Parser.Command.registerLabelAttr";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
}

// `macro (name := _root_.…)` keeps the `_root_` component in the node kind while dropping it from
// the parser declaration, so the kind is not the name the quotation refers to.
#[lean_obj::builtin_fmt(
    "Lean._root_.Lean.Parser.Command.registerLabelAttr",
    decl = "Lean.Fmt.fmtRegisterLabelAttr",
    lean_src = "Lean/Fmt/Formatters/Lean/LabelAttribute.lean:21"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRegisterLabelAttr", boxed)]
pub fn fmt_register_label_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REGISTER_LABEL_ATTR.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let id = arg_of(&stx, 2, K_IDENT.get())?;
        let register_tk = fmt(m, arg(&stx, 1))?;
        let id = fmt(m, id)?;
        let decl = l::pseudo_application(&[register_tk, id], l::PseudoApplicationFormat::default());
        fmt_decl_with_modifiers(m, doc_comment, None, &[], decl)
    })
}
