//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Elab/AuxDef.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_AUX_DEF = "Lean.Elab.Command.aux_def";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_ATTRIBUTES = "Lean.Parser.Term.attributes";
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Command.aux_def",
    decl = "Lean.Fmt.fmtAuxDef",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/AuxDef.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAuxDef", boxed)]
pub fn fmt_aux_def(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_AUX_DEF.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let attributes = opt_of(&stx, 1, Some(K_ATTRIBUTES.get()))?;
        let aux_def_tk = fmt(m, arg(&stx, 3))?;
        let suggestions = fmt_array(m, &args(&arg(&stx, 4)))?;
        let colon_tk = fmt(m, arg(&stx, 5))?;
        let type_ = fmt(m, arg(&stx, 6))?;
        let colon_eq_tk = fmt(m, arg(&stx, 7))?;
        let body = fmt(m, arg(&stx, 8))?;
        let mut lvals = vec![aux_def_tk];
        lvals.extend(suggestions);
        let signature = l::global_signature(&lvals, &[], colon_tk, type_);
        let decl = l::assignment_declaration(signature, colon_eq_tk, body, false);
        fmt_decl_with_modifiers(m, doc_comment, attributes, &[Some(arg(&stx, 2))], decl)
    })
}
