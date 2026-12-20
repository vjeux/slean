//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Elab/Tactic/Config.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_decl_with_modifiers;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_CONFIG_ELAB = "Lean.Elab.Tactic.configElab";
    K_COMMAND_CONFIG_ELAB = "Lean.Elab.Tactic.commandConfigElab";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
}

/// `fmtDeclareConfigElabLegacy`: formats the deprecated `declare_*_config_elab_legacy` commands,
/// which only differ in their keyword.
pub fn fmt_declare_config_elab_legacy(
    m: &mut FmtM<'_>,
    doc_comment_q: Option<Syntax>,
    decl_tk: Syntax,
    elab_id: Syntax,
    type_id: Syntax,
) -> R<TaggedDoc> {
    let decl_tk = fmt(m, decl_tk)?;
    let elab_id = fmt(m, elab_id)?;
    let type_id = fmt(m, type_id)?;
    let decl = l::pseudo_application(
        &[decl_tk, elab_id, type_id],
        l::PseudoApplicationFormat::default(),
    );
    fmt_decl_with_modifiers(m, doc_comment_q, None, &[], decl)
}

/// `$[$docComment?:docComment]? <keyword> $elabId:ident $typeId:ident`
fn declare_config_elab_legacy(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let elab_id = arg_of(stx, 2, K_IDENT.get())?;
    let type_id = arg_of(stx, 3, K_IDENT.get())?;
    fmt_declare_config_elab_legacy(m, doc_comment, arg(stx, 1), elab_id, type_id)
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Tactic.configElab",
    decl = "Lean.Fmt.fmtConfigElabLegacy",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/Tactic/Config.lean:32"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigElabLegacy", boxed)]
pub fn fmt_config_elab_legacy(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ELAB.get()))?;
        declare_config_elab_legacy(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Tactic.commandConfigElab",
    decl = "Lean.Fmt.fmtCommandConfigElabLegacy",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/Tactic/Config.lean:39"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCommandConfigElabLegacy", boxed)]
pub fn fmt_command_config_elab_legacy(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_COMMAND_CONFIG_ELAB.get()))?;
        declare_config_elab_legacy(m, &stx)
    })
}
