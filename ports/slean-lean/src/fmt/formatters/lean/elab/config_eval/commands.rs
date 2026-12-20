//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{fmt_binders, fmt_decl_with_modifiers, fmt_seq};
use crate::fmt::formatters::lean::parser::term::convert_bracketed_binders;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ENSURE_EVAL_TERM_INSTANCE = "Lean.Elab.ConfigEval.ensureEvalTermInstance";
    K_ENSURE_EVAL_EXPR_INSTANCE = "Lean.Elab.ConfigEval.ensureEvalExprInstance";
    K_ENSURE_EVAL_TERM_EXPR_INSTANCES = "Lean.Elab.ConfigEval.ensureEvalTermExprInstances";
    K_DERIVE_EVAL_EXPR_USING_META = "Lean.Elab.ConfigEval.deriveEvalExprUsingMeta";
    K_CONFIG_ENTRY_OMIT = "Lean.Elab.ConfigEval.configEntryOmit";
    K_CONFIG_ENTRY_HANDLER_KEY_PREFIX = "Lean.Elab.ConfigEval.configEntryHandlerKeyPrefix";
    K_CONFIG_ENTRY_HANDLER_KEY_WILDCARD = "Lean.Elab.ConfigEval.configEntryHandlerKeyWildcard";
    K_CONFIG_ENTRY_HANDLER_KEY = "Lean.Elab.ConfigEval.configEntryHandlerKey";
    K_CONFIG_ENTRY_HANDLER = "Lean.Elab.ConfigEval.configEntryHandler";
    K_CONFIG_ENTRY = "Lean.Elab.ConfigEval.configEntry";
    K_CONFIG_ENTRIES = "Lean.Elab.ConfigEval.configEntries";
    K_DEF_EVAL_CONFIG_ITEM_CMD = "Lean.Elab.ConfigEval.defEvalConfigItemCmd";
    K_DECLARE_CORE_CONFIG_ELAB = "Lean.Elab.ConfigEval.declareCoreConfigElab";
    K_DECLARE_TERM_CONFIG_ELAB = "Lean.Elab.ConfigEval.declareTermConfigElab";
    K_DECLARE_TACTIC_CONFIG = "Lean.Elab.ConfigEval.declareTacticConfig";
    K_DECLARE_COMMAND_CONFIG = "Lean.Elab.ConfigEval.declareCommandConfig";
    K_ATTR_KIND = "Lean.Parser.Term.attrKind";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
}

/// `fmtEnsureEvalInstance`: formats the `<visibility> <attrKind> <keyword> <type>`
/// instance-ensuring commands.
pub fn fmt_ensure_eval_instance(
    m: &mut FmtM<'_>,
    visibility_q: Option<Syntax>,
    attr_kind: Syntax,
    keyword_tk: Syntax,
    type_: Syntax,
) -> R<TaggedDoc> {
    let keyword_tk = fmt(m, keyword_tk)?;
    let type_ = fmt(m, type_)?;
    let decl = l::pseudo_application(&[keyword_tk, type_], l::PseudoApplicationFormat::default());
    fmt_decl_with_modifiers(m, None, None, &[visibility_q, Some(attr_kind)], decl)
}

/// `$[$visibility?:visibility]? $attrKind:attrKind <keyword> $type:term`
fn ensure_eval_instance(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let visibility = opt_of(stx, 0, None)?;
    let attr_kind = arg_of(stx, 1, K_ATTR_KIND.get())?;
    fmt_ensure_eval_instance(m, visibility, attr_kind, arg(stx, 2), arg(stx, 3))
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.ensureEvalTermInstance",
    decl = "Lean.Fmt.fmtEnsureEvalTermInstance",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:30"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEnsureEvalTermInstance", boxed)]
pub fn fmt_ensure_eval_term_instance(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENSURE_EVAL_TERM_INSTANCE.get()))?;
        ensure_eval_instance(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.ensureEvalExprInstance",
    decl = "Lean.Fmt.fmtEnsureEvalExprInstance",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:37"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEnsureEvalExprInstance", boxed)]
pub fn fmt_ensure_eval_expr_instance(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENSURE_EVAL_EXPR_INSTANCE.get()))?;
        ensure_eval_instance(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.ensureEvalTermExprInstances",
    decl = "Lean.Fmt.fmtEnsureEvalTermExprInstances",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:44"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEnsureEvalTermExprInstances", boxed)]
pub fn fmt_ensure_eval_term_expr_instances(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ENSURE_EVAL_TERM_EXPR_INSTANCES.get()))?;
        ensure_eval_instance(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.deriveEvalExprUsingMeta",
    decl = "Lean.Fmt.fmtDeriveEvalExprUsingMeta",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:52"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeriveEvalExprUsingMeta", boxed)]
pub fn fmt_derive_eval_expr_using_meta(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DERIVE_EVAL_EXPR_USING_META.get()))?;
        ensure_eval_instance(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.configEntryOmit",
    decl = "Lean.Fmt.fmtConfigEntryOmit",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:60"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigEntryOmit", boxed)]
pub fn fmt_config_entry_omit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ENTRY_OMIT.get()))?;
        let omit_tk = fmt(m, arg(&stx, 0))?;
        let fields = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        Ok(l::keyword_prefixed_sep_fill(
            omit_tk,
            ",",
            fields,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.configEntryHandlerKeyPrefix",
    decl = "Lean.Fmt.fmtConfigEntryHandlerKeyPrefix",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:68"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigEntryHandlerKeyPrefix", boxed)]
pub fn fmt_config_entry_handler_key_prefix(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ENTRY_HANDLER_KEY_PREFIX.get()))?;
        let key = arg_of(&stx, 0, K_IDENT.get())?;
        let (dot_tk, star_tk) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let key = fmt(m, key)?;
        let dot_tk = fmt_opt(m, dot_tk)?;
        let star_tk = fmt_opt(m, star_tk)?;
        Ok(l::atomic(&[key, dot_tk, star_tk]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.configEntryHandlerKey",
    decl = "Lean.Fmt.fmtConfigEntryHandlerKey",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:77"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigEntryHandlerKey", boxed)]
pub fn fmt_config_entry_handler_key(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ENTRY_HANDLER_KEY.get()))?;
        let key = arg(&stx, 0);
        check(
            is_of_kind(&key, K_CONFIG_ENTRY_HANDLER_KEY_PREFIX.get())
                || is_of_kind(&key, K_CONFIG_ENTRY_HANDLER_KEY_WILDCARD.get()),
        )?;
        fmt(m, key)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.configEntryHandler",
    decl = "Lean.Fmt.fmtConfigEntryHandler",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:83"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigEntryHandler", boxed)]
pub fn fmt_config_entry_handler(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ENTRY_HANDLER.get()))?;
        let key = arg_of(&stx, 1, K_CONFIG_ENTRY_HANDLER_KEY.get())?;
        let option_tk = fmt(m, arg(&stx, 0))?;
        let key = fmt(m, key)?;
        let colon_eq_tk = fmt(m, arg(&stx, 2))?;
        let handler = fmt(m, arg(&stx, 3))?;
        let signature =
            l::pseudo_application(&[option_tk, key], l::PseudoApplicationFormat::default());
        Ok(l::assignment_declaration(
            signature,
            colon_eq_tk,
            handler,
            false,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.configEntry",
    decl = "Lean.Fmt.fmtConfigEntry",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:95"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConfigEntry", boxed)]
pub fn fmt_config_entry(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ENTRY.get()))?;
        let entry = arg(&stx, 0);
        check(
            is_of_kind(&entry, K_CONFIG_ENTRY_OMIT.get())
                || is_of_kind(&entry, K_CONFIG_ENTRY_HANDLER.get()),
        )?;
        fmt(m, entry)
    })
}

/// `fmtWithConfigEntries`: attaches the optional `where` clause of a configuration command to
/// `signature`.
pub fn fmt_with_config_entries(
    m: &mut FmtM<'_>,
    signature: TaggedDoc,
    config_entries_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let Some(config_entries) = config_entries_q else {
        return Ok(signature);
    };
    check(is_of_kind(&config_entries, K_CONFIG_ENTRIES.get()))?;
    let where_tk = fmt(m, arg(&config_entries, 0))?;
    let entries = fmt_seq(m, ";", &args(&arg(&config_entries, 1)), None)?;
    Ok(l::where_declaration(signature, where_tk, entries))
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.defEvalConfigItemCmd",
    decl = "Lean.Fmt.fmtDefEvalConfigItemCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:113"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDefEvalConfigItemCmd", boxed)]
pub fn fmt_def_eval_config_item_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DEF_EVAL_CONFIG_ITEM_CMD.get()))?;
        let doc_comment = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let visibility = opt_of(&stx, 1, None)?;
        let attr_kind = arg_of(&stx, 2, K_ATTR_KIND.get())?;
        let item_id = arg_of(&stx, 4, K_IDENT.get())?;
        let struct_id = arg_of(&stx, 7, K_IDENT.get())?;
        let config_entries = opt_of(&stx, 8, Some(K_CONFIG_ENTRIES.get()))?;
        let def_tk = fmt(m, arg(&stx, 3))?;
        let item_id = fmt(m, item_id)?;
        let binders = fmt_binders(m, &convert_bracketed_binders(&args(&arg(&stx, 5))))?;
        let for_tk = fmt(m, arg(&stx, 6))?;
        let struct_id = fmt(m, struct_id)?;
        let signature = l::global_signature(&[def_tk, item_id], &binders, p::empty(), p::empty());
        let r#for =
            l::keyword_prefixed_term(for_tk, struct_id, l::KeywordPrefixedTermFormat::NonSticky);
        let signature = l::blocks(
            &[
                l::Block {
                    block: signature,
                    hard_nested_if_first: false,
                },
                r#for.into(),
            ],
            l::BlocksFormat::default(),
        );
        let decl = fmt_with_config_entries(m, signature, config_entries)?;
        fmt_decl_with_modifiers(m, doc_comment, None, &[visibility, Some(attr_kind)], decl)
    })
}

/// `fmtDeclareConfig`: formats the `declare_*_config_elab` commands, which only differ in their
/// keyword.
#[allow(clippy::too_many_arguments)]
pub fn fmt_declare_config(
    m: &mut FmtM<'_>,
    doc_comment_q: Option<Syntax>,
    visibility_q: Option<Syntax>,
    decl_tk: Syntax,
    elab_id: Syntax,
    struct_id: Syntax,
    binders: &[Syntax],
    config_entries_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let decl_tk = fmt(m, decl_tk)?;
    let elab_id = fmt(m, elab_id)?;
    let struct_id = fmt(m, struct_id)?;
    let binders = fmt_binders(m, &convert_bracketed_binders(binders))?;
    let signature = l::global_signature(
        &[decl_tk, elab_id, struct_id],
        &binders,
        p::empty(),
        p::empty(),
    );
    let decl = fmt_with_config_entries(m, signature, config_entries_q)?;
    fmt_decl_with_modifiers(m, doc_comment_q, None, &[visibility_q], decl)
}

/// `$[$docComment?:docComment]? $[$visibility?:visibility]? <keyword> $elabId:ident
/// $structId:ident $[$binders:bracketedBinder]* $[$configEntries?:configEntries]?`
fn declare_config(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let doc_comment = opt_of(stx, 0, Some(K_DOC_COMMENT.get()))?;
    let visibility = opt_of(stx, 1, None)?;
    let elab_id = arg_of(stx, 3, K_IDENT.get())?;
    let struct_id = arg_of(stx, 4, K_IDENT.get())?;
    let config_entries = opt_of(stx, 6, Some(K_CONFIG_ENTRIES.get()))?;
    fmt_declare_config(
        m,
        doc_comment,
        visibility,
        arg(stx, 2),
        elab_id,
        struct_id,
        &args(&arg(stx, 5)),
        config_entries,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.declareCoreConfigElab",
    decl = "Lean.Fmt.fmtDeclareCoreConfigElab",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:150"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareCoreConfigElab", boxed)]
pub fn fmt_declare_core_config_elab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_CORE_CONFIG_ELAB.get()))?;
        declare_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.declareTermConfigElab",
    decl = "Lean.Fmt.fmtDeclareTermConfigElab",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:159"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareTermConfigElab", boxed)]
pub fn fmt_declare_term_config_elab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_TERM_CONFIG_ELAB.get()))?;
        declare_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.declareTacticConfig",
    decl = "Lean.Fmt.fmtDeclareTacticConfig",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:168"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareTacticConfig", boxed)]
pub fn fmt_declare_tactic_config(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_TACTIC_CONFIG.get()))?;
        declare_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.ConfigEval.declareCommandConfig",
    decl = "Lean.Fmt.fmtDeclareCommandConfig",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/ConfigEval/Commands.lean:177"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareCommandConfig", boxed)]
pub fn fmt_declare_command_config(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_COMMAND_CONFIG.get()))?;
        declare_config(m, &stx)
    })
}
