//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Module.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of a module, its header and its imports.

use crate::elab::quot::num_args;
use crate::fmt::basic::{
    fmt_array_with_retained_intermediate_newlines_and_comments,
    fmt_array_with_retained_intermediate_newlines_and_comments_with,
    fmt_leading_with_retained_newlines_and_comments,
    fmt_trailing_with_retained_newlines_and_comments, fmt_with,
};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_IMPORT = "Lean.Parser.Module.import";
    K_PUBLIC = "Lean.Parser.Module.public";
    K_META = "Lean.Parser.Module.meta";
    K_ALL = "Lean.Parser.Module.all";
    K_HEADER = "Lean.Parser.Module.header";
    K_MODULE_TK = "Lean.Parser.Module.moduleTk";
    K_PRELUDE = "Lean.Parser.Module.prelude";
    K_MODULE = "Lean.Parser.Module.module";
    K_CMDS = "Lean.Parser.Module.cmds";
}

/// `` ``fmtImport ``: the name of the private `fmtImport`.
static N_FMT_IMPORT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::data::names::printed_name(
        "_private.Lean.Fmt.Formatters.Lean.Parser.Module.0.Lean.Fmt.fmtImport",
    )
});

/// `$[tk%$tk?]?` at argument `i`, the keyword a node of kind `k`: the keyword's atom.
fn opt_keyword(stx: &Syntax, i: usize, k: &Name) -> R<Option<Syntax>> {
    Ok(opt_of(stx, i, Some(k))?.map(|tk| arg(&tk, 0)))
}

/// `fmtImport`. The import's last argument, after the module name, must be empty.
fn fmt_import(m: &mut FmtM<'_>, stx: Syntax) -> R<TaggedDoc> {
    check(is_of_kind(&stx, K_IMPORT.get()))?;
    let public_tk = opt_keyword(&stx, 0, K_PUBLIC.get())?;
    let meta_tk = opt_keyword(&stx, 1, K_META.get())?;
    let all_tk = opt_keyword(&stx, 3, K_ALL.get())?;
    check(matches_null(&arg(&stx, 5), 0))?;
    let public_tk = fmt_opt(m, public_tk)?;
    let meta_tk = fmt_opt(m, meta_tk)?;
    let import_tk = fmt(m, arg(&stx, 2))?;
    let all_tk = fmt_opt(m, all_tk)?;
    let module = fmt(m, arg(&stx, 4))?;
    let tks = l::spaced_atomic(&[public_tk, meta_tk, import_tk, all_tk]);
    Ok(l::pseudo_application(
        &[tks, module],
        l::PseudoApplicationFormat::default(),
    ))
}

/// Retains at most one empty line between two imports.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Module.header",
    decl = "Lean.Fmt.fmtHeader",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Module.lean:32"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHeader", boxed)]
pub fn fmt_header(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HEADER.get()))?;
        let module_tk = opt_keyword(&stx, 0, K_MODULE_TK.get())?;
        let prelude_tk = opt_keyword(&stx, 1, K_PRELUDE.get())?;
        let imports_stx = args(&arg(&stx, 2));
        let module_tk = fmt_opt(m, module_tk)?;
        let prelude_tk = fmt_opt(m, prelude_tk)?;
        let imports = fmt_array_with_retained_intermediate_newlines_and_comments_with(
            m,
            |m, stx| fmt_with(m, &fmt_import, N_FMT_IMPORT.get().clone(), stx),
            &imports_stx,
        )?;
        Ok(l::spaced_lines(&[
            module_tk,
            l::lines(&[prelude_tk, imports]),
        ]))
    })
}

/// `fmtModule.headerDocs`: the header with the whitespace and comments around it.
fn header_docs(m: &mut FmtM<'_>, header_stx: &Syntax) -> R<TaggedDoc> {
    let header_leading = fmt_leading_with_retained_newlines_and_comments(m, header_stx)?;
    let header_doc = fmt(m, header_stx.clone())?;
    let header_trailing = fmt_trailing_with_retained_newlines_and_comments(m, header_stx, true)?;
    Ok(p::append(
        p::append(header_leading, header_doc),
        header_trailing,
    ))
}

/// `fmtModule.cmdDocs`: the commands with the whitespace and comments around and between them.
fn cmd_docs(m: &mut FmtM<'_>, cmd_stxs: &[Syntax]) -> R<TaggedDoc> {
    let (Some(first), Some(last)) = (cmd_stxs.first(), cmd_stxs.last()) else {
        return Ok(p::empty());
    };
    let first_cmd_leading = fmt_leading_with_retained_newlines_and_comments(m, first)?;
    let cmd_docs = fmt_array_with_retained_intermediate_newlines_and_comments(m, cmd_stxs)?;
    let last_cmd_trailing = fmt_trailing_with_retained_newlines_and_comments(m, last, true)?;
    Ok(p::append(
        p::append(first_cmd_leading, cmd_docs),
        last_cmd_trailing,
    ))
}

/// A module is the node `Lean.Parser.Module.module` of the header and the `cmds` node of the
/// commands.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Module.module",
    decl = "Lean.Fmt.fmtModule",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Module.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtModule", boxed)]
pub fn fmt_module(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(stx, K_MODULE.get()) && num_args(stx) == 2)?;
        let cmds = arg(stx, 1);
        check(is_of_kind(&cmds, K_CMDS.get()))?;
        let header_docs = header_docs(m, &arg(stx, 0))?;
        let cmd_docs = cmd_docs(m, &args(&cmds))?;
        Ok(p::append(header_docs, cmd_docs))
    })
}
