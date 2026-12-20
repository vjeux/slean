//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/PostprocessTraces/PostprocessTracesCommand.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_POSTPROCESS_TRACES_CMD = "Lean.PostprocessTraces.postprocessTracesCmd";
}

/// `fmtTracedCommand`: formats the `<keyword> <arg> in <command>` trace commands.
pub fn fmt_traced_command(
    m: &mut FmtM<'_>,
    keyword_tk: Syntax,
    arg: Syntax,
    in_tk: Syntax,
    cmd: Syntax,
) -> R<TaggedDoc> {
    let keyword_tk = fmt(m, keyword_tk)?;
    let arg = fmt(m, arg)?;
    let in_tk = fmt(m, in_tk)?;
    let cmd = fmt(m, cmd)?;
    let signature =
        l::pseudo_application(&[keyword_tk, arg], l::PseudoApplicationFormat::default());
    let format = l::KeywordSeparatedFormat {
        allow_flattening: false,
        nested_rhs: false,
    };
    Ok(l::keyword_separated(signature, in_tk, cmd, format))
}

#[lean_obj::builtin_fmt(
    "Lean.PostprocessTraces.postprocessTracesCmd",
    decl = "Lean.Fmt.fmtPostprocessTracesCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/PostprocessTraces/PostprocessTracesCommand.lean:29"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPostprocessTracesCmd", boxed)]
pub fn fmt_postprocess_traces_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_POSTPROCESS_TRACES_CMD.get()))?;
        fmt_traced_command(m, arg(&stx, 0), arg(&stx, 1), arg(&stx, 2), arg(&stx, 3))
    })
}
