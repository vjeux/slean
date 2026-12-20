//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/PostprocessTraces/StoredTraces.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::lean::postprocess_traces::postprocess_traces_command::fmt_traced_command;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_STORE_TRACES_AS_CMD = "Lean.PostprocessTraces.storeTracesAsCmd";
    K_POSTPROCESS_STORED_TRACES_CMD = "Lean.PostprocessTraces.postprocessStoredTracesCmd";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.PostprocessTraces.storeTracesAsCmd",
    decl = "Lean.Fmt.fmtStoreTracesAsCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/PostprocessTraces/StoredTraces.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStoreTracesAsCmd", boxed)]
pub fn fmt_store_traces_as_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STORE_TRACES_AS_CMD.get()))?;
        let trace_id = arg_of(&stx, 1, K_IDENT.get())?;
        fmt_traced_command(m, arg(&stx, 0), trace_id, arg(&stx, 2), arg(&stx, 3))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.PostprocessTraces.postprocessStoredTracesCmd",
    decl = "Lean.Fmt.fmtPostprocessStoredTracesCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/PostprocessTraces/StoredTraces.lean:25"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPostprocessStoredTracesCmd", boxed)]
pub fn fmt_postprocess_stored_traces_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_POSTPROCESS_STORED_TRACES_CMD.get()))?;
        let trace_id = arg_of(&stx, 1, K_IDENT.get())?;
        let postprocess_tk = fmt(m, arg(&stx, 0))?;
        let trace_id = fmt(m, trace_id)?;
        let post = fmt(m, arg(&stx, 2))?;
        Ok(l::pseudo_application(
            &[postprocess_tk, trace_id, post],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
