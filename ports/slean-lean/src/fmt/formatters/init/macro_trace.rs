//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/MacroTrace.lean` (Copyright Lean FRO, Apache 2.0).

use crate::core::rt::names::name;
use crate::fmt::formatters::prelude::*;
use lean_obj::LeanLazy;

/// `Lean.«termMacro.trace[_]_»`: its last component contains a dot, which `static_name!` would
/// split.
static K_MACRO_TRACE: LeanLazy<Name> = LeanLazy::new(|| name(&["Lean", "termMacro.trace[_]_"]));

crate::static_name! {
    K_IDENT = "ident";
    K_INTERPOLATED_STR = "interpolatedStrKind";
}

#[lean_obj::builtin_fmt(
    "Lean.«termMacro.trace[_]_»",
    decl = "Lean.Fmt.fmtMacroTrace",
    lean_src = "Lean/Fmt/Formatters/Init/MacroTrace.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMacroTrace", boxed)]
pub fn fmt_macro_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MACRO_TRACE.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let msg = arg_of(&stx, 3, K_INTERPOLATED_STR.get())?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        let msg = fmt(m, msg)?;
        let trace_class = l::bracketed(lb_tk, id, rb_tk, l::BracketFormat::dense());
        Ok(l::pseudo_application(
            &[trace_class, msg],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
