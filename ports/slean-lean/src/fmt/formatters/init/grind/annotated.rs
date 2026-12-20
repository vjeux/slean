//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Grind/Annotated.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_GRIND_ANNOTATED = "Lean.Parser.Command.grindAnnotated";
    K_STR = "str";
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Command.grindAnnotated",
    decl = "Lean.Fmt.fmtGrindAnnotated",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Annotated.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindAnnotated", boxed)]
pub fn fmt_grind_annotated(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_ANNOTATED.get()))?;
        let s = arg_of(&stx, 1, K_STR.get())?;
        let tk = fmt(m, arg(&stx, 0))?;
        let s = fmt(m, s)?;
        Ok(l::pseudo_application(
            &[tk, s],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
