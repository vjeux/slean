//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/PrettyPrinter/Delaborator/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_APP_DELAB = "Lean.PrettyPrinter.Delaborator.attrApp_delab_";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.PrettyPrinter.Delaborator.attrApp_delab_",
    decl = "Lean.Fmt.fmtAppDelab",
    lean_src = "Lean/Fmt/Formatters/Lean/PrettyPrinter/Delaborator/Basic.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAppDelab", boxed)]
pub fn fmt_app_delab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APP_DELAB.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let app_delab_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        Ok(l::pseudo_application(
            &[app_delab_tk, id],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
