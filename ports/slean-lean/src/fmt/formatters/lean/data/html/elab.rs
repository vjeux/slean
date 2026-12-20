//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Data/Html/Elab.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_HTML_CMD = "Lean.Elab.Html.htmlCmd";
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Html.htmlCmd",
    decl = "Lean.Fmt.fmtHtmlCmd",
    lean_src = "Lean/Fmt/Formatters/Lean/Data/Html/Elab.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHtmlCmd", boxed)]
pub fn fmt_html_cmd(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HTML_CMD.get()))?;
        let html_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        Ok(l::pseudo_application(
            &[html_tk, t],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
