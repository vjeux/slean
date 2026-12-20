//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Elab/Term/TermElabM.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_app_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ELAB_TO_SYNTAX = "Lean.Parser.Term.elabToSyntax";
    K_NUM = "num";
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Term.elabToSyntax",
    decl = "Lean.Fmt.fmtElabToSyntax",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/Term/TermElabM.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtElabToSyntax", boxed)]
pub fn fmt_elab_to_syntax(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        // `elabToSyntax%` is itself a token, so `elabToSyntax%$tk` would not bind the keyword.
        check(is_of_kind(&stx, K_ELAB_TO_SYNTAX.get()))?;
        let idx = arg_of(&stx, 1, K_NUM.get())?;
        let tk = p::get_stx_arg_bang(&stx, 0)?;
        fmt_app_like(m, &[tk, idx])
    })
}
