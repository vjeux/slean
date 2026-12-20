//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Elab/Quotation.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ELAB_STX_QUOT = "Lean.Elab.Term.Quotation.commandElab_stx_quot_";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.Elab.Term.Quotation.commandElab_stx_quot_",
    decl = "Lean.Fmt.fmtElabStxQuot",
    lean_src = "Lean/Fmt/Formatters/Lean/Elab/Quotation.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtElabStxQuot", boxed)]
pub fn fmt_elab_stx_quot(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ELAB_STX_QUOT.get()))?;
        let kind = arg_of(&stx, 1, K_IDENT.get())?;
        let elab_stx_quot_tk = fmt(m, arg(&stx, 0))?;
        let kind = fmt(m, kind)?;
        Ok(l::pseudo_application(
            &[elab_stx_quot_tk, kind],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
