//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/ByCases.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_BY_CASES = "tacticBy_cases_:_";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "tacticBy_cases_:_",
    decl = "Lean.Fmt.fmtByCases",
    lean_src = "Lean/Fmt/Formatters/Init/ByCases.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtByCases", boxed)]
pub fn fmt_by_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BY_CASES.get()))?;
        let (h, colon_tk) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let by_cases_tk = fmt(m, arg(&stx, 0))?;
        let h = fmt_opt(m, h)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let e = fmt(m, arg(&stx, 2))?;
        let hypothesis = l::type_ascription(h, colon_tk, e, l::InfixOperatorFormat::dense());
        Ok(l::pseudo_application(
            &[by_cases_tk, hypothesis],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
