//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Do/WP/Basic.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatter of the `wp⟦…⟧` notation of `Std.Do`.

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_WP = "Std.Do.termWp⟦_:_⟧";
}

#[lean_obj::builtin_fmt(
    "Std.Do.termWp⟦_:_⟧",
    decl = "Lean.Fmt.fmtWP",
    lean_src = "Lean/Fmt/Formatters/Std/Do/WP/Basic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWP", boxed)]
pub fn fmt_w_p(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WP.get()))?;
        let (type_ascription_tk, type_) = match opt_group(&stx, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let x = fmt(m, arg(&stx, 1))?;
        let type_ascription_tk = fmt_opt(m, type_ascription_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        let body = l::type_ascription(
            x,
            type_ascription_tk,
            type_,
            l::InfixOperatorFormat::dense(),
        );
        Ok(l::parens(lb_tk, body, rb_tk))
    })
}
