//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Internal/Order/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::init::notation_extra::explicit_binders_quantifier;
use crate::fmt::formatters::prelude::*;
use lean_types::lean::fmt::fmt_m::attribute::QuantifierComponents;

crate::static_name! {
    K_IINF = "Lean.Order.term⨅_,_";
    K_ISUP = "Lean.Order.term⨆_,_";
    K_LATTICE_OF_PROP = "Lean.Order.term⌜_⌝";
}

#[lean_obj::builtin_quantifier_fmt(
    "Lean.Order.term⨅_,_",
    decl = "Lean.Fmt.fmtIInf",
    lean_src = "Lean/Fmt/Formatters/Std/Internal/Order/Basic.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIInf", boxed)]
pub fn fmt_i_inf(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    explicit_binders_quantifier(&stx, K_IINF.get())
}

#[lean_obj::builtin_quantifier_fmt(
    "Lean.Order.term⨆_,_",
    decl = "Lean.Fmt.fmtISup",
    lean_src = "Lean/Fmt/Formatters/Std/Internal/Order/Basic.lean:33"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtISup", boxed)]
pub fn fmt_i_sup(stx: Syntax) -> lean_types::Option<QuantifierComponents> {
    explicit_binders_quantifier(&stx, K_ISUP.get())
}

#[lean_obj::builtin_fmt(
    "Lean.Order.term⌜_⌝",
    decl = "Lean.Fmt.fmtLatticeOfProp",
    lean_src = "Lean/Fmt/Formatters/Std/Internal/Order/Basic.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLatticeOfProp", boxed)]
pub fn fmt_lattice_of_prop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LATTICE_OF_PROP.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let p = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, p, rb_tk))
    })
}
