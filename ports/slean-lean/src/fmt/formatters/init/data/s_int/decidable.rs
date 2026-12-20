//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/SInt/Decidable.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DECLARE = "commandDeclare_decidable_int_quantifiers__";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "commandDeclare_decidable_int_quantifiers__",
    decl = "Lean.Fmt.fmtDeclareDecidableIntQuantifiers",
    lean_src = "Lean/Fmt/Formatters/Init/Data/SInt/Decidable.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareDecidableIntQuantifiers", boxed)]
pub fn fmt_declare_decidable_int_quantifiers(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE.get()))?;
        let type_name = arg_of(&stx, 1, K_IDENT.get())?;
        let tk = fmt(m, arg(&stx, 0))?;
        let type_name = fmt(m, type_name)?;
        let bits = fmt(m, arg(&stx, 2))?;
        Ok(l::pseudo_application(
            &[tk, type_name, bits],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
