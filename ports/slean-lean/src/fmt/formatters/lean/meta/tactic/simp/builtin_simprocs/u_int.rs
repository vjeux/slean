//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DECLARE_UINT_SIMPROCS = "Lean.commandDeclare_uint_simprocs_";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.commandDeclare_uint_simprocs_",
    decl = "Lean.Fmt.fmtDeclareUIntSimprocs",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareUIntSimprocs", boxed)]
pub fn fmt_declare_u_int_simprocs(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_UINT_SIMPROCS.get()))?;
        let type_name = arg_of(&stx, 1, K_IDENT.get())?;
        let declare_tk = fmt(m, arg(&stx, 0))?;
        let type_name = fmt(m, type_name)?;
        Ok(l::pseudo_application(
            &[declare_tk, type_name],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
