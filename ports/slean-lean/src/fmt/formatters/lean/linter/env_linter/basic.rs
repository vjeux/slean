//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Linter/EnvLinter/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_BUILTIN_ENV_LINTER = "Lean.Linter.EnvLinter.builtin_env_linter";
    K_IDENT = "ident";
}

#[lean_obj::builtin_fmt(
    "Lean.Linter.EnvLinter.builtin_env_linter",
    decl = "Lean.Fmt.fmtBuiltinEnvLinter",
    lean_src = "Lean/Fmt/Formatters/Lean/Linter/EnvLinter/Basic.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBuiltinEnvLinter", boxed)]
pub fn fmt_builtin_env_linter(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BUILTIN_ENV_LINTER.get()))?;
        let option_id = arg_of(&stx, 1, K_IDENT.get())?;
        let linter_tk = fmt(m, arg(&stx, 0))?;
        let option_id = fmt(m, option_id)?;
        Ok(l::pseudo_application(
            &[linter_tk, option_id],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
