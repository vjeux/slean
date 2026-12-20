//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Util/TestExtern.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_TEST_EXTERN_CMD = "Lean.testExternCmd";
}

#[lean_obj::builtin_fmt(
    "Lean.testExternCmd",
    decl = "Lean.Fmt.fmtTestExtern",
    lean_src = "Lean/Fmt/Formatters/Lean/Util/TestExtern.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTestExtern", boxed)]
pub fn fmt_test_extern(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TEST_EXTERN_CMD.get()))?;
        let test_extern_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        Ok(l::pseudo_application(
            &[test_extern_tk, t],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
