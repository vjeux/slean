//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Internal/Sat/AIG/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DENOTE = "Std.Internal.Sat.AIG.term⟦_,_⟧";
    K_DENOTE_ENTRYPOINT = "Std.Internal.Sat.AIG.term⟦_,_,_⟧";
}

#[lean_obj::builtin_fmt(
    "Std.Internal.Sat.AIG.term⟦_,_⟧",
    decl = "Lean.Fmt.fmtAIGDenote",
    lean_src = "Lean/Fmt/Formatters/Std/Internal/Sat/AIG/Basic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAIGDenote", boxed)]
pub fn fmt_aig_denote(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DENOTE.get()))?;
        let fields = [arg(&stx, 1), arg(&stx, 2), arg(&stx, 3)];
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let fields = fmt_tsep_array(m, &fields)?;
        let rb_tk = fmt(m, arg(&stx, 4))?;
        Ok(l::tuple(lb_tk, ",", fields, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Std.Internal.Sat.AIG.term⟦_,_,_⟧",
    decl = "Lean.Fmt.fmtAIGDenoteEntrypoint",
    lean_src = "Lean/Fmt/Formatters/Std/Internal/Sat/AIG/Basic.lean:29"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAIGDenoteEntrypoint", boxed)]
pub fn fmt_aig_denote_entrypoint(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DENOTE_ENTRYPOINT.get()))?;
        let fields = [
            arg(&stx, 1),
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
            arg(&stx, 5),
        ];
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let fields = fmt_tsep_array(m, &fields)?;
        let rb_tk = fmt(m, arg(&stx, 6))?;
        Ok(l::tuple(lb_tk, ",", fields, rb_tk))
    })
}
