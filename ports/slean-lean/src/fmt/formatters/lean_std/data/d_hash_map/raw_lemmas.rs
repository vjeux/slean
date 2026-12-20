//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Data/DHashMap/RawLemmas.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SIMP_TO_RAW = "Std.DHashMap.Internal.Raw.tacticSimp_to_rawUsing_";
}

#[lean_obj::builtin_fmt(
    "Std.DHashMap.Internal.Raw.tacticSimp_to_rawUsing_",
    decl = "Lean.Fmt.fmtSimpToRaw",
    lean_src = "Lean/Fmt/Formatters/Std/Data/DHashMap/RawLemmas.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpToRaw", boxed)]
pub fn fmt_simp_to_raw(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_TO_RAW.get()))?;
        let (using_tk, using_arg) = match opt_group(&stx, 1, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        let simp_to_raw_tk = fmt(m, arg(&stx, 0))?;
        let using_tk = fmt_opt(m, using_tk)?;
        let using_arg = fmt_opt(m, using_arg)?;
        let using =
            l::keyword_prefixed_term(using_tk, using_arg, l::KeywordPrefixedTermFormat::Sticky);
        Ok(l::blocks(
            &[simp_to_raw_tk.into(), using.into()],
            l::BlocksFormat::default(),
        ))
    })
}
