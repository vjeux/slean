//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Data/DTreeMap/Internal/Lemmas.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::lean_std::data::d_hash_map::internal::raw_lemmas::fmt_simp_to_model_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SIMP_TO_MODEL = "Std.DTreeMap.Internal.Impl.tacticSimp_to_model[_]Using_";
}

#[lean_obj::builtin_fmt(
    "Std.DTreeMap.Internal.Impl.tacticSimp_to_model[_]Using_",
    decl = "Lean.Fmt.fmtTreeMapSimpToModel",
    lean_src = "Lean/Fmt/Formatters/Std/Data/DTreeMap/Internal/Lemmas.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTreeMapSimpToModel", boxed)]
pub fn fmt_tree_map_simp_to_model(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_TO_MODEL.get()))?;
        let (lb_tk, names, rb_tk) = match opt_group(&stx, 1, 3)? {
            Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
            None => (None, None, None),
        };
        let (using_tk, using_arg) = match opt_group(&stx, 2, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        fmt_simp_to_model_like(m, arg(&stx, 0), lb_tk, names, rb_tk, using_tk, using_arg)
    })
}
