//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Data/DHashMap/Internal/RawLemmas.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SIMP_TO_MODEL = "Std.DHashMap.Internal.Raw₀.tacticSimp_to_model[_]Using_";
}

/// `fmtSimpToModelLike`: `simp_to_model [names,*] using arg`, shared with the `DTreeMap` variant.
pub fn fmt_simp_to_model_like(
    m: &mut FmtM<'_>,
    simp_to_model_tk: Syntax,
    lb_tk: Option<Syntax>,
    names: Option<Vec<Syntax>>,
    rb_tk: Option<Syntax>,
    using_tk: Option<Syntax>,
    using_arg: Option<Syntax>,
) -> R<TaggedDoc> {
    let simp_to_model_tk = fmt(m, simp_to_model_tk)?;
    let lb_tk = fmt_opt(m, lb_tk)?;
    let names = fmt_tsep_array(m, &names.unwrap_or_default())?;
    let rb_tk = fmt_opt(m, rb_tk)?;
    let using_tk = fmt_opt(m, using_tk)?;
    let using_arg = fmt_opt(m, using_arg)?;
    let names = l::collection(lb_tk, ",", names, rb_tk, l::ArrayLitFormat::default());
    let names = p::propagate_stickyness(names, p::nested, None);
    let using = l::keyword_prefixed_term(using_tk, using_arg, l::KeywordPrefixedTermFormat::Sticky);
    Ok(l::blocks(
        &[simp_to_model_tk.into(), names.into(), using.into()],
        l::BlocksFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Std.DHashMap.Internal.Raw₀.tacticSimp_to_model[_]Using_",
    decl = "Lean.Fmt.fmtHashMapSimpToModel",
    lean_src = "Lean/Fmt/Formatters/Std/Data/DHashMap/Internal/RawLemmas.lean:33"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtHashMapSimpToModel", boxed)]
pub fn fmt_hash_map_simp_to_model(stx: Syntax, ctx: &Context, st: State) -> Obj {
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
