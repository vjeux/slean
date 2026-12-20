//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Data/BitVec/Basic.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_BIT_VEC_LIT = "BitVec.term__#__";
    K_BIT_VEC_LIT_LT = "BitVec.term__#'__";
    K_NUM = "num";
}

/// `i#n`, `i#'p`: the literal `i`, the hash and the width or proof.
fn bit_vec_lit(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let i = fmt(m, arg(stx, 0))?;
    let hash_tk = fmt(m, arg(stx, 1))?;
    let n = fmt(m, arg(stx, 2))?;
    Ok(p::mk_self_delimited(
        l::atomic_infix_operator(&[i, hash_tk, n]),
        false,
    ))
}

#[lean_obj::builtin_fmt(
    "BitVec.term__#__",
    decl = "Lean.Fmt.fmtBitVecLit",
    lean_src = "Lean/Fmt/Formatters/Init/Data/BitVec/Basic.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBitVecLit", boxed)]
pub fn fmt_bit_vec_lit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BIT_VEC_LIT.get()))?;
        check(is_of_kind(&arg(&stx, 0), K_NUM.get()))?;
        bit_vec_lit(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "BitVec.term__#'__",
    decl = "Lean.Fmt.fmtBitVecLitLT",
    lean_src = "Lean/Fmt/Formatters/Init/Data/BitVec/Basic.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBitVecLitLT", boxed)]
pub fn fmt_bit_vec_lit_lt(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BIT_VEC_LIT_LT.get()))?;
        bit_vec_lit(m, &stx)
    })
}
