//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Meta/Sym/DSimp/EvalGround.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_DECLARE_EVAL_BIN = "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__";
    K_DECLARE_EVAL_BIN_BITWISE = "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__";
    K_DECLARE_EVAL_BIN_BOOL_PRED = "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__";
    K_IDENT = "ident";
}

/// `declare%$declareTk $id:ident $op:term`, after its kind check.
fn declare_eval(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let id = arg_of(stx, 1, K_IDENT.get())?;
    let declare_tk = fmt(m, arg(stx, 0))?;
    let id = fmt(m, id)?;
    let op = fmt(m, arg(stx, 2))?;
    Ok(l::pseudo_application(
        &[declare_tk, id, op],
        l::PseudoApplicationFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__",
    decl = "Lean.Fmt.fmtDSimpDeclareEvalBin",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Sym/DSimp/EvalGround.lean:17"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimpDeclareEvalBin", boxed)]
pub fn fmt_d_simp_declare_eval_bin(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_EVAL_BIN.get()))?;
        declare_eval(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__",
    decl = "Lean.Fmt.fmtDSimpDeclareEvalBinBitwise",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Sym/DSimp/EvalGround.lean:27"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimpDeclareEvalBinBitwise", boxed)]
pub fn fmt_d_simp_declare_eval_bin_bitwise(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_EVAL_BIN_BITWISE.get()))?;
        declare_eval(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__",
    decl = "Lean.Fmt.fmtDSimpDeclareEvalBinBoolPred",
    lean_src = "Lean/Fmt/Formatters/Lean/Meta/Sym/DSimp/EvalGround.lean:37"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimpDeclareEvalBinBoolPred", boxed)]
pub fn fmt_d_simp_declare_eval_bin_bool_pred(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_EVAL_BIN_BOOL_PRED.get()))?;
        declare_eval(m, &stx)
    })
}
