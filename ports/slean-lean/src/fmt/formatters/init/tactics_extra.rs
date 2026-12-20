//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/TacticsExtra.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::fmt_rw_like;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_ITERATE = "Lean.Parser.Tactic.tacticIterate____";
    K_RW_MOD_CAST = "Lean.Parser.Tactic.tacticRw_mod_cast___";
    K_EXACT_MOD_CAST = "Lean.Parser.Tactic.tacticExact_mod_cast_";
    K_APPLY_MOD_CAST = "Lean.Parser.Tactic.tacticApply_mod_cast_";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq";
    K_LOCATION = "Lean.Parser.Tactic.location";
    K_NUM = "num";
}

/// `tk $e:term`: a keyword applied to a term.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let e = fmt(m, arg(stx, 1))?;
    Ok(l::pseudo_application(
        &[tk, e],
        l::PseudoApplicationFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticIterate____",
    decl = "Lean.Fmt.fmtIterate",
    lean_src = "Lean/Fmt/Formatters/Init/TacticsExtra.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIterate", boxed)]
pub fn fmt_iterate(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ITERATE.get()))?;
        let n = opt_of(&stx, 1, Some(K_NUM.get()))?;
        let seq = arg_of(&stx, 2, K_TACTIC_SEQ.get())?;
        let iterate_tk = fmt(m, arg(&stx, 0))?;
        let n = fmt_opt(m, n)?;
        let lhs = l::pseudo_application(&[iterate_tk, n], l::PseudoApplicationFormat::default());
        let seq = fmt(m, seq)?;
        Ok(l::keyword_prefixed_seq(
            lhs,
            seq,
            l::KeywordPrefixedSeqFormat::NonSticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticRw_mod_cast___",
    decl = "Lean.Fmt.fmtRwModCast",
    lean_src = "Lean/Fmt/Formatters/Init/TacticsExtra.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRwModCast", boxed)]
pub fn fmt_rw_mod_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RW_MOD_CAST.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let rules = arg_of(&stx, 2, K_RW_RULE_SEQ.get())?;
        let loc = opt_of(&stx, 3, Some(K_LOCATION.get()))?;
        fmt_rw_like(m, arg(&stx, 0), Some(cfg), rules, loc)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticExact_mod_cast_",
    decl = "Lean.Fmt.fmtExactModCast",
    lean_src = "Lean/Fmt/Formatters/Init/TacticsExtra.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExactModCast", boxed)]
pub fn fmt_exact_mod_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXACT_MOD_CAST.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticApply_mod_cast_",
    decl = "Lean.Fmt.fmtApplyModCast",
    lean_src = "Lean/Fmt/Formatters/Init/TacticsExtra.lean:42"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtApplyModCast", boxed)]
pub fn fmt_apply_mod_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APPLY_MOD_CAST.get()))?;
        keyword_applied(m, &stx)
    })
}
