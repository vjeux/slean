//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Meta.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{
    fmt_app_like, fmt_named_argument_term, fmt_rw_like, fmt_simp_like, tactic_opt_config_items,
};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_EVAL_PREC = "Lean.termEval_prec_";
    K_EVAL_PRIO = "Lean.termEval_prio_";
    K_ERW = "Lean.Parser.Tactic.tacticErw___";
    K_SIMP_ALL_KIND = "Lean.Parser.Tactic.simpAllKind";
    K_DSIMP_KIND = "Lean.Parser.Tactic.dsimpKind";
    K_DECLARE_SIMP_LIKE_TACTIC = "Lean.Parser.Tactic.declareSimpLikeTactic";
    K_SIMP_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAutoUnfold";
    K_SIMP_ARITH = "Lean.Parser.Tactic.simpArith";
    K_SIMP_ARITH_BANG = "Lean.Parser.Tactic.simpArithBang";
    K_SIMP_ALL_AUTO_UNFOLD = "Lean.Parser.Tactic.simpAllAutoUnfold";
    K_SIMP_ALL_ARITH = "Lean.Parser.Tactic.simpAllArith";
    K_SIMP_ALL_ARITH_BANG = "Lean.Parser.Tactic.simpAllArithBang";
    K_DSIMP_AUTO_UNFOLD = "Lean.Parser.Tactic.dsimpAutoUnfold";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq";
    K_LOCATION = "Lean.Parser.Tactic.location";
    K_DISCHARGER = "Lean.Parser.Tactic.discharger";
    K_DOC_COMMENT = "Lean.Parser.Command.docComment";
    K_IDENT = "ident";
    K_STR = "str";
    K_GROUP = "group";
}

/// `(%$lbTk kw%$kwTk :=%$colonEqTk val%$valTk )%$rbTk`: a named argument of fixed tokens.
fn named_argument(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    fmt_named_argument_term(
        m,
        arg(stx, 0),
        arg(stx, 1),
        arg(stx, 2),
        arg(stx, 3),
        arg(stx, 4),
    )
}

/// `tk $cfg:optConfig $[$disch:discharger]? $[only%$only?]? $[[%$lbTk? $args?,* ]%$rbTk?]?`,
/// followed by `$[$loc?:location]?` when `with_location`.
fn simp_like(m: &mut FmtM<'_>, stx: &Syntax, with_location: bool) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let disch = opt_of(stx, 2, Some(K_DISCHARGER.get()))?;
    let only = opt_of(stx, 3, None)?;
    let (lb_tk, args_, rb_tk) = match opt_group(stx, 4, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    };
    let loc = if with_location {
        opt_of(stx, 5, Some(K_LOCATION.get()))?
    } else {
        None
    };
    fmt_simp_like(
        m,
        &[arg(stx, 0)],
        cfg,
        disch,
        only,
        lb_tk,
        args_,
        rb_tk,
        loc,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.termEval_prec_",
    decl = "Lean.Fmt.fmtEvalPrec",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEvalPrec", boxed)]
pub fn fmt_eval_prec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EVAL_PREC.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1)])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.termEval_prio_",
    decl = "Lean.Fmt.fmtEvalPrio",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:23"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEvalPrio", boxed)]
pub fn fmt_eval_prio(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EVAL_PRIO.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1)])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticErw___",
    decl = "Lean.Fmt.fmtErw",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtErw", boxed)]
pub fn fmt_erw(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ERW.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let rules = arg_of(&stx, 2, K_RW_RULE_SEQ.get())?;
        let loc = opt_of(&stx, 3, Some(K_LOCATION.get()))?;
        fmt_rw_like(m, arg(&stx, 0), Some(cfg), rules, loc)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAllKind",
    decl = "Lean.Fmt.fmtSimpAllKind",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAllKind", boxed)]
pub fn fmt_simp_all_kind(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL_KIND.get()))?;
        named_argument(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.dsimpKind",
    decl = "Lean.Fmt.fmtDsimpKind",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:40"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDsimpKind", boxed)]
pub fn fmt_dsimp_kind(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP_KIND.get()))?;
        named_argument(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.declareSimpLikeTactic",
    decl = "Lean.Fmt.fmtDeclareSimpLikeTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:46"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDeclareSimpLikeTactic", boxed)]
pub fn fmt_declare_simp_like_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECLARE_SIMP_LIKE_TACTIC.get()))?;
        let doc = opt_of(&stx, 0, Some(K_DOC_COMMENT.get()))?;
        let opt = opt_of(&stx, 2, None)?;
        check(is_of_kind(&arg(&stx, 3), K_GROUP.get()))?;
        let tac_name = arg_of(&stx, 4, K_IDENT.get())?;
        check(is_of_kind(&arg(&stx, 5), K_GROUP.get()))?;
        let tac_token = arg_of(&stx, 6, K_STR.get())?;
        check(is_of_kind(&arg(&stx, 7), K_GROUP.get()))?;
        let cfg = arg_of(&stx, 8, K_OPT_CONFIG.get())?;
        let doc = fmt_opt(m, doc)?;
        let decl_tk = fmt(m, arg(&stx, 1))?;
        let opt = fmt_opt(m, opt)?;
        let decl_lhs =
            l::pseudo_application(&[decl_tk, opt], l::PseudoApplicationFormat::default());
        let tac_name = fmt(m, tac_name)?;
        let tac_token = fmt(m, tac_token)?;
        let cfg_items = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
        let mut terms = vec![decl_lhs, tac_name, tac_token];
        terms.extend(cfg_items);
        let decl = l::pseudo_application(&terms, l::PseudoApplicationFormat::default());
        Ok(l::lines(&[doc, decl]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAutoUnfold",
    decl = "Lean.Fmt.fmtSimpAutoUnfold",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:62"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAutoUnfold", boxed)]
pub fn fmt_simp_auto_unfold(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_AUTO_UNFOLD.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpArith",
    decl = "Lean.Fmt.fmtSimpArith",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:69"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpArith", boxed)]
pub fn fmt_simp_arith(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ARITH.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpArithBang",
    decl = "Lean.Fmt.fmtSimpArithBang",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:76"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpArithBang", boxed)]
pub fn fmt_simp_arith_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ARITH_BANG.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAllAutoUnfold",
    decl = "Lean.Fmt.fmtSimpAllAutoUnfold",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:83"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAllAutoUnfold", boxed)]
pub fn fmt_simp_all_auto_unfold(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL_AUTO_UNFOLD.get()))?;
        simp_like(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAllArith",
    decl = "Lean.Fmt.fmtSimpAllArith",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:90"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAllArith", boxed)]
pub fn fmt_simp_all_arith(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL_ARITH.get()))?;
        simp_like(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAllArithBang",
    decl = "Lean.Fmt.fmtSimpAllArithBang",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:97"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAllArithBang", boxed)]
pub fn fmt_simp_all_arith_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL_ARITH_BANG.get()))?;
        simp_like(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.dsimpAutoUnfold",
    decl = "Lean.Fmt.fmtDSimpAutoUnfold",
    lean_src = "Lean/Fmt/Formatters/Init/Meta.lean:104"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimpAutoUnfold", boxed)]
pub fn fmt_d_simp_auto_unfold(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP_AUTO_UNFOLD.get()))?;
        simp_like(m, &stx, true)
    })
}
