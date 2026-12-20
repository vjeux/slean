//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Grind/Tactics.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{fmt_simp_like, tactic_opt_config_items};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_GRIND = "Lean.Parser.Tactic.grind";
    K_GRIND_TRACE = "Lean.Parser.Tactic.grindTrace";
    K_SYM = "Lean.Parser.Tactic.sym";
    K_CUTSAT = "Lean.Parser.Tactic.cutsat";
    K_LIA = "Lean.Parser.Tactic.lia";
    K_GRIND_ORDER = "Lean.Parser.Tactic.grind_order";
    K_GRIND_LINARITH = "Lean.Parser.Tactic.grind_linarith";
    K_GROBNER = "Lean.Parser.Tactic.grobner";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grindSeq";
}

/// `lbTk?`, `args?` and `rbTk?` of `$[[%$lbTk? $args?:grindParam,* ]%$rbTk?]?`.
type Params = (Option<Syntax>, Option<Vec<Syntax>>, Option<Syntax>);

/// The optional bracketed parameters at argument `i`.
fn params(stx: &Syntax, i: usize) -> R<Params> {
    Ok(match opt_group(stx, i, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    })
}

/// The checks of `tk $cfg:optConfig $[only%$only?]? $[[%$lbTk? $args?:grindParam,* ]%$rbTk?]?`
/// and its parts: `cfg`, `only?` and the bracketed parameters.
fn simp_like_checks(stx: &Syntax) -> R<(Syntax, Option<Syntax>, Params)> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let only = opt_of(stx, 2, None)?;
    let params = params(stx, 3)?;
    Ok((cfg, only, params))
}

/// `tk $cfg:optConfig`: the keyword applied to the configuration items.
fn keyword_with_config(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let tk = fmt(m, arg(stx, 0))?;
    let cfg = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let mut terms = vec![tk];
    terms.extend(cfg);
    Ok(l::pseudo_application(
        &terms,
        l::PseudoApplicationFormat::default(),
    ))
}

/// `tk $cfg:optConfig $[[%$lbTk? $args?:grindParam,* ]%$rbTk?]?`: `fmtSimpLike` without `only`.
fn keyword_with_config_and_params(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let (lb_tk, args_, rb_tk) = params(stx, 2)?;
    fmt_simp_like(
        m,
        &[arg(stx, 0)],
        cfg,
        None,
        None,
        lb_tk,
        args_,
        rb_tk,
        None,
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grind",
    decl = "Lean.Fmt.fmtGrindTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindTactic", boxed)]
pub fn fmt_grind_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND.get()))?;
        let (cfg, only, (lb_tk, args_, rb_tk)) = simp_like_checks(&stx)?;
        let (arrow_tk, seq) = match opt_group(&stx, 4, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg_of(&g, 1, K_GRIND_SEQ.get())?)),
            None => (None, None),
        };
        let body = fmt_simp_like(
            m,
            &[arg(&stx, 0)],
            cfg,
            None,
            only,
            lb_tk,
            args_,
            rb_tk,
            None,
        )?;
        let arrow_tk = fmt_opt(m, arrow_tk)?;
        let seq = fmt_opt(m, seq)?;
        Ok(l::assignment_declaration(body, arrow_tk, seq, false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grindTrace",
    decl = "Lean.Fmt.fmtGrindTraceTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:28"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindTraceTactic", boxed)]
pub fn fmt_grind_trace_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_TRACE.get()))?;
        let (cfg, only, (lb_tk, args_, rb_tk)) = simp_like_checks(&stx)?;
        fmt_simp_like(
            m,
            &[arg(&stx, 0)],
            cfg,
            None,
            only,
            lb_tk,
            args_,
            rb_tk,
            None,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.sym",
    decl = "Lean.Fmt.fmtSymTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:35"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymTactic", boxed)]
pub fn fmt_sym_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYM.get()))?;
        let (cfg, only, (lb_tk, args_, rb_tk)) = simp_like_checks(&stx)?;
        let seq = arg_of(&stx, 5, K_GRIND_SEQ.get())?;
        let body = fmt_simp_like(
            m,
            &[arg(&stx, 0)],
            cfg,
            None,
            only,
            lb_tk,
            args_,
            rb_tk,
            None,
        )?;
        let arrow_tk = fmt(m, arg(&stx, 4))?;
        let seq = fmt(m, seq)?;
        Ok(l::assignment_declaration(body, arrow_tk, seq, false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.cutsat",
    decl = "Lean.Fmt.fmtCutsat",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:45"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCutsat", boxed)]
pub fn fmt_cutsat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CUTSAT.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.lia",
    decl = "Lean.Fmt.fmtLiaTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:53"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLiaTactic", boxed)]
pub fn fmt_lia_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIA.get()))?;
        keyword_with_config_and_params(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grind_order",
    decl = "Lean.Fmt.fmtGrindOrder",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:59"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindOrder", boxed)]
pub fn fmt_grind_order(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_ORDER.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grind_linarith",
    decl = "Lean.Fmt.fmtGrindLinarithTactic",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:67"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindLinarithTactic", boxed)]
pub fn fmt_grind_linarith_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_LINARITH.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.grobner",
    decl = "Lean.Fmt.fmtGrobner",
    lean_src = "Lean/Fmt/Formatters/Init/Grind/Tactics.lean:75"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrobner", boxed)]
pub fn fmt_grobner(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GROBNER.get()))?;
        keyword_with_config_and_params(m, &stx)
    })
}
