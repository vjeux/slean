//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/WP/Tactic.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the `spec` attribute and of the `vcgen` tactics.

use crate::fmt::common_formatters::tactic_opt_config_items;
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_SPEC = "Lean.Parser.Attr.spec";
    K_INVARIANT_DOT_ALT = "Lean.Parser.Tactic.invariantDotAlt";
    K_INVARIANT_CASE_ALT = "Lean.Parser.Tactic.invariantCaseAlt";
    K_CASE_ARG = "Lean.Parser.Tactic.caseArg";
    K_CDOT_TK = "Lean.cdotTk";
    K_INVARIANT_ALTS = "Lean.Parser.Tactic.invariantAlts";
    K_INVARIANTS_KW = "Lean.Parser.Tactic.invariantsKW";
    K_FRAME_ALT = "Lean.Parser.Tactic.frameAlt";
    K_VCGEN_DISCHARGE_GRIND = "Lean.Parser.Tactic.vcgenDischargeGrind";
    K_VCGEN_DISCHARGE_TACTIC = "Lean.Parser.Tactic.vcgenDischargeTactic";
    K_VCGEN = "Lean.Parser.Tactic.vcgen";
    K_GRIND_VCGEN = "Lean.Parser.Tactic.Grind.vcgen";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_IDENT = "ident";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.spec",
    decl = "Lean.Fmt.fmtSpecAttr",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Tactic.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSpecAttr", boxed)]
pub fn fmt_spec_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SPEC.get()))?;
        let prio = opt_of(&stx, 1, None)?;
        let spec_tk = fmt(m, arg(&stx, 0))?;
        let prio = fmt_opt(m, prio)?;
        Ok(pseudo_app(&[spec_tk, prio]))
    })
}

/// `fmtInvariantAlt`: an `invariantDotAlt` (`·`, which also matches the ASCII `.` spelling, is a
/// `cdotTk` node) or an `invariantCaseAlt`.
pub fn fmt_invariant_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    if is_of_kind(&stx, K_INVARIANT_DOT_ALT.get()) {
        let cdot = arg_of(&stx, 0, K_CDOT_TK.get())?;
        let cdot_tk = fmt(m, arg(&cdot, 0))?;
        let inv = fmt(m, arg(&stx, 1))?;
        let lhs = p::nested(l::soft_spaced_atomic(&[cdot_tk, p::aligned(inv)]));
        return Ok(l::alt(&[lhs], p::empty(), p::empty(), false));
    }
    check(is_of_kind(&stx, K_INVARIANT_CASE_ALT.get()))?;
    check(is_of_kind(&arg(&stx, 1), K_CASE_ARG.get()))?;
    let pipe_tk = fmt(m, arg(&stx, 0))?;
    let case_arg = fmt(m, arg(&stx, 1))?;
    let arrow_tk = fmt(m, arg(&stx, 2))?;
    let inv = fmt(m, arg(&stx, 3))?;
    let lhs = p::nested(l::spaced_atomic(&[pipe_tk, case_arg]));
    Ok(l::alt(&[lhs], arrow_tk, inv, false))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.invariantAlts",
    decl = "Lean.Fmt.fmtInvariantAlts",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Tactic.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInvariantAlts", boxed)]
pub fn fmt_invariant_alts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INVARIANT_ALTS.get()))?;
        let invariants_kw = arg_of(&stx, 0, K_INVARIANTS_KW.get())?;
        let invariants_kw = fmt(m, invariants_kw)?;
        let mut alts = Vec::new();
        for alt in args(&arg(&stx, 1)) {
            alts.push(fmt_invariant_alt(m, alt)?);
        }
        Ok(l::keyword_prefixed_alts(
            invariants_kw,
            &alts,
            l::KeywordPrefixedTermFormat::Sticky,
        ))
    })
}

/// `fmtFrameAlt`: `| f args* => frame`.
pub fn fmt_frame_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    check(is_of_kind(&stx, K_FRAME_ALT.get()))?;
    let f = arg_of(&stx, 1, K_IDENT.get())?;
    let pipe_tk = fmt(m, arg(&stx, 0))?;
    let f = fmt(m, f)?;
    let args_ = fmt_array(m, &args(&arg(&stx, 2)))?;
    let arrow_tk = fmt(m, arg(&stx, 3))?;
    let frame = fmt(m, arg(&stx, 4))?;
    let mut pat = vec![f];
    pat.extend(args_);
    let pat = pseudo_app(&pat);
    let lhs = p::nested(l::spaced_atomic(&[pipe_tk, pat]));
    Ok(l::alt(&[lhs], arrow_tk, frame, false))
}

/// `fmtVCGenHead`: the tactic keyword applied to its configuration items.
pub fn fmt_v_c_gen_head(m: &mut FmtM<'_>, vcgen_tk: Syntax, cfg: Syntax) -> R<TaggedDoc> {
    let vcgen_tk = fmt(m, vcgen_tk)?;
    let cfg = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let mut terms = vec![vcgen_tk];
    terms.extend(cfg);
    Ok(pseudo_app(&terms))
}

/// `fmtVCGenSimpArgs`: `[args,*]`.
pub fn fmt_v_c_gen_simp_args(
    m: &mut FmtM<'_>,
    lb_tk_q: Option<Syntax>,
    args_q: Option<Vec<Syntax>>,
    rb_tk_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let lb_tk = fmt_opt(m, lb_tk_q)?;
    let args = fmt_sep_array(m, args_q.as_deref().unwrap_or(&[]))?;
    let rb_tk = fmt_opt(m, rb_tk_q)?;
    Ok(l::collection(
        lb_tk,
        ",",
        args,
        rb_tk,
        l::ArrayLitFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.vcgenDischargeGrind",
    decl = "Lean.Fmt.fmtVCGenDischargeGrind",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Tactic.lean:75"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVCGenDischargeGrind", boxed)]
pub fn fmt_v_c_gen_discharge_grind(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VCGEN_DISCHARGE_GRIND.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.vcgenDischargeTactic",
    decl = "Lean.Fmt.fmtVCGenDischargeTactic",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Tactic.lean:80"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVCGenDischargeTactic", boxed)]
pub fn fmt_v_c_gen_discharge_tactic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VCGEN_DISCHARGE_TACTIC.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

/// `fmtVCGenLike`: the `vcgen` tactics, as blocks: the head, the simp arguments, `until`, the
/// frames, the invariants, `simp [...]` and `with`.
#[allow(clippy::too_many_arguments)]
pub fn fmt_v_c_gen_like(
    m: &mut FmtM<'_>,
    vcgen_tk: Syntax,
    cfg: Syntax,
    lb_tk_q: Option<Syntax>,
    args_q: Option<Vec<Syntax>>,
    rb_tk_q: Option<Syntax>,
    until_tk_q: Option<Syntax>,
    until_program_q: Option<Syntax>,
    frames_tk_q: Option<Syntax>,
    frame_alts: &[Syntax],
    invariant_alts_q: Option<Syntax>,
    simp_tk_q: Option<Syntax>,
    simp_lb_tk_q: Option<Syntax>,
    simp_args_q: Option<Vec<Syntax>>,
    simp_rb_tk_q: Option<Syntax>,
    with_tk_q: Option<Syntax>,
    discharge_q: Option<Syntax>,
) -> R<TaggedDoc> {
    let head = fmt_v_c_gen_head(m, vcgen_tk, cfg)?;
    let args = fmt_v_c_gen_simp_args(m, lb_tk_q, args_q, rb_tk_q)?;
    let until_tk = fmt_opt(m, until_tk_q)?;
    let until_program = fmt_opt(m, until_program_q)?;
    let frames_tk = fmt_opt(m, frames_tk_q)?;
    let mut alts = Vec::with_capacity(frame_alts.len());
    for alt in frame_alts {
        alts.push(fmt_frame_alt(m, alt.clone())?);
    }
    let invariant_alts = fmt_opt(m, invariant_alts_q)?;
    let simp_tk = fmt_opt(m, simp_tk_q)?;
    let simp_lb_tk = fmt_opt(m, simp_lb_tk_q)?;
    let simp_args = fmt_sep_array(m, simp_args_q.as_deref().unwrap_or(&[]))?;
    let simp_rb_tk = fmt_opt(m, simp_rb_tk_q)?;
    let with_tk = fmt_opt(m, with_tk_q)?;
    let discharge = fmt_opt(m, discharge_q)?;
    let r#until = l::keyword_prefixed_term(
        until_tk,
        until_program,
        l::KeywordPrefixedTermFormat::Sticky,
    );
    let frames = l::keyword_prefixed_alts(frames_tk, &alts, l::KeywordPrefixedTermFormat::Sticky);
    let simp = l::keyword_prefixed_collection(
        simp_tk,
        simp_lb_tk,
        ",",
        simp_args,
        simp_rb_tk,
        l::ArrayLitFormat::default(),
    );
    let with = l::keyword_prefixed_term(with_tk, discharge, l::KeywordPrefixedTermFormat::Sticky);
    let frames_block = l::Block {
        block: frames,
        hard_nested_if_first: false,
    };
    let invariant_alts_block = l::Block {
        block: invariant_alts,
        hard_nested_if_first: false,
    };
    Ok(l::blocks(
        &[
            head.into(),
            args.into(),
            r#until.into(),
            frames_block,
            invariant_alts_block,
            simp.into(),
            with.into(),
        ],
        l::BlocksFormat::default(),
    ))
}

/// The optional parts of the `vcgen` tactics, from argument 2 on (the `with` discharger excluded):
/// `[args,*]`, `until program`, `frames alts*`, the invariants and `simp [args,*]`.
struct VCGenParts {
    lb_tk: Option<Syntax>,
    args: Option<Vec<Syntax>>,
    rb_tk: Option<Syntax>,
    until_tk: Option<Syntax>,
    until_program: Option<Syntax>,
    frames_tk: Option<Syntax>,
    frame_alts: Option<Vec<Syntax>>,
    invariant_alts: Option<Syntax>,
    simp_tk: Option<Syntax>,
    simp_lb_tk: Option<Syntax>,
    simp_args: Option<Vec<Syntax>>,
    simp_rb_tk: Option<Syntax>,
}

/// The checks of the optional parts of the `vcgen` tactics (`VCGenParts`).
fn vcgen_parts(stx: &Syntax) -> R<VCGenParts> {
    let (lb_tk, args_, rb_tk) = match opt_group(stx, 2, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    };
    let (until_tk, until_program) = match opt_group(stx, 3, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    };
    let (frames_tk, frame_alts) = match opt_group(stx, 4, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1)))),
        None => (None, None),
    };
    let invariant_alts = opt_of(stx, 5, Some(K_INVARIANT_ALTS.get()))?;
    let (simp_tk, simp_lb_tk, simp_args, simp_rb_tk) = match opt_group(stx, 6, 4)? {
        Some(g) => (
            Some(arg(&g, 0)),
            Some(arg(&g, 1)),
            Some(args(&arg(&g, 2))),
            Some(arg(&g, 3)),
        ),
        None => (None, None, None, None),
    };
    Ok(VCGenParts {
        lb_tk,
        args: args_,
        rb_tk,
        until_tk,
        until_program,
        frames_tk,
        frame_alts,
        invariant_alts,
        simp_tk,
        simp_lb_tk,
        simp_args,
        simp_rb_tk,
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.vcgen",
    decl = "Lean.Fmt.fmtVCGen",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Tactic.lean:114"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVCGen", boxed)]
pub fn fmt_v_c_gen(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VCGEN.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let parts = vcgen_parts(&stx)?;
        let (with_tk, discharge) = match opt_group(&stx, 7, 2)? {
            Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
            None => (None, None),
        };
        fmt_v_c_gen_like(
            m,
            arg(&stx, 0),
            cfg,
            parts.lb_tk,
            parts.args,
            parts.rb_tk,
            parts.until_tk,
            parts.until_program,
            parts.frames_tk,
            &parts.frame_alts.unwrap_or_default(),
            parts.invariant_alts,
            parts.simp_tk,
            parts.simp_lb_tk,
            parts.simp_args,
            parts.simp_rb_tk,
            with_tk,
            discharge,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.Grind.vcgen",
    decl = "Lean.Fmt.fmtGrindVCGen",
    lean_src = "Lean/Fmt/Formatters/Std/WP/Tactic.lean:126"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGrindVCGen", boxed)]
pub fn fmt_grind_v_c_gen(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GRIND_VCGEN.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let parts = vcgen_parts(&stx)?;
        fmt_v_c_gen_like(
            m,
            arg(&stx, 0),
            cfg,
            parts.lb_tk,
            parts.args,
            parts.rb_tk,
            parts.until_tk,
            parts.until_program,
            parts.frames_tk,
            &parts.frame_alts.unwrap_or_default(),
            parts.invariant_alts,
            parts.simp_tk,
            parts.simp_lb_tk,
            parts.simp_args,
            parts.simp_rb_tk,
            None,
            None,
        )
    })
}
