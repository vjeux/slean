//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/RCases.lean` (Copyright Lean FRO, Apache 2.0).

use crate::fmt::common_formatters::{fmt_binder, join_alt_pats};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_RCASES_PAT_MED = "Lean.Parser.Tactic.rcasesPatMed";
    K_RCASES_PAT_LO = "Lean.Parser.Tactic.rcasesPatLo";
    K_RCASES_PAT_ONE = "Lean.Parser.Tactic.rcasesPat.one";
    K_RCASES_PAT_EXPLICIT = "Lean.Parser.Tactic.rcasesPat.explicit";
    K_RCASES_PAT_TUPLE = "Lean.Parser.Tactic.rcasesPat.tuple";
    K_RCASES_PAT_PAREN = "Lean.Parser.Tactic.rcasesPat.paren";
    K_RINTRO_PAT_ONE = "Lean.Parser.Tactic.rintroPat.one";
    K_RINTRO_PAT_BINDER = "Lean.Parser.Tactic.rintroPat.binder";
    K_RCASES = "Lean.Parser.Tactic.rcases";
    K_OBTAIN = "Lean.Parser.Tactic.obtain";
    K_RINTRO = "Lean.Parser.Tactic.rintro";
    K_IDENT = "ident";
}

/// `$[:%$colonTk? $type?:term]?` at argument `i` of `stx`: the colon and the type.
fn type_ascription_suffix(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcasesPatMed",
    decl = "Lean.Fmt.fmtRCasesPatMed",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:18"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRCasesPatMed", boxed)]
pub fn fmt_r_cases_pat_med(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES_PAT_MED.get()))?;
        let pats = fmt_tsep_array(m, &args(&arg(&stx, 0)))?;
        Ok(p::nested(l::horizontal_or_vertical(
            &join_alt_pats(p::empty(), pats),
            true,
        )))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcasesPatLo",
    decl = "Lean.Fmt.fmtRCasesPatLo",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:25"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRCasesPatLo", boxed)]
pub fn fmt_r_cases_pat_lo(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES_PAT_LO.get()))?;
        let pat = arg_of(&stx, 0, K_RCASES_PAT_MED.get())?;
        let (colon_tk, type_) = type_ascription_suffix(&stx, 1)?;
        let pat = fmt(m, pat)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let type_ = fmt_opt(m, type_)?;
        Ok(l::type_ascription(
            pat,
            colon_tk,
            type_,
            l::InfixOperatorFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcasesPat.one",
    decl = "Lean.Fmt.fmtRCasesPatOne",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:34"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRCasesPatOne", boxed)]
pub fn fmt_r_cases_pat_one(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES_PAT_ONE.get()))?;
        let x = arg_of(&stx, 0, K_IDENT.get())?;
        fmt(m, x)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcasesPat.explicit",
    decl = "Lean.Fmt.fmtRCasesPatExplicit",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:39"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRCasesPatExplicit", boxed)]
pub fn fmt_r_cases_pat_explicit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES_PAT_EXPLICIT.get()))?;
        let at_tk = fmt(m, arg(&stx, 0))?;
        let pat = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            at_tk,
            pat,
            l::PrefixOperatorFormat::WithoutSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcasesPat.tuple",
    decl = "Lean.Fmt.fmtRCasesPatTuple",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRCasesPatTuple", boxed)]
pub fn fmt_r_cases_pat_tuple(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES_PAT_TUPLE.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let pats = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::tuple(lb_tk, ",", pats, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcasesPat.paren",
    decl = "Lean.Fmt.fmtRCasesPatParen",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:56"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRCasesPatParen", boxed)]
pub fn fmt_r_cases_pat_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES_PAT_PAREN.get()))?;
        let pat = arg_of(&stx, 1, K_RCASES_PAT_LO.get())?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let pat = fmt(m, pat)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parens(lb_tk, pat, rb_tk))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rintroPat.one",
    decl = "Lean.Fmt.fmtRIntroPatOne",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:65"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRIntroPatOne", boxed)]
pub fn fmt_r_intro_pat_one(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RINTRO_PAT_ONE.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rintroPat.binder",
    decl = "Lean.Fmt.fmtRIntroPatBinder",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:70"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRIntroPatBinder", boxed)]
pub fn fmt_r_intro_pat_binder(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RINTRO_PAT_BINDER.get()))?;
        let (type_ascription_tk, type_) = type_ascription_suffix(&stx, 2)?;
        fmt_binder(
            m,
            &[arg(&stx, 0)],
            &args(&arg(&stx, 1)),
            &[],
            type_ascription_tk,
            type_,
            None,
            &[arg(&stx, 3)],
            l::SignatureKind::Local {
                respect_pseudo_alignment: true,
            },
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rcases",
    decl = "Lean.Fmt.fmtTacticRCases",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:77"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticRCases", boxed)]
pub fn fmt_tactic_r_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RCASES.get()))?;
        let (with_tk, pat) = match opt_group(&stx, 2, 2)? {
            Some(g) => (
                Some(arg(&g, 0)),
                Some(arg_of(&g, 1, K_RCASES_PAT_LO.get())?),
            ),
            None => (None, None),
        };
        let rcases_tk = fmt(m, arg(&stx, 0))?;
        let targets = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let with_tk = fmt_opt(m, with_tk)?;
        let pat = fmt_opt(m, pat)?;
        let lhs = l::keyword_prefixed_sep_fill(
            rcases_tk,
            ",",
            targets,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        );
        let with = l::keyword_prefixed_term(with_tk, pat, l::KeywordPrefixedTermFormat::Sticky);
        Ok(l::pseudo_application(
            &[lhs, with],
            l::PseudoApplicationFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.obtain",
    decl = "Lean.Fmt.fmtTacticObtain",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:89"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticObtain", boxed)]
pub fn fmt_tactic_obtain(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OBTAIN.get()))?;
        let pat = opt_of(&stx, 1, Some(K_RCASES_PAT_MED.get()))?;
        let (colon_tk, type_) = type_ascription_suffix(&stx, 2)?;
        let (assign_tk, vals) = match opt_group(&stx, 3, 2)? {
            Some(g) => (Some(arg(&g, 0)), args(&arg(&g, 1))),
            None => (None, Vec::new()),
        };
        let obtain_tk = fmt(m, arg(&stx, 0))?;
        let pat = fmt_opt(m, pat)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let assign_tk = fmt_opt(m, assign_tk)?;
        let annotated_pat =
            l::type_ascription(pat, colon_tk, type_, l::InfixOperatorFormat::dense());
        let signature = l::pseudo_application(
            &[obtain_tk, annotated_pat],
            l::PseudoApplicationFormat::default(),
        );
        let vals = fmt_tsep_array(m, &vals)?;
        let vals = l::sep_horizontal_or_vertical(",", vals, true);
        Ok(l::assignment_declaration(signature, assign_tk, vals, false))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rintro",
    decl = "Lean.Fmt.fmtTacticRIntro",
    lean_src = "Lean/Fmt/Formatters/Init/RCases.lean:105"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticRIntro", boxed)]
pub fn fmt_tactic_r_intro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RINTRO.get()))?;
        let (colon_tk, type_) = type_ascription_suffix(&stx, 2)?;
        let rintro_tk = fmt(m, arg(&stx, 0))?;
        let pats = fmt_array(m, &args(&arg(&stx, 1)))?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let type_ = fmt_opt(m, type_)?;
        let pats = l::fill(&pats);
        let annotated_pats =
            l::type_ascription(pats, colon_tk, type_, l::InfixOperatorFormat::dense());
        Ok(l::pseudo_application(
            &[rintro_tk, annotated_pats],
            l::PseudoApplicationFormat::default(),
        ))
    })
}
