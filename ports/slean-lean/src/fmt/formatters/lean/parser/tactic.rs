//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/Tactic.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the tactics of `Lean.Parser.Tactic`.

use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_MATCH = "Lean.Parser.Tactic.match";
    K_INTRO_MATCH = "Lean.Parser.Tactic.introMatch";
    K_GENERALIZING_PARAM = "Lean.Parser.Term.generalizingParam";
    K_MOTIVE = "Lean.Parser.Term.motive";
    K_MATCH_ALTS = "Lean.Parser.Term.matchAlts";
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.unknown",
    decl = "Lean.Fmt.fmtUnknownTactic",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Tactic.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnknownTactic", boxed)]
pub fn fmt_unknown_tactic(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let arg = p::get_stx_arg_bang(stx, 0)?;
        fmt(m, arg)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.match",
    decl = "Lean.Fmt.fmtTacticMatch",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Tactic.lean:22"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticMatch", boxed)]
pub fn fmt_tactic_match(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MATCH.get()))?;
        let generalizing_param = opt_of(&stx, 1, Some(K_GENERALIZING_PARAM.get()))?;
        let motive = opt_of(&stx, 2, Some(K_MOTIVE.get()))?;
        let match_alts = arg_of(&stx, 5, K_MATCH_ALTS.get())?;
        let match_tk = fmt(m, arg(&stx, 0))?;
        let generalizing_param = fmt_opt(m, generalizing_param)?;
        let motive = fmt_opt(m, motive)?;
        let match_lhs = l::pseudo_application(
            &[match_tk, generalizing_param, motive],
            l::PseudoApplicationFormat::default(),
        );
        let match_discrs = fmt_tsep_array(m, &args(&arg(&stx, 3)))?;
        let with_tk = fmt(m, arg(&stx, 4))?;
        let match_alts = fmt(m, match_alts)?;
        let r#match = l::keyword_prefixed_sep_fill(
            match_lhs,
            ",",
            match_discrs,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        );
        let format = l::KeywordSeparatedFormat {
            allow_flattening: false,
            nested_rhs: false,
        };
        Ok(l::keyword_separated(r#match, with_tk, match_alts, format))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.introMatch",
    decl = "Lean.Fmt.fmtIntroMatch",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/Tactic.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIntroMatch", boxed)]
pub fn fmt_intro_match(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INTRO_MATCH.get()))?;
        let match_alts = arg_of(&stx, 1, K_MATCH_ALTS.get())?;
        let intro_tk = fmt(m, arg(&stx, 0))?;
        let match_alts = fmt(m, match_alts)?;
        Ok(l::lines(&[intro_tk, match_alts]))
    })
}
