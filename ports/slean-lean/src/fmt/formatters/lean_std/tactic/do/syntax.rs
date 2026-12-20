//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatters of the `Std.Tactic.Do` tactics (`mintro`, `mcases`, `mspec`, `mvcgen`, …) and of
//! their patterns.

use crate::fmt::common_formatters::join_alt_pats;
use crate::fmt::formatters::lean_std::wp::tactic::{fmt_v_c_gen_head, fmt_v_c_gen_simp_args};
use crate::fmt::formatters::prelude::*;

crate::static_name! {
    K_MCLEAR = "Lean.Parser.Tactic.mclear";
    K_MEXACT = "Lean.Parser.Tactic.mexact";
    K_MPURE = "Lean.Parser.Tactic.mpure";
    K_MRENAME_I = "Lean.Parser.Tactic.mrenameI";
    K_MSPECIALIZE = "Lean.Parser.Tactic.mspecialize";
    K_MSPECIALIZE_PURE = "Lean.Parser.Tactic.mspecializePure";
    K_MREFINE = "Lean.Parser.Tactic.mrefine";
    K_MINTRO = "Lean.Parser.Tactic.mintro";
    K_MREVERT = "Lean.Parser.Tactic.mrevert";
    K_MSPEC_NO_BIND = "Lean.Parser.Tactic.mspecNoBind";
    K_MSPEC_NO_SIMP = "Lean.Parser.Tactic.mspecNoSimp";
    K_MSPEC = "Lean.Parser.Tactic.mspec";
    K_MEXISTS = "Lean.Parser.Tactic.mexists";
    K_MDUP = "Lean.Parser.Tactic.mdup";
    K_MHAVE = "Lean.Parser.Tactic.mhave";
    K_MREPLACE = "Lean.Parser.Tactic.mreplace";
    K_MCASES_PAT_ALTS = "Lean.Parser.Tactic.mcasesPatAlts";
    K_MCASES_PAT_ONE = "Lean.Parser.Tactic.mcasesPat_";
    K_MCASES_PAT_TUPLE = "Lean.Parser.Tactic.mcasesPat⟨_⟩";
    K_MCASES_PAT_PAREN = "Lean.Parser.Tactic.mcasesPat(_)";
    K_MCASES_PAT_PURE = "Lean.Parser.Tactic.mcasesPat⌜_⌝";
    K_MCASES_PAT_STATEFUL = "Lean.Parser.Tactic.mcasesPat□_";
    K_MCASES_PAT_PURE_ABBREV = "Lean.Parser.Tactic.mcasesPat%_";
    K_MCASES_PAT_STATEFUL_ABBREV = "Lean.Parser.Tactic.mcasesPat#_";
    K_MCASES = "Lean.Parser.Tactic.mcases";
    K_MREFINE_PAT_ONE = "Lean.Parser.Tactic.mrefinePat_";
    K_MREFINE_PAT_TUPLE = "Lean.Parser.Tactic.mrefinePat⟨_⟩";
    K_MREFINE_PATS = "Lean.Parser.Tactic.mrefinePats";
    K_MREFINE_PAT_PAREN = "Lean.Parser.Tactic.mrefinePat(_)";
    K_MREFINE_PAT_PURE = "Lean.Parser.Tactic.mrefinePat⌜_⌝";
    K_MREFINE_PAT_STATEFUL = "Lean.Parser.Tactic.mrefinePat□_";
    K_MREFINE_PAT_HOLE = "Lean.Parser.Tactic.mrefinePat?_";
    K_MREFINE_PAT_PURE_ABBREV = "Lean.Parser.Tactic.mrefinePat%_";
    K_MREFINE_PAT_STATEFUL_ABBREV = "Lean.Parser.Tactic.mrefinePat#_";
    K_MINTRO_PAT_CASES = "Lean.Parser.Tactic.mintroPat_";
    K_MINTRO_PAT_FORALL = "Lean.Parser.Tactic.mintroPat∀_";
    K_MREVERT_PAT_ONE = "Lean.Parser.Tactic.mrevertPat_";
    K_MREVERT_PAT_FORALL = "Lean.Parser.Tactic.mrevertPat∀_";
    K_VC_ALT = "Lean.Parser.Tactic.vcAlt";
    K_VC_ALTS = "Lean.Parser.Tactic.vcAlts";
    K_MVCGEN = "Lean.Parser.Tactic.mvcgen";
    K_MVCGEN_HINT = "Lean.Parser.Tactic.mvcgenHint";
    K_INVARIANT_ALTS = "Lean.Parser.Tactic.invariantAlts";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_TERM_APP = "Lean.Parser.Term.app";
    K_BINDER_IDENT = "Lean.binderIdent";
    K_IDENT = "ident";
    K_NUM = "num";
}

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// `tk t`: the keyword at argument 0 applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, t]))
}

/// `tk ts*`: the keyword at argument 0 applied to the formatted array at argument 1.
fn keyword_applied_to_array(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let ts = fmt_array(m, &args(&arg(stx, 1)))?;
    let mut terms = vec![tk];
    terms.extend(ts);
    Ok(pseudo_app(&terms))
}

/// `tk $[$spec?:term]?`: the keyword at argument 0 applied to the optional spec.
fn keyword_with_opt(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let spec = opt_of(stx, 1, None)?;
    let tk = fmt(m, arg(stx, 0))?;
    let spec = fmt_opt(m, spec)?;
    Ok(pseudo_app(&[tk, spec]))
}

/// `lb t rb`, parenthesized.
fn parenthesized(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let lb_tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    let rb_tk = fmt(m, arg(stx, 2))?;
    Ok(l::parens(lb_tk, t, rb_tk))
}

/// `tk t`: the prefix operator at argument 0 applied to the syntax at argument 1.
fn prefixed(m: &mut FmtM<'_>, stx: &Syntax, format: l::PrefixOperatorFormat) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(l::prefix_operator(tk, t, format))
}

/// `lb pats,* rb`: the patterns as a tuple.
fn pattern_tuple(m: &mut FmtM<'_>, lb_tk: Syntax, pats: &[Syntax], rb_tk: Syntax) -> R<TaggedDoc> {
    let lb_tk = fmt(m, lb_tk)?;
    let pats = fmt_tsep_array(m, pats)?;
    let rb_tk = fmt(m, rb_tk)?;
    Ok(l::tuple(lb_tk, ",", pats, rb_tk))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mclear",
    decl = "Lean.Fmt.fmtMClear",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMClear", boxed)]
pub fn fmt_m_clear(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCLEAR.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mexact",
    decl = "Lean.Fmt.fmtMExact",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:27"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMExact", boxed)]
pub fn fmt_m_exact(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MEXACT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mpure",
    decl = "Lean.Fmt.fmtMPure",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:35"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMPure", boxed)]
pub fn fmt_m_pure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MPURE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrenameI",
    decl = "Lean.Fmt.fmtMRenameI",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:43"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRenameI", boxed)]
pub fn fmt_m_rename_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MRENAME_I.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mspecialize",
    decl = "Lean.Fmt.fmtMSpecialize",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:51"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMSpecialize", boxed)]
pub fn fmt_m_specialize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MSPECIALIZE.get()))?;
        let h = arg_of(&stx, 1, K_IDENT.get())?;
        let mspecialize_tk = fmt(m, arg(&stx, 0))?;
        let h = fmt(m, h)?;
        let args_ = fmt_array(m, &args(&arg(&stx, 2)))?;
        let mut terms = vec![mspecialize_tk, h];
        terms.extend(args_);
        Ok(pseudo_app(&terms))
    })
}

/// The quotation `mspecialize_pure%$tk $h:term $args:term* =>%$arrowTk $name:ident` parses
/// `$h:term $args:term*` as one term, an application: its compiled pattern wants argument 1 to be
/// an application (`h` and its arguments) and the `(colGt term:max)*` at argument 2 to be empty.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mspecializePure",
    decl = "Lean.Fmt.fmtMSpecializePure",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:60"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMSpecializePure", boxed)]
pub fn fmt_m_specialize_pure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MSPECIALIZE_PURE.get()))?;
        let app = arg_of(&stx, 1, K_TERM_APP.get())?;
        check(matches_null(&arg(&stx, 2), 0))?;
        let name = arg_of(&stx, 4, K_IDENT.get())?;
        let mspecialize_pure_tk = fmt(m, arg(&stx, 0))?;
        let h = fmt(m, arg(&app, 0))?;
        let args_ = fmt_array(m, &args(&arg(&app, 1)))?;
        let arrow_tk = fmt(m, arg(&stx, 3))?;
        let name = fmt(m, name)?;
        let mut lhs = vec![h];
        lhs.extend(args_);
        let assignment = l::assignment_declaration(pseudo_app(&lhs), arrow_tk, name, false);
        Ok(pseudo_app(&[mspecialize_pure_tk, assignment]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefine",
    decl = "Lean.Fmt.fmtMRefine",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:73"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefine", boxed)]
pub fn fmt_m_refine(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mintro",
    decl = "Lean.Fmt.fmtMIntro",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:81"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMIntro", boxed)]
pub fn fmt_m_intro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MINTRO.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrevert",
    decl = "Lean.Fmt.fmtMRevert",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:89"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRevert", boxed)]
pub fn fmt_m_revert(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREVERT.get()))?;
        keyword_applied_to_array(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mspecNoBind",
    decl = "Lean.Fmt.fmtMSpecNoBind",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:97"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMSpecNoBind", boxed)]
pub fn fmt_m_spec_no_bind(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MSPEC_NO_BIND.get()))?;
        keyword_with_opt(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mspecNoSimp",
    decl = "Lean.Fmt.fmtMSpecNoSimp",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:105"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMSpecNoSimp", boxed)]
pub fn fmt_m_spec_no_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MSPEC_NO_SIMP.get()))?;
        keyword_with_opt(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mspec",
    decl = "Lean.Fmt.fmtMSpec",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:113"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMSpec", boxed)]
pub fn fmt_m_spec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MSPEC.get()))?;
        keyword_with_opt(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mexists",
    decl = "Lean.Fmt.fmtMExists",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:121"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMExists", boxed)]
pub fn fmt_m_exists(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MEXISTS.get()))?;
        let mexists_tk = fmt(m, arg(&stx, 0))?;
        let witnesses = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        Ok(pseudo_app(&[mexists_tk, l::sep_fill(",", witnesses)]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mdup",
    decl = "Lean.Fmt.fmtMDup",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:129"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMDup", boxed)]
pub fn fmt_m_dup(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MDUP.get()))?;
        let h = arg_of(&stx, 1, K_IDENT.get())?;
        let h_prime = arg_of(&stx, 3, K_IDENT.get())?;
        let mdup_tk = fmt(m, arg(&stx, 0))?;
        let h = fmt(m, h)?;
        let arrow_tk = fmt(m, arg(&stx, 2))?;
        let h_prime = fmt(m, h_prime)?;
        let assignment = l::assignment_declaration(h, arrow_tk, h_prime, false);
        Ok(pseudo_app(&[mdup_tk, assignment]))
    })
}

/// `fmtMHaveLike`: `tk h $[: type]? := body`.
#[allow(clippy::too_many_arguments)]
pub fn fmt_m_have_like(
    m: &mut FmtM<'_>,
    keyword_tk: Syntax,
    h: Syntax,
    type_ascription_tk_q: Option<Syntax>,
    type_q: Option<Syntax>,
    colon_eq_tk: Syntax,
    body: Syntax,
) -> R<TaggedDoc> {
    let keyword_tk = fmt(m, keyword_tk)?;
    let h = fmt(m, h)?;
    let type_ascription_tk = fmt_opt(m, type_ascription_tk_q)?;
    let type_ = fmt_opt(m, type_q)?;
    let colon_eq_tk = fmt(m, colon_eq_tk)?;
    let body = fmt(m, body)?;
    let decl = l::type_ascription(
        h,
        type_ascription_tk,
        type_,
        l::InfixOperatorFormat::dense(),
    );
    let signature = l::let_decl(keyword_tk, p::empty(), decl, l::LetTermFormat::default());
    Ok(l::assignment_declaration(
        signature,
        colon_eq_tk,
        body,
        false,
    ))
}

/// `tk $h:ident $[:%$typeAscriptionTk? $type?:term]? :=%$colonEqTk $body:term`
fn m_have_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let h = arg_of(stx, 1, K_IDENT.get())?;
    let (type_ascription_tk, type_) = match opt_group(stx, 2, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    };
    fmt_m_have_like(
        m,
        arg(stx, 0),
        h,
        type_ascription_tk,
        type_,
        arg(stx, 3),
        arg(stx, 4),
    )
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mhave",
    decl = "Lean.Fmt.fmtMHave",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:153"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMHave", boxed)]
pub fn fmt_m_have(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MHAVE.get()))?;
        m_have_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mreplace",
    decl = "Lean.Fmt.fmtMReplace",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:159"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMReplace", boxed)]
pub fn fmt_m_replace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREPLACE.get()))?;
        m_have_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPatAlts",
    decl = "Lean.Fmt.fmtMCasesPatAlts",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:165"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatAlts", boxed)]
pub fn fmt_m_cases_pat_alts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_ALTS.get()))?;
        let pats = fmt_tsep_array(m, &args(&arg(&stx, 0)))?;
        Ok(p::nested(l::horizontal_or_vertical(
            &join_alt_pats(p::empty(), pats),
            true,
        )))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat_",
    decl = "Lean.Fmt.fmtMCasesPatOne",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:172"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatOne", boxed)]
pub fn fmt_m_cases_pat_one(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_ONE.get()))?;
        let h = arg_of(&stx, 0, K_BINDER_IDENT.get())?;
        fmt(m, h)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat-",
    decl = "Lean.Fmt.fmtMCasesPatClear",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:177"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatClear", boxed)]
pub fn fmt_m_cases_pat_clear(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| fmt_atomic(m, stx))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat⟨_⟩",
    decl = "Lean.Fmt.fmtMCasesPatTuple",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:180"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatTuple", boxed)]
pub fn fmt_m_cases_pat_tuple(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_TUPLE.get()))?;
        pattern_tuple(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat(_)",
    decl = "Lean.Fmt.fmtMCasesPatParen",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:189"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatParen", boxed)]
pub fn fmt_m_cases_pat_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_PAREN.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_MCASES_PAT_ALTS.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat⌜_⌝",
    decl = "Lean.Fmt.fmtMCasesPatPure",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:198"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatPure", boxed)]
pub fn fmt_m_cases_pat_pure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_PURE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat□_",
    decl = "Lean.Fmt.fmtMCasesPatStateful",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:207"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatStateful", boxed)]
pub fn fmt_m_cases_pat_stateful(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_STATEFUL.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat%_",
    decl = "Lean.Fmt.fmtMCasesPatPureAbbrev",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:215"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatPureAbbrev", boxed)]
pub fn fmt_m_cases_pat_pure_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_PURE_ABBREV.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcasesPat#_",
    decl = "Lean.Fmt.fmtMCasesPatStatefulAbbrev",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:223"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCasesPatStatefulAbbrev", boxed)]
pub fn fmt_m_cases_pat_stateful_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES_PAT_STATEFUL_ABBREV.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mcases",
    decl = "Lean.Fmt.fmtMCases",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:231"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMCases", boxed)]
pub fn fmt_m_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MCASES.get()))?;
        let h = arg_of(&stx, 1, K_IDENT.get())?;
        let mcases_tk = fmt(m, arg(&stx, 0))?;
        let h = fmt(m, h)?;
        let with_tk = fmt(m, arg(&stx, 2))?;
        let pat = fmt(m, arg(&stx, 3))?;
        let lhs = pseudo_app(&[mcases_tk, h]);
        let with = l::keyword_prefixed_term(with_tk, pat, l::KeywordPrefixedTermFormat::Sticky);
        Ok(pseudo_app(&[lhs, with]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat_",
    decl = "Lean.Fmt.fmtMRefinePatOne",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:243"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatOne", boxed)]
pub fn fmt_m_refine_pat_one(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_ONE.get()))?;
        let h = arg_of(&stx, 0, K_BINDER_IDENT.get())?;
        fmt(m, h)
    })
}

/// The patterns of `⟨…⟩` are an `mrefinePats` node, a `sepBy1` of `mrefinePat`s.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat⟨_⟩",
    decl = "Lean.Fmt.fmtMRefinePatTuple",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:248"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatTuple", boxed)]
pub fn fmt_m_refine_pat_tuple(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_TUPLE.get()))?;
        let pats = arg_of(&stx, 1, K_MREFINE_PATS.get())?;
        pattern_tuple(m, arg(&stx, 0), &args(&arg(&pats, 0)), arg(&stx, 2))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat(_)",
    decl = "Lean.Fmt.fmtMRefinePatParen",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:257"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatParen", boxed)]
pub fn fmt_m_refine_pat_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_PAREN.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat⌜_⌝",
    decl = "Lean.Fmt.fmtMRefinePatPure",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:266"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatPure", boxed)]
pub fn fmt_m_refine_pat_pure(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_PURE.get()))?;
        parenthesized(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat□_",
    decl = "Lean.Fmt.fmtMRefinePatStateful",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:275"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatStateful", boxed)]
pub fn fmt_m_refine_pat_stateful(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_STATEFUL.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat?_",
    decl = "Lean.Fmt.fmtMRefinePatHole",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:283"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatHole", boxed)]
pub fn fmt_m_refine_pat_hole(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_HOLE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat%_",
    decl = "Lean.Fmt.fmtMRefinePatPureAbbrev",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:291"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatPureAbbrev", boxed)]
pub fn fmt_m_refine_pat_pure_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_PURE_ABBREV.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrefinePat#_",
    decl = "Lean.Fmt.fmtMRefinePatStatefulAbbrev",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:299"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRefinePatStatefulAbbrev", boxed)]
pub fn fmt_m_refine_pat_stateful_abbrev(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREFINE_PAT_STATEFUL_ABBREV.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithoutSpacingIfAtomic)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mintroPat_",
    decl = "Lean.Fmt.fmtMIntroPatCases",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:307"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMIntroPatCases", boxed)]
pub fn fmt_m_intro_pat_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MINTRO_PAT_CASES.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mintroPat∀_",
    decl = "Lean.Fmt.fmtMIntroPatForall",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:312"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMIntroPatForall", boxed)]
pub fn fmt_m_intro_pat_forall(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MINTRO_PAT_FORALL.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get()))?;
        prefixed(m, &stx, l::PrefixOperatorFormat::WithSpacing)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrevertPat_",
    decl = "Lean.Fmt.fmtMRevertPatOne",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:320"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRevertPatOne", boxed)]
pub fn fmt_m_revert_pat_one(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREVERT_PAT_ONE.get()))?;
        let h = arg_of(&stx, 0, K_IDENT.get())?;
        fmt(m, h)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mrevertPat∀_",
    decl = "Lean.Fmt.fmtMRevertPatForall",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:325"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMRevertPatForall", boxed)]
pub fn fmt_m_revert_pat_forall(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MREVERT_PAT_FORALL.get()))?;
        let n = opt_of(&stx, 1, Some(K_NUM.get()))?;
        let forall_tk = fmt(m, arg(&stx, 0))?;
        let n = fmt_opt(m, n)?;
        Ok(l::prefix_operator(
            forall_tk,
            n,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

/// `fmtVCAlt`: `| args|* => seq`.
pub fn fmt_v_c_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    check(is_of_kind(&stx, K_VC_ALT.get()))?;
    let seq = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
    let pipe_tk = fmt(m, arg(&stx, 0))?;
    let args_ = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
    let arrow_tk = fmt(m, arg(&stx, 2))?;
    let seq = fmt(m, seq)?;
    let sub_alts = join_alt_pats(pipe_tk, args_);
    Ok(l::alt(&sub_alts, arrow_tk, seq, false))
}

/// Each alternative of `$[$alts:vcAlt]*` is checked to be a `vcAlt`.
#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.vcAlts",
    decl = "Lean.Fmt.fmtVCAlts",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:343"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtVCAlts", boxed)]
pub fn fmt_v_c_alts(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VC_ALTS.get()))?;
        let tac = opt_of(&stx, 1, None)?;
        let alts = args(&arg(&stx, 2));
        for alt in &alts {
            check(is_of_kind(alt, K_VC_ALT.get()))?;
        }
        let with_tk = fmt(m, arg(&stx, 0))?;
        let tac = fmt_opt(m, tac)?;
        let mut vc_alts = Vec::with_capacity(alts.len());
        for alt in alts {
            vc_alts.push(fmt_v_c_alt(m, alt)?);
        }
        let keyword = pseudo_app(&[with_tk, tac]);
        Ok(l::keyword_prefixed_alts(
            keyword,
            &vc_alts,
            l::KeywordPrefixedTermFormat::Sticky,
        ))
    })
}

/// `$[[%$lbTk? $args?,* ]%$rbTk?]?` at argument 2: the brackets and the elements of the simp
/// arguments.
fn opt_simp_args(stx: &Syntax) -> R<(Option<Syntax>, Option<Vec<Syntax>>, Option<Syntax>)> {
    Ok(match opt_group(stx, 2, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mvcgen",
    decl = "Lean.Fmt.fmtMVCGen",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:353"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMVCGen", boxed)]
pub fn fmt_m_v_c_gen(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MVCGEN.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let (lb_tk, args_, rb_tk) = opt_simp_args(&stx)?;
        let invariant_alts = opt_of(&stx, 3, Some(K_INVARIANT_ALTS.get()))?;
        let vc_alts = opt_of(&stx, 4, Some(K_VC_ALTS.get()))?;
        let head = fmt_v_c_gen_head(m, arg(&stx, 0), cfg)?;
        let args_ = fmt_v_c_gen_simp_args(m, lb_tk, args_, rb_tk)?;
        let invariant_alts = fmt_opt(m, invariant_alts)?;
        let vc_alts = fmt_opt(m, vc_alts)?;
        let invariants_block = l::Block {
            block: invariant_alts,
            hard_nested_if_first: false,
        };
        let vc_alts_block = l::Block {
            block: vc_alts,
            hard_nested_if_first: false,
        };
        Ok(l::blocks(
            &[head.into(), args_.into(), invariants_block, vc_alts_block],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.mvcgenHint",
    decl = "Lean.Fmt.fmtMVCGenHint",
    lean_src = "Lean/Fmt/Formatters/Std/Tactic/Do/Syntax.lean:366"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMVCGenHint", boxed)]
pub fn fmt_m_v_c_gen_hint(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_MVCGEN_HINT.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let (lb_tk, args_, rb_tk) = opt_simp_args(&stx)?;
        let head = fmt_v_c_gen_head(m, arg(&stx, 0), cfg)?;
        let args_ = fmt_v_c_gen_simp_args(m, lb_tk, args_, rb_tk)?;
        Ok(pseudo_app(&[head, args_]))
    })
}
