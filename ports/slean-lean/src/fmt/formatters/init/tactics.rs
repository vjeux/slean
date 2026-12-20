//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Tactics.lean` (Copyright Lean FRO,
//! Apache 2.0): the formatters of the builtin tactics.

use crate::fmt::common_formatters::{
    fmt_alts_tactic, fmt_app_like, fmt_named_argument_term, fmt_rw_like, fmt_simp_like,
    join_alt_pats, tactic_opt_config_items,
};
use crate::fmt::formatters::lean::parser::term::{fmt_full_let_rec_decl, fmt_suffices_decl};
use crate::fmt::formatters::prelude::*;
use crate::fmt::primitives::SepArray;
use lean_obj::LArray;
use lean_types::lean::fmt::fmt_m::attribute::{Conditional, ConditionalApi as _};
use lean_types::{Option as LOption, OptionApi as _};

crate::static_name! {
    K_POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem";
    K_NEG_CONFIG_ITEM = "Lean.Parser.Tactic.negConfigItem";
    K_VAL_CONFIG_ITEM = "Lean.Parser.Tactic.valConfigItem";
    K_CONFIG = "Lean.Parser.Tactic.config";
    K_CONFIG_ITEM = "Lean.Parser.Tactic.configItem";
    K_LOCATION_WILDCARD = "Lean.Parser.Tactic.locationWildcard";
    K_LOCATION_HYP = "Lean.Parser.Tactic.locationHyp";
    K_INTRO = "Lean.Parser.Tactic.intro";
    K_INTROS = "Lean.Parser.Tactic.intros";
    K_REVERT = "Lean.Parser.Tactic.revert";
    K_CLEAR = "Lean.Parser.Tactic.clear";
    K_CLEAR_VALUE = "Lean.Parser.Tactic.clearValue";
    K_SUBST = "Lean.Parser.Tactic.subst";
    K_APPLY = "Lean.Parser.Tactic.apply";
    K_EXACT = "Lean.Parser.Tactic.exact";
    K_REFINE = "Lean.Parser.Tactic.refine";
    K_REFINE_PRIME = "Lean.Parser.Tactic.refine'";
    K_CONSTRUCTOR = "Lean.Parser.Tactic.constructor";
    K_CONSTRUCTOR_BANG = "Lean.Parser.Tactic.constructorBang";
    K_TRACE_MESSAGE = "Lean.Parser.Tactic.traceMessage";
    K_ROTATE_LEFT = "Lean.Parser.Tactic.rotateLeft";
    K_ROTATE_RIGHT = "Lean.Parser.Tactic.rotateRight";
    K_FAIL = "Lean.Parser.Tactic.fail";
    K_INJECTIONS = "Lean.Parser.Tactic.injections";
    K_REFINE_LIFT = "Lean.Parser.Tactic.tacticRefine_lift_";
    K_REFINE_LIFT_PRIME = "Lean.Parser.Tactic.tacticRefine_lift'_";
    K_RENAME_I = "Lean.Parser.Tactic.renameI";
    K_DBG_TRACE = "Lean.Parser.Tactic.dbgTrace";
    K_SLEEP = "Lean.Parser.Tactic.sleep";
    K_CONGR = "Lean.Parser.Tactic.congr";
    K_SPECIALIZE = "Lean.Parser.Tactic.specialize";
    K_NORM_CAST_ADD_ELIM = "Lean.Parser.Tactic.normCastAddElim";
    K_SHOW_TERM_ELAB = "Lean.Parser.Tactic.showTermElab";
    K_AS_AUX_LEMMA = "Lean.Parser.Tactic.as_aux_lemma";
    K_RENAME = "Lean.Parser.Tactic.rename";
    K_NEXT = "Lean.Parser.Tactic.tacticNext_=>_";
    K_ALL_GOALS = "Lean.Parser.Tactic.allGoals";
    K_ANY_GOALS = "Lean.Parser.Tactic.anyGoals";
    K_FOCUS = "Lean.Parser.Tactic.focus";
    K_FAIL_IF_SUCCESS = "Lean.Parser.Tactic.failIfSuccess";
    K_WITH_REDUCIBLE = "Lean.Parser.Tactic.withReducible";
    K_WITH_REDUCIBLE_AND_INSTANCES = "Lean.Parser.Tactic.withReducibleAndInstances";
    K_WITH_IMPLICIT = "Lean.Parser.Tactic.withImplicit";
    K_WITH_UNFOLDING_ALL = "Lean.Parser.Tactic.withUnfoldingAll";
    K_WITH_UNFOLDING_NONE = "Lean.Parser.Tactic.withUnfoldingNone";
    K_TRY = "Lean.Parser.Tactic.tacticTry_";
    K_REPEAT = "Lean.Parser.Tactic.tacticRepeat_";
    K_REPEAT_PRIME = "Lean.Parser.Tactic.repeat'";
    K_REPEAT1_PRIME = "Lean.Parser.Tactic.repeat1'";
    K_RUN_TAC = "Lean.Parser.Tactic.runTac";
    K_SHOW_TERM = "Lean.Parser.Tactic.showTerm";
    K_CLASSICAL = "Lean.Parser.Tactic.classical";
    K_STOP = "Lean.Parser.Tactic.tacticStop_";
    K_UNHYGIENIC = "Lean.Parser.Tactic.tacticUnhygienic_";
    K_FIRST = "Lean.Parser.Tactic.first";
    K_PAREN = "Lean.Parser.Tactic.paren";
    K_SIMP_ATTR = "Lean.Parser.Attr.simp";
    K_WF_PREPROCESS_ATTR = "Lean.Parser.Attr.wf_preprocess";
    K_METHOD_SPECS_SIMP_ATTR = "Lean.Parser.Attr.method_specs_simp";
    K_SIMP_LEMMA = "Lean.Parser.Tactic.simpLemma";
    K_SIMP_ERASE = "Lean.Parser.Tactic.simpErase";
    K_SIMP = "Lean.Parser.Tactic.simp";
    K_SIMP_ALL = "Lean.Parser.Tactic.simpAll";
    K_DSIMP = "Lean.Parser.Tactic.dsimp";
    K_PUSH_CAST = "Lean.Parser.Tactic.pushCast";
    K_SIMP_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpTraceArgsRest";
    K_SIMP_ALL_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpAllTraceArgsRest";
    K_DSIMP_TRACE_ARGS_REST = "Lean.Parser.Tactic.dsimpTraceArgsRest";
    K_SIMP_ARGS = "Lean.Parser.Tactic.simpArgs";
    K_DSIMP_ARGS = "Lean.Parser.Tactic.dsimpArgs";
    K_SIMP_TRACE = "Lean.Parser.Tactic.simpTrace";
    K_SIMP_TRACE_BANG = "Lean.Parser.Tactic.tacticSimp?!_";
    K_SIMP_ALL_TRACE = "Lean.Parser.Tactic.simpAllTrace";
    K_SIMP_ALL_TRACE_BANG = "Lean.Parser.Tactic.tacticSimp_all?!_";
    K_DSIMP_TRACE = "Lean.Parser.Tactic.dsimpTrace";
    K_DSIMP_TRACE_BANG = "Lean.Parser.Tactic.tacticDsimp?!_";
    K_SIMPA_ARGS_REST = "Lean.Parser.Tactic.simpaArgsRest";
    K_SIMPA_USING_BANG_ARGS_REST = "Lean.Parser.Tactic.simpaUsingBangArgsRest";
    K_SIMPA = "Lean.Parser.Tactic.simpa";
    K_SIMPA_USING_BANG = "Lean.Parser.Tactic.simpaUsingBang";
    K_SIMPA_BANG = "Lean.Parser.Tactic.tacticSimpa!_";
    K_SIMPA_QUESTION = "Lean.Parser.Tactic.tacticSimpa?_";
    K_SIMPA_QUESTION_BANG = "Lean.Parser.Tactic.tacticSimpa?!_";
    K_SIMPA_BANG_USING_BANG = "Lean.Parser.Tactic.tacticSimpa!__1";
    K_SIMPA_QUESTION_USING_BANG = "Lean.Parser.Tactic.tacticSimpa?__1";
    K_SIMPA_QUESTION_BANG_USING_BANG = "Lean.Parser.Tactic.tacticSimpa?!__1";
    K_SOLVE_BY_ELIM_ERASE = "Lean.Parser.Tactic.SolveByElim.erase";
    K_SOLVE_BY_ELIM_ARG = "Lean.Parser.Tactic.SolveByElim.arg";
    K_SOLVE_BY_ELIM_ARGS = "Lean.Parser.Tactic.SolveByElim.args";
    K_SOLVE_BY_ELIM_USING = "Lean.Parser.Tactic.SolveByElim.using_";
    K_SOLVE_BY_ELIM = "Lean.Parser.Tactic.solveByElim";
    K_APPLY_ASSUMPTION = "Lean.Parser.Tactic.applyAssumption";
    K_APPLY_RULES = "Lean.Parser.Tactic.applyRules";
    K_CLEAR_VALUE_HYP = "Lean.Parser.Tactic.clearValueHyp";
    K_CLEAR_VALUE_ARG = "Lean.Parser.Tactic.clearValueArg";
    K_RW_RULE = "Lean.Parser.Tactic.rwRule";
    K_RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq";
    K_REWRITE_SEQ = "Lean.Parser.Tactic.rewriteSeq";
    K_RW_SEQ = "Lean.Parser.Tactic.rwSeq";
    K_RWA = "Lean.Parser.Tactic.rwa";
    K_RWA_AT = "Lean.Parser.Tactic.rwaAt";
    K_RWA_AT_LEGACY_LOCATION = "Lean.Parser.Tactic.rwaAtLegacyLocation";
    K_REWRITES_Q = "Lean.Parser.Tactic.rewrites?";
    K_REWRITES_FORBIDDEN = "Lean.Parser.Tactic.rewrites_forbidden";
    K_INJECTION = "Lean.Parser.Tactic.injection";
    K_DELTA = "Lean.Parser.Tactic.delta";
    K_UNFOLD = "Lean.Parser.Tactic.unfold";
    K_HAVE = "Lean.Parser.Tactic.tacticHave__";
    K_LET = "Lean.Parser.Tactic.tacticLet__";
    K_HAVE_PRIME = "Lean.Parser.Tactic.tacticHave'";
    K_LET_PRIME = "Lean.Parser.Tactic.tacticLet'__";
    K_REPLACE = "Lean.Parser.Tactic.replace";
    K_HAVE_I = "Lean.Parser.Tactic.tacticHaveI__";
    K_LET_I = "Lean.Parser.Tactic.tacticLetI__";
    K_SUFFICES = "Lean.Parser.Tactic.tacticSuffices_";
    K_LETREC = "Lean.Parser.Tactic.letrec";
    K_GENERALIZE_ARG = "Lean.Parser.Tactic.generalizeArg";
    K_GENERALIZE = "Lean.Parser.Tactic.generalize";
    K_CASE = "Lean.Parser.Tactic.case";
    K_CASE_PRIME = "Lean.Parser.Tactic.case'";
    K_ELIM_TARGET = "Lean.Parser.Tactic.elimTarget";
    K_INDUCTION_ALT_LHS = "Lean.Parser.Tactic.inductionAltLHS";
    K_INDUCTION_ALT = "Lean.Parser.Tactic.inductionAlt";
    K_INDUCTION_ALTS = "Lean.Parser.Tactic.inductionAlts";
    K_INDUCTION = "Lean.Parser.Tactic.induction";
    K_CASES = "Lean.Parser.Tactic.cases";
    K_FUN_INDUCTION = "Lean.Parser.Tactic.funInduction";
    K_FUN_CASES = "Lean.Parser.Tactic.funCases";
    K_CHANGE = "Lean.Parser.Tactic.change";
    K_SHOW = "Lean.Parser.Tactic.show";
    K_SPLIT = "Lean.Parser.Tactic.split";
    K_LET_TO_HAVE = "Lean.Parser.Tactic.letToHave";
    K_EXISTS = "Lean.Parser.Tactic.tacticExists_,,";
    K_NOMATCH = "Lean.Parser.Tactic.tacticNomatch_,,";
    K_TAC_IF_THEN_ELSE = "Lean.Parser.Tactic.tacIfThenElse";
    K_TAC_DEP_IF_THEN_ELSE = "Lean.Parser.Tactic.tacDepIfThenElse";
    K_DECIDE = "Lean.Parser.Tactic.decide";
    K_NATIVE_DECIDE = "Lean.Parser.Tactic.nativeDecide";
    K_OMEGA = "Lean.Parser.Tactic.omega";
    K_ASSUMPTION_MOD_CAST = "Lean.Parser.Tactic.tacticAssumption_mod_cast_";
    K_BV_TYPES = "Lean.Parser.Tactic.bvTypes";
    K_BV_CHECK = "Lean.Parser.Tactic.bvCheck";
    K_BV_DECIDE = "Lean.Parser.Tactic.bvDecide";
    K_BV_TRACE = "Lean.Parser.Tactic.bvTrace";
    K_BV_NORMALIZE = "Lean.Parser.Tactic.bvNormalize";
    K_EPR = "Lean.Parser.Tactic.epr";
    K_NORM_CAST0 = "Lean.Parser.Tactic.normCast0";
    K_NORM_CAST = "Lean.Parser.Tactic.tacticNorm_cast__";
    K_AC_NF0 = "Lean.Parser.Tactic.acNf0";
    K_AC_NF = "Lean.Parser.Tactic.tacticAc_nf_";
    K_SYMM = "Lean.Parser.Tactic.symm";
    K_CBV = "Lean.Parser.Tactic.cbv";
    K_IMPOSSIBLE = "Lean.Parser.Tactic.impossible";
    K_EXACT_Q = "Lean.Parser.Tactic.exact?";
    K_APPLY_Q = "Lean.Parser.Tactic.apply?";
    K_EXTRACT_LETS = "Lean.Parser.Tactic.extractLets";
    K_LIFT_LETS = "Lean.Parser.Tactic.liftLets";
    K_BY_Q = "Lean.Parser.Tactic.by?";
    K_ANONYMOUS_HYP = "term‹_›";
    K_CBV_EVAL = "Lean.Parser.Attr.cbv_eval";
    K_NORM_CAST_ATTR = "Lean.Parser.Attr.norm_cast";
    K_NORM_CAST_LABEL = "Lean.Parser.Attr.normCastLabel";
    K_OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq";
    K_LOCATION = "Lean.Parser.Tactic.location";
    K_DISCHARGER = "Lean.Parser.Tactic.discharger";
    K_LET_CONFIG = "Lean.Parser.Term.letConfig";
    K_LET_DECL = "Lean.Parser.Term.letDecl";
    K_LET_REC_DECLS = "Lean.Parser.Term.letRecDecls";
    K_SUFFICES_DECL = "Lean.Parser.Term.sufficesDecl";
    K_FROM_TERM = "Lean.Parser.Term.fromTerm";
    K_BY_TACTIC_PRIME = "Lean.Parser.Term.byTactic'";
    K_HOLE = "Lean.Parser.Term.hole";
    K_BINDER_IDENT = "Lean.binderIdent";
    K_HYGIENE_INFO = "hygieneInfo";
    K_IDENT = "ident";
    K_NUM = "num";
    K_STR = "str";
    K_GROUP = "group";
}

/// An optional `[`, its arguments and separators, and `]`.
type BracketedArgs = (Option<Syntax>, Option<Vec<Syntax>>, Option<Syntax>);

/// The plain pseudo-application layout.
fn pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    l::pseudo_application(terms, l::PseudoApplicationFormat::default())
}

/// The pseudo-application layout with `parenthesize := true`.
fn parenthesized_pseudo_app(terms: &[TaggedDoc]) -> TaggedDoc {
    let format = l::PseudoApplicationFormat {
        parenthesize: true,
        ..Default::default()
    };
    l::pseudo_application(terms, format)
}

/// `tk t`: a keyword applied to the syntax at argument 1.
fn keyword_applied(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let t = fmt(m, arg(stx, 1))?;
    Ok(pseudo_app(&[tk, t]))
}

/// `tk args*`: a keyword applied to the formatted array at argument 1, `parenthesize`d or not.
fn keyword_applied_to_array(m: &mut FmtM<'_>, stx: &Syntax, parenthesize: bool) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let args = fmt_array(m, &args(&arg(stx, 1)))?;
    let mut terms = vec![tk];
    terms.extend(args);
    Ok(if parenthesize {
        parenthesized_pseudo_app(&terms)
    } else {
        pseudo_app(&terms)
    })
}

/// `tk $[$x?:k]?`: a keyword applied to the optional syntax at argument 1, of kind `k`.
fn keyword_applied_to_opt(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    let x = opt_of(stx, 1, Some(k))?;
    let tk = fmt(m, arg(stx, 0))?;
    let x = fmt_opt(m, x)?;
    Ok(pseudo_app(&[tk, x]))
}

/// `tk $cfg:optConfig`: the keyword applied to the configuration's items.
fn keyword_with_config_items(m: &mut FmtM<'_>, tk: Syntax, cfg: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let cfg = fmt_array(m, &tactic_opt_config_items(cfg)?)?;
    let mut terms = vec![tk];
    terms.extend(cfg);
    Ok(pseudo_app(&terms))
}

/// `tk $cfg:optConfig`, `cfg` at argument 1.
fn keyword_with_config(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    keyword_with_config_items(m, arg(stx, 0), &cfg)
}

/// `tk $tac:tacticSeq`: a keyword-prefixed sequence, `tac` at argument 1.
fn keyword_prefixed_tactic_seq(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tac = arg_of(stx, 1, K_TACTIC_SEQ.get())?;
    let tk = fmt(m, arg(stx, 0))?;
    let tac = fmt(m, tac)?;
    Ok(l::keyword_prefixed_seq(
        tk,
        tac,
        l::KeywordPrefixedSeqFormat::NonSticky,
    ))
}

/// `tk tac`: the keyword-prefixed sequence, or the keyword and the sequence on lines of their own
/// when the sequence is dedented.
fn pseudo_dedented_seq(m: &mut FmtM<'_>, tk: Syntax, tac: Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let tac = fmt(m, tac)?;
    let indented_variant = l::keyword_prefixed_seq(
        tk.clone(),
        tac.clone(),
        l::KeywordPrefixedSeqFormat::NonSticky,
    );
    let dedented_variant = l::lines(&[tk, tac]);
    Ok(p::pseudo_dedented(indented_variant, dedented_variant))
}

/// `tk $[$loc:location]?`, `loc` at argument 1.
fn keyword_with_location(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let loc = opt_of(stx, 1, Some(K_LOCATION.get()))?;
    let tk = fmt(m, arg(stx, 0))?;
    fmt_with_location_suffix(m, tk, loc)
}

/// `$[[%$lbTk? $args?,* ]%$rbTk?]?` at argument `i` of `stx`, a group of three.
fn bracketed_args_group(stx: &Syntax, i: usize) -> R<BracketedArgs> {
    Ok(match opt_group(stx, i, 3)? {
        Some(g) => (Some(arg(&g, 0)), Some(args(&arg(&g, 1))), Some(arg(&g, 2))),
        None => (None, None, None),
    })
}

/// `$[[%$lbTk? $args?,* ]%$rbTk?]?` at argument `i` of `stx`, a node of kind `k`.
fn bracketed_args_node(stx: &Syntax, i: usize, k: &Name) -> R<BracketedArgs> {
    Ok(match opt_of(stx, i, Some(k))? {
        Some(n) => (Some(arg(&n, 0)), Some(args(&arg(&n, 1))), Some(arg(&n, 2))),
        None => (None, None, None),
    })
}

/// `$[tk? $x?]?` at argument `i` of `stx`: a group of two.
fn opt_pair(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Option<Syntax>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), Some(arg(&g, 1))),
        None => (None, None),
    })
}

/// `$[tk? $xs?,*]?` (or `$xs?*`) at argument `i` of `stx`: the keyword, and the elements (with
/// their separators), empty when absent.
fn opt_keyword_and_array(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Vec<Syntax>)> {
    Ok(match opt_group(stx, i, 2)? {
        Some(g) => (Some(arg(&g, 0)), args(&arg(&g, 1))),
        None => (None, Vec::new()),
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.posConfigItem",
    decl = "Lean.Fmt.fmtTacticPosConfigItem",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:19"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticPosConfigItem", boxed)]
pub fn fmt_tactic_pos_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_POS_CONFIG_ITEM.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let plus_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        Ok(l::atomic(&[plus_tk, id]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.negConfigItem",
    decl = "Lean.Fmt.fmtTacticNegConfigItem",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:27"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticNegConfigItem", boxed)]
pub fn fmt_tactic_neg_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NEG_CONFIG_ITEM.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        let minus_tk = fmt(m, arg(&stx, 0))?;
        let id = fmt(m, id)?;
        Ok(l::atomic(&[minus_tk, id]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.valConfigItem",
    decl = "Lean.Fmt.fmtTacticValConfigItem",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:35"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticValConfigItem", boxed)]
pub fn fmt_tactic_val_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_VAL_CONFIG_ITEM.get()))?;
        let id = arg_of(&stx, 1, K_IDENT.get())?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            id,
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.config",
    decl = "Lean.Fmt.fmtTacticConfig",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:41"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticConfig", boxed)]
pub fn fmt_tactic_config(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG.get()))?;
        fmt_named_argument_term(
            m,
            arg(&stx, 0),
            arg(&stx, 1),
            arg(&stx, 2),
            arg(&stx, 3),
            arg(&stx, 4),
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.discharger",
    decl = "Lean.Fmt.fmtTacticDischarger",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:47"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticDischarger", boxed)]
pub fn fmt_tactic_discharger(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let lb_tk = p::get_stx_arg_bang(&stx, 0)?;
        let kw_node = p::get_stx_arg_bang(&stx, 1)?;
        let kw_tk = p::get_stx_arg_bang(&p::get_stx_arg_bang(&kw_node, 0)?, 0)?;
        let colon_eq_tk = p::get_stx_arg_bang(&stx, 2)?;
        let body = p::get_stx_arg_bang(&stx, 3)?;
        let rb_tk = p::get_stx_arg_bang(&stx, 4)?;
        fmt_named_argument_term(m, lb_tk, kw_tk, colon_eq_tk, body, rb_tk)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.configItem",
    decl = "Lean.Fmt.fmtTacticConfigItem",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:57"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticConfigItem", boxed)]
pub fn fmt_tactic_config_item(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONFIG_ITEM.get()))?;
        let item = arg(&stx, 0);
        check(
            is_of_kind(&item, K_POS_CONFIG_ITEM.get())
                || is_of_kind(&item, K_NEG_CONFIG_ITEM.get())
                || is_of_kind(&item, K_VAL_CONFIG_ITEM.get()),
        )?;
        fmt(m, item)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.location",
    decl = "Lean.Fmt.fmtLocation",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:64"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLocation", boxed)]
pub fn fmt_location(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let at_tk = p::get_stx_arg_bang(&stx, 0)?;
        let rest = p::get_stx_arg_bang(&stx, 1)?;
        if is_of_kind(&rest, K_LOCATION_WILDCARD.get()) {
            let at_tk = fmt(m, at_tk)?;
            let rest = fmt(m, rest)?;
            Ok(p::with_position(parenthesized_pseudo_app(&[at_tk, rest])))
        } else if is_of_kind(&rest, K_LOCATION_HYP.get()) {
            let at_tk = fmt(m, at_tk)?;
            let targets = fmt_array(m, &args(&p::get_stx_arg_bang(&rest, 0)?))?;
            let mut terms = vec![at_tk];
            terms.extend(targets);
            Ok(p::with_position(parenthesized_pseudo_app(&terms)))
        } else {
            Err(partial_formatter())
        }
    })
}

/// `fmtWithLocationSuffix`
pub fn fmt_with_location_suffix(
    m: &mut FmtM<'_>,
    lhs: TaggedDoc,
    suffix: Option<Syntax>,
) -> R<TaggedDoc> {
    let suffix = fmt_opt(m, suffix)?;
    Ok(l::pseudo_application(
        &[lhs, suffix],
        l::PseudoApplicationFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.withAnnotateState",
    decl = "Lean.Fmt.fmtWithAnnotateState",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:87"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithAnnotateState", boxed)]
pub fn fmt_with_annotate_state(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let with_annotate_state_tk = p::get_stx_arg_bang(&stx, 0)?;
        let raw_stx = p::get_stx_arg_bang(&stx, 1)?;
        let tactic = p::get_stx_arg_bang(&stx, 2)?;
        let with_annotate_state_tk = fmt(m, with_annotate_state_tk)?;
        let raw_stx = fmt(m, raw_stx)?;
        let tactic = fmt(m, tactic)?;
        Ok(pseudo_app(&[with_annotate_state_tk, raw_stx, tactic]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.intro",
    decl = "Lean.Fmt.fmtIntro",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:97"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIntro", boxed)]
pub fn fmt_intro(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INTRO.get()))?;
        keyword_applied_to_array(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.intros",
    decl = "Lean.Fmt.fmtIntros",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:105"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtIntros", boxed)]
pub fn fmt_intros(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INTROS.get()))?;
        keyword_applied_to_array(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.revert",
    decl = "Lean.Fmt.fmtRevert",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:113"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRevert", boxed)]
pub fn fmt_revert(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REVERT.get()))?;
        keyword_applied_to_array(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.clear",
    decl = "Lean.Fmt.fmtTacticClear",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:121"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticClear", boxed)]
pub fn fmt_tactic_clear(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLEAR.get()))?;
        let clear_tk = p::get_stx_arg_bang(&stx, 0)?;
        let clear_tk = fmt(m, clear_tk)?;
        let args = fmt_array(m, &args(&arg(&stx, 1)))?;
        let mut terms = vec![clear_tk];
        terms.extend(args);
        Ok(parenthesized_pseudo_app(&terms))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.clearValue",
    decl = "Lean.Fmt.fmtClearValue",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:129"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClearValue", boxed)]
pub fn fmt_clear_value(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLEAR_VALUE.get()))?;
        keyword_applied_to_array(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.subst",
    decl = "Lean.Fmt.fmtTacticSubst",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:137"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticSubst", boxed)]
pub fn fmt_tactic_subst(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SUBST.get()))?;
        keyword_applied_to_array(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.apply",
    decl = "Lean.Fmt.fmtApply",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:145"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtApply", boxed)]
pub fn fmt_apply(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APPLY.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.exact",
    decl = "Lean.Fmt.fmtExact",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:153"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExact", boxed)]
pub fn fmt_exact(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXACT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.refine",
    decl = "Lean.Fmt.fmtRefine",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:161"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRefine", boxed)]
pub fn fmt_refine(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REFINE.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.refine'",
    decl = "Lean.Fmt.fmtRefine'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:169"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRefine'", boxed)]
pub fn fmt_refine_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REFINE_PRIME.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.constructor",
    decl = "Lean.Fmt.fmtConstructor",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:177"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConstructor", boxed)]
pub fn fmt_constructor(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONSTRUCTOR.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.constructorBang",
    decl = "Lean.Fmt.fmtConstructorBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:185"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtConstructorBang", boxed)]
pub fn fmt_constructor_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONSTRUCTOR_BANG.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.traceMessage",
    decl = "Lean.Fmt.fmtTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:193"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTrace", boxed)]
pub fn fmt_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRACE_MESSAGE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_STR.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rotateLeft",
    decl = "Lean.Fmt.fmtRotateLeft",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:201"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRotateLeft", boxed)]
pub fn fmt_rotate_left(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ROTATE_LEFT.get()))?;
        keyword_applied_to_opt(m, &stx, K_NUM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rotateRight",
    decl = "Lean.Fmt.fmtRotateRight",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:209"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRotateRight", boxed)]
pub fn fmt_rotate_right(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ROTATE_RIGHT.get()))?;
        keyword_applied_to_opt(m, &stx, K_NUM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.fail",
    decl = "Lean.Fmt.fmtFail",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:217"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFail", boxed)]
pub fn fmt_fail(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FAIL.get()))?;
        keyword_applied_to_opt(m, &stx, K_STR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.injections",
    decl = "Lean.Fmt.fmtInjections",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:225"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInjections", boxed)]
pub fn fmt_injections(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INJECTIONS.get()))?;
        keyword_applied_to_array(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticRefine_lift_",
    decl = "Lean.Fmt.fmtRefineLift",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:233"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRefineLift", boxed)]
pub fn fmt_refine_lift(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REFINE_LIFT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticRefine_lift'_",
    decl = "Lean.Fmt.fmtRefineLift'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:241"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRefineLift'", boxed)]
pub fn fmt_refine_lift_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REFINE_LIFT_PRIME.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.renameI",
    decl = "Lean.Fmt.fmtRenameI",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:249"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRenameI", boxed)]
pub fn fmt_rename_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RENAME_I.get()))?;
        keyword_applied_to_array(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.dbgTrace",
    decl = "Lean.Fmt.fmtTacticDbgTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:257"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticDbgTrace", boxed)]
pub fn fmt_tactic_dbg_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DBG_TRACE.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_STR.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.sleep",
    decl = "Lean.Fmt.fmtSleep",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:265"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSleep", boxed)]
pub fn fmt_sleep(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SLEEP.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_NUM.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.congr",
    decl = "Lean.Fmt.fmtCongr",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:273"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCongr", boxed)]
pub fn fmt_congr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CONGR.get()))?;
        keyword_applied_to_opt(m, &stx, K_NUM.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.specialize",
    decl = "Lean.Fmt.fmtSpecialize",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:281"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSpecialize", boxed)]
pub fn fmt_specialize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SPECIALIZE.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.normCastAddElim",
    decl = "Lean.Fmt.fmtNormCastAddElim",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:289"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNormCastAddElim", boxed)]
pub fn fmt_norm_cast_add_elim(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NORM_CAST_ADD_ELIM.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_IDENT.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.showTermElab",
    decl = "Lean.Fmt.fmtShowTermElab",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:297"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShowTermElab", boxed)]
pub fn fmt_show_term_elab(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_TERM_ELAB.get()))?;
        fmt_app_like(m, &[arg(&stx, 0), arg(&stx, 1)])
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.as_aux_lemma",
    decl = "Lean.Fmt.fmtAsAuxLemma",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:302"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAsAuxLemma", boxed)]
pub fn fmt_as_aux_lemma(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_AS_AUX_LEMMA.get()))?;
        let tac = arg_of(&stx, 2, K_TACTIC_SEQ.get())?;
        let as_aux_lemma_tk = fmt(m, arg(&stx, 0))?;
        let arrow_tk = fmt(m, arg(&stx, 1))?;
        let tac = fmt(m, tac)?;
        Ok(l::assignment_declaration(
            as_aux_lemma_tk,
            arrow_tk,
            tac,
            false,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rename",
    decl = "Lean.Fmt.fmtRename",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:311"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRename", boxed)]
pub fn fmt_rename(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RENAME.get()))?;
        let id = arg_of(&stx, 3, K_IDENT.get())?;
        let rename_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        let lhs = pseudo_app(&[rename_tk, t]);
        let arrow_tk = fmt(m, arg(&stx, 2))?;
        let id = fmt(m, id)?;
        Ok(l::assignment_declaration(lhs, arrow_tk, id, false))
    })
}

/// `fmtNextLike`
pub fn fmt_next_like(
    m: &mut FmtM<'_>,
    next_tk: Syntax,
    args: &[Syntax],
    arrow_tk: Syntax,
    tac: Syntax,
) -> R<TaggedDoc> {
    let next_tk = fmt(m, next_tk)?;
    let args = fmt_array(m, args)?;
    let mut terms = vec![next_tk];
    terms.extend(args);
    let lhs = l::pseudo_application(&terms, l::PseudoApplicationFormat::default());
    let arrow_tk = fmt(m, arrow_tk)?;
    let tac = fmt(m, tac)?;
    Ok(l::assignment_declaration(lhs, arrow_tk, tac, false))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticNext_=>_",
    decl = "Lean.Fmt.fmtNext",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:332"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNext", boxed)]
pub fn fmt_next(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NEXT.get()))?;
        let tac = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        fmt_next_like(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), tac)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.allGoals",
    decl = "Lean.Fmt.fmtAllGoals",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:338"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAllGoals", boxed)]
pub fn fmt_all_goals(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ALL_GOALS.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.anyGoals",
    decl = "Lean.Fmt.fmtAnyGoals",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:346"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAnyGoals", boxed)]
pub fn fmt_any_goals(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ANY_GOALS.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.focus",
    decl = "Lean.Fmt.fmtFocus",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:354"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFocus", boxed)]
pub fn fmt_focus(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FOCUS.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.failIfSuccess",
    decl = "Lean.Fmt.fmtFailIfSuccess",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:362"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFailIfSuccess", boxed)]
pub fn fmt_fail_if_success(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FAIL_IF_SUCCESS.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.withReducible",
    decl = "Lean.Fmt.fmtWithReducible",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:370"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithReducible", boxed)]
pub fn fmt_with_reducible(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_REDUCIBLE.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.withReducibleAndInstances",
    decl = "Lean.Fmt.fmtWithReducibleAndInstances",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:378"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithReducibleAndInstances", boxed)]
pub fn fmt_with_reducible_and_instances(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_REDUCIBLE_AND_INSTANCES.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.withImplicit",
    decl = "Lean.Fmt.fmtWithImplicit",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:386"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithImplicit", boxed)]
pub fn fmt_with_implicit(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_IMPLICIT.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.withUnfoldingAll",
    decl = "Lean.Fmt.fmtWithUnfoldingAll",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:394"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithUnfoldingAll", boxed)]
pub fn fmt_with_unfolding_all(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_UNFOLDING_ALL.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.withUnfoldingNone",
    decl = "Lean.Fmt.fmtWithUnfoldingNone",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:402"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWithUnfoldingNone", boxed)]
pub fn fmt_with_unfolding_none(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_WITH_UNFOLDING_NONE.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticTry_",
    decl = "Lean.Fmt.fmtTry",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:410"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTry", boxed)]
pub fn fmt_try(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_TRY.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticRepeat_",
    decl = "Lean.Fmt.fmtRepeat",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:418"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRepeat", boxed)]
pub fn fmt_repeat(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPEAT.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.repeat'",
    decl = "Lean.Fmt.fmtRepeat'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:426"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRepeat'", boxed)]
pub fn fmt_repeat_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPEAT_PRIME.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.repeat1'",
    decl = "Lean.Fmt.fmtRepeat1'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:434"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRepeat1'", boxed)]
pub fn fmt_repeat1_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPEAT1_PRIME.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.runTac",
    decl = "Lean.Fmt.fmtRunTac",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:442"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRunTac", boxed)]
pub fn fmt_run_tac(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RUN_TAC.get()))?;
        let run_tac_tk = fmt(m, arg(&stx, 0))?;
        let d = fmt(m, arg(&stx, 1))?;
        Ok(l::keyword_prefixed_seq(
            run_tac_tk,
            d,
            l::KeywordPrefixedSeqFormat::NonSticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.showTerm",
    decl = "Lean.Fmt.fmtShowTerm",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:450"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtShowTerm", boxed)]
pub fn fmt_show_term(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW_TERM.get()))?;
        keyword_prefixed_tactic_seq(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.classical",
    decl = "Lean.Fmt.fmtClassical",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:458"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClassical", boxed)]
pub fn fmt_classical(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLASSICAL.get()))?;
        let tac = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        pseudo_dedented_seq(m, arg(&stx, 0), tac)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticStop_",
    decl = "Lean.Fmt.fmtStop",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:468"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtStop", boxed)]
pub fn fmt_stop(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_STOP.get()))?;
        let group = arg_of(&stx, 1, K_GROUP.get())?;
        let tac = arg_of(&group, 0, K_TACTIC_SEQ.get())?;
        pseudo_dedented_seq(m, arg(&stx, 0), tac)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticUnhygienic_",
    decl = "Lean.Fmt.fmtUnhygienic",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:478"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnhygienic", boxed)]
pub fn fmt_unhygienic(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNHYGIENIC.get()))?;
        let tac = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        pseudo_dedented_seq(m, arg(&stx, 0), tac)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.first",
    decl = "Lean.Fmt.fmtFirst",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:488"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFirst", boxed)]
pub fn fmt_first(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FIRST.get()))?;
        let (mut bar_tks, mut tactic_seqs) = (Vec::new(), Vec::new());
        for alt in args(&arg(&stx, 1)) {
            check(is_of_kind(&alt, K_GROUP.get()))?;
            bar_tks.push(arg(&alt, 0));
            tactic_seqs.push(arg_of(&alt, 1, K_TACTIC_SEQ.get())?);
        }
        fmt_alts_tactic(m, arg(&stx, 0), &bar_tks, &tactic_seqs)
    })
}

#[lean_obj::builtin_infix_fmt(
    "Lean.Parser.Tactic.tactic_<;>_",
    decl = "Lean.Fmt.fmtSeqFocus",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:494"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSeqFocus", module = "Lean.Fmt.Formatters.Init.Tactics")]
pub fn fmt_seq_focus() -> InfixOperation {
    infix_operation(false, Some((1, 0, 2)))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.paren",
    decl = "Lean.Fmt.fmtTacticParen",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:500"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticParen", boxed)]
pub fn fmt_tactic_paren(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PAREN.get()))?;
        let tac = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let tac = fmt(m, tac)?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::parenthesized_seq(lb_tk, tac, rb_tk))
    })
}

/// `fmtSimpAttrLike`
pub fn fmt_simp_attr_like(
    m: &mut FmtM<'_>,
    tk: Syntax,
    dir: Option<Syntax>,
    rev_tk: Option<Syntax>,
    prio: Option<Syntax>,
) -> R<TaggedDoc> {
    let tk = fmt(m, tk)?;
    let dir = fmt_opt(m, dir)?;
    let rev_tk = fmt_opt(m, rev_tk)?;
    let prio = fmt_opt(m, prio)?;
    let prio = l::prefix_operator(
        dir,
        l::prefix_operator(rev_tk, prio, l::PrefixOperatorFormat::WithSpacing),
        l::PrefixOperatorFormat::WithSpacing,
    );
    Ok(pseudo_app(&[tk, prio]))
}

/// `tk $[$dir?]? $[←%$revTk?]? $[$prio?:prio]?`, the attribute of kind `k`.
fn simp_attr(m: &mut FmtM<'_>, stx: &Syntax, k: &Name) -> R<TaggedDoc> {
    check(is_of_kind(stx, k))?;
    let dir = opt_of(stx, 1, None)?;
    let rev_tk = opt_of(stx, 2, None)?;
    let prio = opt_of(stx, 3, None)?;
    fmt_simp_attr_like(m, arg(stx, 0), dir, rev_tk, prio)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.simp",
    decl = "Lean.Fmt.fmtSimpAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:518"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAttr", boxed)]
pub fn fmt_simp_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simp_attr(m, &stx, K_SIMP_ATTR.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.wf_preprocess",
    decl = "Lean.Fmt.fmtWfPreprocessAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:524"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtWfPreprocessAttr", boxed)]
pub fn fmt_wf_preprocess_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| simp_attr(m, &stx, K_WF_PREPROCESS_ATTR.get()))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.method_specs_simp",
    decl = "Lean.Fmt.fmtMethodSpecsSimpAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:530"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtMethodSpecsSimpAttr", boxed)]
pub fn fmt_method_specs_simp_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        simp_attr(m, &stx, K_METHOD_SPECS_SIMP_ATTR.get())
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpLemma",
    decl = "Lean.Fmt.fmtSimpLemma",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:536"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpLemma", boxed)]
pub fn fmt_simp_lemma(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_LEMMA.get()))?;
        let dir = opt_of(&stx, 0, None)?;
        let rev_tk = opt_of(&stx, 1, None)?;
        let dir = fmt_opt(m, dir)?;
        let rev_tk = fmt_opt(m, rev_tk)?;
        let e = fmt(m, arg(&stx, 2))?;
        Ok(l::prefix_operator(
            dir,
            l::prefix_operator(rev_tk, e, l::PrefixOperatorFormat::WithSpacing),
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

/// `-%$minusTk $e:term`: a prefix operator, unspaced before an atomic operand.
fn erase(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let minus_tk = fmt(m, arg(stx, 0))?;
    let e = fmt(m, arg(stx, 1))?;
    Ok(l::prefix_operator(
        minus_tk,
        e,
        l::PrefixOperatorFormat::WithoutSpacingIfAtomic,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpErase",
    decl = "Lean.Fmt.fmtSimpErase",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:545"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpErase", boxed)]
pub fn fmt_simp_erase(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ERASE.get()))?;
        erase(m, &stx)
    })
}

/// `fmtSimpaLike`: `args` are the arguments and their `,` separators.
#[allow(clippy::too_many_arguments)]
pub fn fmt_simpa_like(
    m: &mut FmtM<'_>,
    lhs: TaggedDoc,
    cfg: Syntax,
    disch: Option<Syntax>,
    only: Option<Syntax>,
    lb_tk: Option<Syntax>,
    args: Option<Vec<Syntax>>,
    rb_tk: Option<Syntax>,
    using_tk: Option<Syntax>,
    using_terms: SepArray,
) -> R<TaggedDoc> {
    let cfg_items = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let disch = fmt_opt(m, disch)?;
    let mut terms = vec![lhs];
    terms.extend(cfg_items);
    terms.push(disch);
    let simpa_lhs = pseudo_app(&terms);
    let only_tk = fmt_opt(m, only)?;
    let lb_tk = fmt_opt(m, lb_tk)?;
    let args = fmt_sep_array(m, &args.unwrap_or_default())?;
    let rb_tk = fmt_opt(m, rb_tk)?;
    let using_tk = fmt_opt(m, using_tk)?;
    let args = l::keyword_prefixed_collection(
        only_tk,
        lb_tk,
        ",",
        args,
        rb_tk,
        l::ArrayLitFormat::default(),
    );
    let using = l::keyword_prefixed_sep_fill(
        using_tk,
        ",",
        using_terms,
        l::KeywordPrefixedSepFillFormat::Sticky,
    );
    Ok(l::blocks(
        &[simpa_lhs.into(), args.into(), using.into()],
        l::BlocksFormat::default(),
    ))
}

/// `tk $cfg:optConfig $[$disch:discharger]? $[only%$only?]? $[[%$lbTk? $args?,* ]%$rbTk?]?`,
/// followed by `$[$loc?:location]?` when `with_location`.
fn simp_like(m: &mut FmtM<'_>, stx: &Syntax, with_location: bool) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let disch = opt_of(stx, 2, Some(K_DISCHARGER.get()))?;
    let only = opt_of(stx, 3, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_group(stx, 4)?;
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
    "Lean.Parser.Tactic.simp",
    decl = "Lean.Fmt.fmtSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:571"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimp", boxed)]
pub fn fmt_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAll",
    decl = "Lean.Fmt.fmtSimpAll",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:578"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAll", boxed)]
pub fn fmt_simp_all(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL.get()))?;
        simp_like(m, &stx, false)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.dsimp",
    decl = "Lean.Fmt.fmtDSimp",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:585"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimp", boxed)]
pub fn fmt_d_simp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP.get()))?;
        simp_like(m, &stx, true)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.pushCast",
    decl = "Lean.Fmt.fmtPushCast",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:592"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtPushCast", boxed)]
pub fn fmt_push_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_PUSH_CAST.get()))?;
        simp_like(m, &stx, true)
    })
}

/// `fmtWithSimpTraceArgsRest`
pub fn fmt_with_simp_trace_args_rest(
    m: &mut FmtM<'_>,
    lhs: &[Syntax],
    rest: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&rest, K_SIMP_TRACE_ARGS_REST.get()))?;
    let cfg = arg_of(&rest, 0, K_OPT_CONFIG.get())?;
    let disch = opt_of(&rest, 1, Some(K_DISCHARGER.get()))?;
    let only = opt_of(&rest, 2, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_node(&rest, 3, K_SIMP_ARGS.get())?;
    let loc = opt_of(&rest, 4, Some(K_LOCATION.get()))?;
    fmt_simp_like(m, lhs, cfg, disch, only, lb_tk, args_, rb_tk, loc)
}

/// `fmtWithSimpAllTraceArgsRest`
pub fn fmt_with_simp_all_trace_args_rest(
    m: &mut FmtM<'_>,
    lhs: &[Syntax],
    rest: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&rest, K_SIMP_ALL_TRACE_ARGS_REST.get()))?;
    let cfg = arg_of(&rest, 0, K_OPT_CONFIG.get())?;
    let disch = opt_of(&rest, 1, Some(K_DISCHARGER.get()))?;
    let only = opt_of(&rest, 2, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_node(&rest, 3, K_DSIMP_ARGS.get())?;
    fmt_simp_like(m, lhs, cfg, disch, only, lb_tk, args_, rb_tk, None)
}

/// `fmtWithDSimpTraceArgsRest`
pub fn fmt_with_d_simp_trace_args_rest(
    m: &mut FmtM<'_>,
    lhs: &[Syntax],
    rest: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&rest, K_DSIMP_TRACE_ARGS_REST.get()))?;
    let cfg = arg_of(&rest, 0, K_OPT_CONFIG.get())?;
    let only = opt_of(&rest, 1, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_node(&rest, 2, K_DSIMP_ARGS.get())?;
    let loc = opt_of(&rest, 3, Some(K_LOCATION.get()))?;
    fmt_simp_like(m, lhs, cfg, None, only, lb_tk, args_, rb_tk, loc)
}

/// `tk $[!%$bangTk?]? $rest:k`: the keyword and the `!` as the left-hand side, and the rest of
/// kind `k`.
fn trace_lhs_and_rest(stx: &Syntax, k: &Name) -> R<(Vec<Syntax>, Syntax)> {
    let bang_tk = opt_of(stx, 1, None)?;
    let rest = arg_of(stx, 2, k)?;
    let mut lhs = vec![arg(stx, 0)];
    lhs.extend(bang_tk);
    Ok((lhs, rest))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpTrace",
    decl = "Lean.Fmt.fmtSimpTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:626"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpTrace", boxed)]
pub fn fmt_simp_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_TRACE.get()))?;
        let (lhs, rest) = trace_lhs_and_rest(&stx, K_SIMP_TRACE_ARGS_REST.get())?;
        fmt_with_simp_trace_args_rest(m, &lhs, rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimp?!_",
    decl = "Lean.Fmt.fmtSimpTraceBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:632"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpTraceBang", boxed)]
pub fn fmt_simp_trace_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_TRACE_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMP_TRACE_ARGS_REST.get())?;
        fmt_with_simp_trace_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpAllTrace",
    decl = "Lean.Fmt.fmtSimpAllTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:637"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAllTrace", boxed)]
pub fn fmt_simp_all_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL_TRACE.get()))?;
        let (lhs, rest) = trace_lhs_and_rest(&stx, K_SIMP_ALL_TRACE_ARGS_REST.get())?;
        fmt_with_simp_all_trace_args_rest(m, &lhs, rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimp_all?!_",
    decl = "Lean.Fmt.fmtSimpAllTraceBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:643"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpAllTraceBang", boxed)]
pub fn fmt_simp_all_trace_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMP_ALL_TRACE_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMP_ALL_TRACE_ARGS_REST.get())?;
        fmt_with_simp_all_trace_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.dsimpTrace",
    decl = "Lean.Fmt.fmtDSimpTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:648"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimpTrace", boxed)]
pub fn fmt_d_simp_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP_TRACE.get()))?;
        let (lhs, rest) = trace_lhs_and_rest(&stx, K_DSIMP_TRACE_ARGS_REST.get())?;
        fmt_with_d_simp_trace_args_rest(m, &lhs, rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticDsimp?!_",
    decl = "Lean.Fmt.fmtDSimpTraceBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:654"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDSimpTraceBang", boxed)]
pub fn fmt_d_simp_trace_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DSIMP_TRACE_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_DSIMP_TRACE_ARGS_REST.get())?;
        fmt_with_d_simp_trace_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

/// `fmtWithSimpaArgsRest`
pub fn fmt_with_simpa_args_rest(m: &mut FmtM<'_>, lhs: &[Syntax], rest: Syntax) -> R<TaggedDoc> {
    check(is_of_kind(&rest, K_SIMPA_ARGS_REST.get()))?;
    let cfg = arg_of(&rest, 0, K_OPT_CONFIG.get())?;
    let disch = opt_of(&rest, 1, Some(K_DISCHARGER.get()))?;
    let only = opt_of(&rest, 2, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_node(&rest, 3, K_SIMP_ARGS.get())?;
    let (using_tk, using_arg) = opt_pair(&rest, 4)?;
    let using_arg = fmt_opt(m, using_arg)?;
    let lhs = fmt_array(m, lhs)?;
    let lhs = l::spaced_atomic(&lhs);
    fmt_simpa_like(
        m,
        lhs,
        cfg,
        disch,
        only,
        lb_tk,
        args_,
        rb_tk,
        using_tk,
        SepArray::new(vec![using_arg]),
    )
}

/// `fmtWithSimpaUsingBangArgsRest`
pub fn fmt_with_simpa_using_bang_args_rest(
    m: &mut FmtM<'_>,
    lhs: &[Syntax],
    rest: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&rest, K_SIMPA_USING_BANG_ARGS_REST.get()))?;
    let cfg = arg_of(&rest, 0, K_OPT_CONFIG.get())?;
    let disch = opt_of(&rest, 1, Some(K_DISCHARGER.get()))?;
    let only = opt_of(&rest, 2, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_node(&rest, 3, K_SIMP_ARGS.get())?;
    let lhs = fmt_array(m, lhs)?;
    let using_arg = fmt(m, arg(&rest, 5))?;
    let lhs = l::spaced_atomic(&lhs);
    fmt_simpa_like(
        m,
        lhs,
        cfg,
        disch,
        only,
        lb_tk,
        args_,
        rb_tk,
        Some(arg(&rest, 4)),
        SepArray::new(vec![using_arg]),
    )
}

/// `simpa%$simpaTk $[?%$questionTk?]? $[!%$bangTk?]? $rest:k`: the keyword, `?` and `!` as the
/// left-hand side, and the rest of kind `k`.
fn simpa_lhs_and_rest(stx: &Syntax, k: &Name) -> R<(Vec<Syntax>, Syntax)> {
    let question_tk = opt_of(stx, 1, None)?;
    let bang_tk = opt_of(stx, 2, None)?;
    let rest = arg_of(stx, 3, k)?;
    let mut lhs = vec![arg(stx, 0)];
    lhs.extend(question_tk);
    lhs.extend(bang_tk);
    Ok((lhs, rest))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpa",
    decl = "Lean.Fmt.fmtSimpa",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:684"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpa", boxed)]
pub fn fmt_simpa(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA.get()))?;
        let (lhs, rest) = simpa_lhs_and_rest(&stx, K_SIMPA_ARGS_REST.get())?;
        fmt_with_simpa_args_rest(m, &lhs, rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.simpaUsingBang",
    decl = "Lean.Fmt.fmtSimpaUsingBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:690"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaUsingBang", boxed)]
pub fn fmt_simpa_using_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_USING_BANG.get()))?;
        let (lhs, rest) = simpa_lhs_and_rest(&stx, K_SIMPA_USING_BANG_ARGS_REST.get())?;
        fmt_with_simpa_using_bang_args_rest(m, &lhs, rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimpa!_",
    decl = "Lean.Fmt.fmtSimpaBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:696"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaBang", boxed)]
pub fn fmt_simpa_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMPA_ARGS_REST.get())?;
        fmt_with_simpa_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimpa?_",
    decl = "Lean.Fmt.fmtSimpaQuestion",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:701"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaQuestion", boxed)]
pub fn fmt_simpa_question(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_QUESTION.get()))?;
        let rest = arg_of(&stx, 1, K_SIMPA_ARGS_REST.get())?;
        fmt_with_simpa_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimpa?!_",
    decl = "Lean.Fmt.fmtSimpaQuestionBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:706"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaQuestionBang", boxed)]
pub fn fmt_simpa_question_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_QUESTION_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMPA_ARGS_REST.get())?;
        fmt_with_simpa_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimpa!__1",
    decl = "Lean.Fmt.fmtSimpaBangUsingBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:711"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaBangUsingBang", boxed)]
pub fn fmt_simpa_bang_using_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_BANG_USING_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMPA_USING_BANG_ARGS_REST.get())?;
        fmt_with_simpa_using_bang_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimpa?__1",
    decl = "Lean.Fmt.fmtSimpaQuestionUsingBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:716"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaQuestionUsingBang", boxed)]
pub fn fmt_simpa_question_using_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_QUESTION_USING_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMPA_USING_BANG_ARGS_REST.get())?;
        fmt_with_simpa_using_bang_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSimpa?!__1",
    decl = "Lean.Fmt.fmtSimpaQuestionBangUsingBang",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:721"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSimpaQuestionBangUsingBang", boxed)]
pub fn fmt_simpa_question_bang_using_bang(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SIMPA_QUESTION_BANG_USING_BANG.get()))?;
        let rest = arg_of(&stx, 1, K_SIMPA_USING_BANG_ARGS_REST.get())?;
        fmt_with_simpa_using_bang_args_rest(m, &[arg(&stx, 0)], rest)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.SolveByElim.erase",
    decl = "Lean.Fmt.fmtSolveByElimErase",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:729"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSolveByElimErase", boxed)]
pub fn fmt_solve_by_elim_erase(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SOLVE_BY_ELIM_ERASE.get()))?;
        erase(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.SolveByElim.arg",
    decl = "Lean.Fmt.fmtSolveByElimArg",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:737"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSolveByElimArg", boxed)]
pub fn fmt_solve_by_elim_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SOLVE_BY_ELIM_ARG.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

/// `$[using%$usingTk? $ids?:ident,*]?` at argument `i` of `stx`, a `SolveByElim.using_` node: the
/// keyword, and the identifiers with their separators (empty when absent).
fn solve_by_elim_using(stx: &Syntax, i: usize) -> R<(Option<Syntax>, Vec<Syntax>)> {
    Ok(match opt_of(stx, i, Some(K_SOLVE_BY_ELIM_USING.get()))? {
        Some(n) => (Some(arg(&n, 0)), args(&arg(&n, 1))),
        None => (None, Vec::new()),
    })
}

/// `tk $cfg:optConfig $[only%$only?]? $[[%$lbTk? $args?:arg,* ]%$rbTk?]?
/// $[using%$usingTk? $ids?:ident,*]?`, `cfg` at argument 1: the keyword as the left-hand side.
fn apply_rules_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let only = opt_of(stx, 2, None)?;
    let (lb_tk, args_, rb_tk) = bracketed_args_node(stx, 3, K_SOLVE_BY_ELIM_ARGS.get())?;
    let (using_tk, ids) = solve_by_elim_using(stx, 4)?;
    let lhs = fmt(m, arg(stx, 0))?;
    let ids = fmt_tsep_array(m, &ids)?;
    fmt_simpa_like(m, lhs, cfg, None, only, lb_tk, args_, rb_tk, using_tk, ids)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.solveByElim",
    decl = "Lean.Fmt.fmtSolveByElim",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:744"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSolveByElim", boxed)]
pub fn fmt_solve_by_elim(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SOLVE_BY_ELIM.get()))?;
        let star_tk = opt_of(&stx, 1, None)?;
        let cfg = arg_of(&stx, 2, K_OPT_CONFIG.get())?;
        let only = opt_of(&stx, 3, None)?;
        let (lb_tk, args_, rb_tk) = bracketed_args_node(&stx, 4, K_SOLVE_BY_ELIM_ARGS.get())?;
        let (using_tk, ids) = solve_by_elim_using(&stx, 5)?;
        let tk = fmt(m, arg(&stx, 0))?;
        let star_tk = fmt_opt(m, star_tk)?;
        let lhs = l::atomic(&[tk, star_tk]);
        let ids = fmt_tsep_array(m, &ids)?;
        fmt_simpa_like(m, lhs, cfg, None, only, lb_tk, args_, rb_tk, using_tk, ids)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.applyAssumption",
    decl = "Lean.Fmt.fmtApplyAssumption",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:755"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtApplyAssumption", boxed)]
pub fn fmt_apply_assumption(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APPLY_ASSUMPTION.get()))?;
        apply_rules_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.applyRules",
    decl = "Lean.Fmt.fmtApplyRules",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:764"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtApplyRules", boxed)]
pub fn fmt_apply_rules(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APPLY_RULES.get()))?;
        apply_rules_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.clearValueHyp",
    decl = "Lean.Fmt.fmtClearValueHyp",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:775"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClearValueHyp", boxed)]
pub fn fmt_clear_value_hyp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLEAR_VALUE_HYP.get()))?;
        let hyp = arg_of(&stx, 1, K_BINDER_IDENT.get())?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let hyp = fmt(m, hyp)?;
        let colon_tk = fmt(m, arg(&stx, 2))?;
        let a = fmt(m, arg(&stx, 3))?;
        let eq_tk = fmt(m, arg(&stx, 4))?;
        let b = fmt(m, arg(&stx, 5))?;
        let rb_tk = fmt(m, arg(&stx, 6))?;
        let type_ = l::infix_operator(&[a, eq_tk, b], l::InfixOperatorFormat::sparse());
        Ok(l::binder(
            &[lb_tk],
            &[hyp],
            &[],
            colon_tk,
            type_,
            p::empty(),
            p::empty(),
            &[rb_tk],
            l::SignatureKind::Local {
                respect_pseudo_alignment: true,
            },
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.clearValueArg",
    decl = "Lean.Fmt.fmtClearValueArg",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:791"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtClearValueArg", boxed)]
pub fn fmt_clear_value_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CLEAR_VALUE_ARG.get()))?;
        fmt(m, arg(&stx, 0))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rwRule",
    decl = "Lean.Fmt.fmtRwRule",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:798"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRwRule", boxed)]
pub fn fmt_rw_rule(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RW_RULE.get()))?;
        let rev_tk = opt_of(&stx, 0, None)?;
        let rev_tk = fmt_opt(m, rev_tk)?;
        let e = fmt(m, arg(&stx, 1))?;
        Ok(l::prefix_operator(
            rev_tk,
            e,
            l::PrefixOperatorFormat::WithSpacing,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rwRuleSeq",
    decl = "Lean.Fmt.fmtRwRuleSeq",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:806"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRwRuleSeq", boxed)]
pub fn fmt_rw_rule_seq(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RW_RULE_SEQ.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let rules = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::collection(
            lb_tk,
            ",",
            rules,
            rb_tk,
            l::ArrayLitFormat::default(),
        ))
    })
}

/// `tk $cfg:optConfig $rules:rwRuleSeq $[$loc?:location]?`
fn rw_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let rules = arg_of(stx, 2, K_RW_RULE_SEQ.get())?;
    let loc = opt_of(stx, 3, Some(K_LOCATION.get()))?;
    fmt_rw_like(m, arg(stx, 0), Some(cfg), rules, loc)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rewriteSeq",
    decl = "Lean.Fmt.fmtRewrite",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:815"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRewrite", boxed)]
pub fn fmt_rewrite(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REWRITE_SEQ.get()))?;
        rw_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rwSeq",
    decl = "Lean.Fmt.fmtRw",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:821"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRw", boxed)]
pub fn fmt_rw(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RW_SEQ.get()))?;
        rw_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rwa",
    decl = "Lean.Fmt.fmtRwa",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:827"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRwa", boxed)]
pub fn fmt_rwa(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RWA.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_RW_RULE_SEQ.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rwaAt",
    decl = "Lean.Fmt.fmtRwaAt",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:835"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRwaAt", boxed)]
pub fn fmt_rwa_at(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RWA_AT.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_RW_RULE_SEQ.get()))?;
        let rwa_tk = fmt(m, arg(&stx, 0))?;
        let rules = fmt(m, arg(&stx, 1))?;
        let at_tk = fmt(m, arg(&stx, 2))?;
        let t = fmt(m, arg(&stx, 3))?;
        let lhs = pseudo_app(&[rwa_tk, rules]);
        let location = pseudo_app(&[at_tk, t]);
        Ok(pseudo_app(&[lhs, location]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rwaAtLegacyLocation",
    decl = "Lean.Fmt.fmtRwaAtLegacyLocation",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:847"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRwaAtLegacyLocation", boxed)]
pub fn fmt_rwa_at_legacy_location(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_RWA_AT_LEGACY_LOCATION.get()))?;
        check(is_of_kind(&arg(&stx, 1), K_RW_RULE_SEQ.get()))?;
        let loc = arg_of(&stx, 2, K_LOCATION.get())?;
        let lhs = keyword_applied(m, &stx)?;
        fmt_with_location_suffix(m, lhs, Some(loc))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rewrites?",
    decl = "Lean.Fmt.fmtRewrites?",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:856"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRewrites?", boxed)]
pub fn fmt_rewrites_q(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REWRITES_Q.get()))?;
        let loc = opt_of(&stx, 1, Some(K_LOCATION.get()))?;
        let forbidden = opt_of(&stx, 2, Some(K_REWRITES_FORBIDDEN.get()))?;
        let rw_tk = fmt(m, arg(&stx, 0))?;
        let loc = fmt_opt(m, loc)?;
        let forbidden = fmt_opt(m, forbidden)?;
        Ok(l::blocks(
            &[rw_tk.into(), loc.into(), forbidden.into()],
            l::BlocksFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.rewrites_forbidden",
    decl = "Lean.Fmt.fmtRewritesForbidden",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:865"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtRewritesForbidden", boxed)]
pub fn fmt_rewrites_forbidden(stx: &Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let lb_tk = p::get_stx_arg_bang(&stx, 0)?;
        let lb_tk = fmt(m, lb_tk)?;
        let args_and_seps = args(&p::get_stx_arg_bang(&stx, 1)?);
        let rb_tk = p::get_stx_arg_bang(&stx, 2)?;
        let rb_tk = fmt(m, rb_tk)?;
        let mut elems_and_seps = Vec::with_capacity(args_and_seps.len());
        for (i, elem) in args_and_seps.into_iter().enumerate() {
            elems_and_seps.push(if i % 2 == 0 {
                let minus_tk = p::get_stx_arg_bang(&elem, 0)?;
                let minus_tk = fmt(m, minus_tk)?;
                let id = p::get_stx_arg_bang(&elem, 1)?;
                let id = fmt(m, id)?;
                l::prefix_operator(minus_tk, id, l::PrefixOperatorFormat::WithoutSpacing)
            } else {
                fmt(m, elem)?
            });
        }
        Ok(l::collection(
            lb_tk,
            ",",
            SepArray::new(elems_and_seps),
            rb_tk,
            l::ArrayLitFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.injection",
    decl = "Lean.Fmt.fmtInjection",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:881"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInjection", boxed)]
pub fn fmt_injection(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INJECTION.get()))?;
        let (with_tk, ids) = opt_keyword_and_array(&stx, 2)?;
        let injection_tk = fmt(m, arg(&stx, 0))?;
        let e = fmt(m, arg(&stx, 1))?;
        let lhs = pseudo_app(&[injection_tk, e]);
        let with_tk = fmt_opt(m, with_tk)?;
        let ids = fmt_array(m, &ids)?;
        let ids = l::fill(&ids);
        let with = l::keyword_prefixed_term(with_tk, ids, l::KeywordPrefixedTermFormat::Sticky);
        Ok(pseudo_app(&[lhs, with]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.delta",
    decl = "Lean.Fmt.fmtDelta",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:894"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDelta", boxed)]
pub fn fmt_delta(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DELTA.get()))?;
        let loc = opt_of(&stx, 2, Some(K_LOCATION.get()))?;
        let lhs = keyword_applied_to_array(m, &stx, false)?;
        fmt_with_location_suffix(m, lhs, loc)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.unfold",
    decl = "Lean.Fmt.fmtUnfold",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:903"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtUnfold", boxed)]
pub fn fmt_unfold(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_UNFOLD.get()))?;
        let loc = opt_of(&stx, 2, Some(K_LOCATION.get()))?;
        let lhs = keyword_applied_to_array(m, &stx, false)?;
        fmt_with_location_suffix(m, lhs, loc)
    })
}

/// `fmtTacticLetDecl`
pub fn fmt_tactic_let_decl(
    m: &mut FmtM<'_>,
    kw_tk: Syntax,
    config: Option<Syntax>,
    decl: Syntax,
) -> R<TaggedDoc> {
    let kw_tk = fmt(m, kw_tk)?;
    let config = fmt_opt(m, config)?;
    let decl = fmt(m, decl)?;
    Ok(l::let_decl(
        kw_tk,
        config,
        decl,
        l::LetTermFormat::default(),
    ))
}

/// `tk $cfg:letConfig $decl:letDecl`
fn tactic_let_decl(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_LET_CONFIG.get())?;
    let decl = arg_of(stx, 2, K_LET_DECL.get())?;
    fmt_tactic_let_decl(m, arg(stx, 0), Some(cfg), decl)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticHave__",
    decl = "Lean.Fmt.fmtTacticHave",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:921"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticHave", boxed)]
pub fn fmt_tactic_have(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE.get()))?;
        tactic_let_decl(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticLet__",
    decl = "Lean.Fmt.fmtTacticLet",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:926"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticLet", boxed)]
pub fn fmt_tactic_let(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET.get()))?;
        tactic_let_decl(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticHave'",
    decl = "Lean.Fmt.fmtTacticHave'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:931"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticHave'", boxed)]
pub fn fmt_tactic_have_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE_PRIME.get()))?;
        tactic_let_decl(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticLet'__",
    decl = "Lean.Fmt.fmtTacticLet'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:936"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticLet'", boxed)]
pub fn fmt_tactic_let_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_PRIME.get()))?;
        tactic_let_decl(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.replace",
    decl = "Lean.Fmt.fmtReplace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:941"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtReplace", boxed)]
pub fn fmt_replace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_REPLACE.get()))?;
        let decl = arg_of(&stx, 1, K_LET_DECL.get())?;
        fmt_tactic_let_decl(m, arg(&stx, 0), None, decl)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticHaveI__",
    decl = "Lean.Fmt.fmtTacticHaveI",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:946"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticHaveI", boxed)]
pub fn fmt_tactic_have_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_HAVE_I.get()))?;
        tactic_let_decl(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticLetI__",
    decl = "Lean.Fmt.fmtTacticLetI",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:951"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticLetI", boxed)]
pub fn fmt_tactic_let_i(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_I.get()))?;
        tactic_let_decl(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticSuffices_",
    decl = "Lean.Fmt.fmtTacticSuffices",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:956"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticSuffices", boxed)]
pub fn fmt_tactic_suffices(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SUFFICES.get()))?;
        let decl = arg_of(&stx, 1, K_SUFFICES_DECL.get())?;
        // `$x:ident :` and `_%$x :` are a `group`, `$_:hygieneInfo` names no binder.
        let binder = arg(&decl, 0);
        let (x, colon_tk) = if is_of_kind(&binder, K_GROUP.get()) {
            let x = arg(&binder, 0);
            let x = if is_of_kind(&x, K_IDENT.get()) {
                x
            } else if is_of_kind(&x, K_HOLE.get()) {
                arg(&x, 0)
            } else {
                return Err(partial_formatter());
            };
            (Some(x), Some(arg(&binder, 1)))
        } else {
            check(is_of_kind(&binder, K_HYGIENE_INFO.get()))?;
            (None, None)
        };
        // `from%$fromTk $proof:term` or `by%$byTk $tac:tacticSeq`.
        let rhs = arg(&decl, 2);
        let (kw_tk, rhs) = if is_of_kind(&rhs, K_FROM_TERM.get()) {
            (arg(&rhs, 0), arg(&rhs, 1))
        } else {
            check(is_of_kind(&rhs, K_BY_TACTIC_PRIME.get()))?;
            (arg(&rhs, 0), arg_of(&rhs, 1, K_TACTIC_SEQ.get())?)
        };
        fmt_suffices_decl(m, arg(&stx, 0), x, colon_tk, arg(&decl, 1), kw_tk, rhs)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.letrec",
    decl = "Lean.Fmt.fmtTacticLetrec",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:972"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticLetrec", boxed)]
pub fn fmt_tactic_letrec(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LETREC.get()))?;
        let decls = arg_of(&stx, 2, K_LET_REC_DECLS.get())?;
        fmt_full_let_rec_decl(m, &[arg(&stx, 0), arg(&stx, 1)], decls)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.generalizeArg",
    decl = "Lean.Fmt.fmtGeneralizeArg",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:977"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGeneralizeArg", boxed)]
pub fn fmt_generalize_arg(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GENERALIZE_ARG.get()))?;
        let (h, colon_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let x = arg_of(&stx, 3, K_IDENT.get())?;
        let h = fmt_opt(m, h)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let e = fmt(m, arg(&stx, 1))?;
        let eq_tk = fmt(m, arg(&stx, 2))?;
        let x = fmt(m, x)?;
        let inner = l::infix_operator(&[e, eq_tk, x], l::InfixOperatorFormat::sparse());
        Ok(l::type_ascription(
            h,
            colon_tk,
            inner,
            l::InfixOperatorFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.generalize",
    decl = "Lean.Fmt.fmtGeneralize",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:989"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtGeneralize", boxed)]
pub fn fmt_generalize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_GENERALIZE.get()))?;
        let loc = opt_of(&stx, 2, Some(K_LOCATION.get()))?;
        let generalize_tk = fmt(m, arg(&stx, 0))?;
        let args = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        let lhs = l::keyword_prefixed_sep_fill(
            generalize_tk,
            ",",
            args,
            l::KeywordPrefixedSepFillFormat::NonSticky,
        );
        fmt_with_location_suffix(m, lhs, loc)
    })
}

/// `fmtCaseDeclaration`: `args` are the `caseArg`s and their `|` separators.
pub fn fmt_case_declaration(
    m: &mut FmtM<'_>,
    case_tk: Syntax,
    args: &[Syntax],
    arrow_tk: Syntax,
    tac: Syntax,
) -> R<TaggedDoc> {
    let case_tk = fmt(m, case_tk)?;
    let args = fmt_tsep_array(m, args)?;
    let arrow_tk = fmt(m, arrow_tk)?;
    let tac = fmt(m, tac)?;
    let args = l::horizontal_or_vertical(&join_alt_pats(p::empty(), args), true);
    let lhs = l::prefix_operator(case_tk, args, l::PrefixOperatorFormat::WithSpacing);
    Ok(l::assignment_declaration(lhs, arrow_tk, tac, false))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.case",
    decl = "Lean.Fmt.fmtTacticCase",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1010"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticCase", boxed)]
pub fn fmt_tactic_case(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASE.get()))?;
        let tac = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        fmt_case_declaration(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), tac)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.case'",
    decl = "Lean.Fmt.fmtTacticCase'",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1016"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticCase'", boxed)]
pub fn fmt_tactic_case_prime(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASE_PRIME.get()))?;
        let tac = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        fmt_case_declaration(m, arg(&stx, 0), &args(&arg(&stx, 1)), arg(&stx, 2), tac)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.elimTarget",
    decl = "Lean.Fmt.fmtElimTarget",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1022"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtElimTarget", boxed)]
pub fn fmt_elim_target(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ELIM_TARGET.get()))?;
        let (h_ident, colon_tk) = match opt_group(&stx, 0, 2)? {
            Some(g) => (Some(arg_of(&g, 0, K_BINDER_IDENT.get())?), Some(arg(&g, 1))),
            None => (None, None),
        };
        let h_ident = fmt_opt(m, h_ident)?;
        let colon_tk = fmt_opt(m, colon_tk)?;
        let term = fmt(m, arg(&stx, 1))?;
        Ok(l::type_ascription(
            h_ident,
            colon_tk,
            term,
            l::InfixOperatorFormat::dense(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.inductionAltLHS",
    decl = "Lean.Fmt.fmtInductionAltLHS",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1031"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInductionAltLHS", boxed)]
pub fn fmt_induction_alt_lhs(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INDUCTION_ALT_LHS.get()))?;
        let head = arg(&stx, 1);
        let (pipe_tk, ctor) = if is_of_kind(&head, K_GROUP.get()) {
            // `$[@%$atTk?]? $ctor:ident`
            let at_tk = opt_of(&head, 0, None)?;
            let ctor = arg_of(&head, 1, K_IDENT.get())?;
            let pipe_tk = fmt(m, arg(&stx, 0))?;
            let at_tk = fmt_opt(m, at_tk)?;
            let ctor = fmt(m, ctor)?;
            let ctor = l::prefix_operator(at_tk, ctor, l::PrefixOperatorFormat::WithoutSpacing);
            (pipe_tk, ctor)
        } else {
            // `$ctor:hole`
            check(is_of_kind(&head, K_HOLE.get()))?;
            let pipe_tk = fmt(m, arg(&stx, 0))?;
            let ctor = fmt(m, head)?;
            (pipe_tk, ctor)
        };
        let discrims = fmt_array(m, &args(&arg(&stx, 2)))?;
        let mut terms = vec![ctor];
        terms.extend(discrims);
        let operand = pseudo_app(&terms);
        Ok(p::nested(l::spaced_atomic(&[pipe_tk, operand])))
    })
}

/// `fmtInductionAlt`
pub fn fmt_induction_alt(m: &mut FmtM<'_>, stx: Syntax) -> R<l::Alt> {
    check(is_of_kind(&stx, K_INDUCTION_ALT.get()))?;
    let (arrow_tk, rhs) = opt_pair(&stx, 1)?;
    let lhses = args(&arg(&stx, 0));
    if lhses.is_empty() {
        return Err(partial_formatter());
    }
    let lhses = fmt_array(m, &lhses)?;
    let arrow_tk = fmt_opt(m, arrow_tk)?;
    let rhs = fmt_opt(m, rhs)?;
    Ok(l::alt(&lhses, arrow_tk, rhs, false))
}

/// `fmtWithInductionAlts`
pub fn fmt_with_induction_alts(
    m: &mut FmtM<'_>,
    lhs: TaggedDoc,
    induction_alts: Syntax,
) -> R<TaggedDoc> {
    check(is_of_kind(&induction_alts, K_INDUCTION_ALTS.get()))?;
    let with_tac = opt_of(&induction_alts, 1, None)?;
    let with_tk = fmt(m, arg(&induction_alts, 0))?;
    let with_tac = fmt_opt(m, with_tac)?;
    let keyword = pseudo_app(&[with_tk, with_tac]);
    let mut alts = Vec::new();
    for alt in args(&arg(&induction_alts, 2)) {
        alts.push(fmt_induction_alt(m, alt)?);
    }
    let alts = l::alts(&alts, true);
    let format = l::KeywordSeparatedFormat {
        allow_flattening: false,
        nested_rhs: false,
    };
    Ok(l::keyword_separated(lhs, keyword, alts, format))
}

/// `fmtInductionLike`
#[allow(clippy::too_many_arguments)]
pub fn fmt_induction_like(
    m: &mut FmtM<'_>,
    keyword_tk: Syntax,
    discriminants: SepArray,
    using_tk: Option<Syntax>,
    using_term: Option<Syntax>,
    generalizing_tk: Option<Syntax>,
    generalizing_terms: &[Syntax],
    induction_alts: Option<Syntax>,
) -> R<TaggedDoc> {
    let keyword_tk = fmt(m, keyword_tk)?;
    let using_tk = fmt_opt(m, using_tk)?;
    let using_term = fmt_opt(m, using_term)?;
    let generalizing_tk = fmt_opt(m, generalizing_tk)?;
    let generalizing_terms = fmt_array(m, generalizing_terms)?;
    let head = l::keyword_prefixed_sep_fill(
        keyword_tk,
        ",",
        discriminants,
        l::KeywordPrefixedSepFillFormat::NonSticky,
    );
    let using_clause =
        l::keyword_prefixed_term(using_tk, using_term, l::KeywordPrefixedTermFormat::Sticky);
    let generalizing_terms = l::fill(&generalizing_terms);
    let generalizing_clause = l::keyword_prefixed_term(
        generalizing_tk,
        generalizing_terms,
        l::KeywordPrefixedTermFormat::Sticky,
    );
    let lhs = l::blocks(
        &[head.into(), using_clause.into(), generalizing_clause.into()],
        l::BlocksFormat::default(),
    );
    match induction_alts {
        Some(induction_alts) => fmt_with_induction_alts(m, lhs, induction_alts),
        None => Ok(lhs),
    }
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.induction",
    decl = "Lean.Fmt.fmtTacticInduction",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1092"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticInduction", boxed)]
pub fn fmt_tactic_induction(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_INDUCTION.get()))?;
        let (using_tk, using_term) = opt_pair(&stx, 2)?;
        let (generalizing_tk, generalizing_terms) = opt_keyword_and_array(&stx, 3)?;
        let alts = opt_of(&stx, 4, Some(K_INDUCTION_ALTS.get()))?;
        let targets = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        fmt_induction_like(
            m,
            arg(&stx, 0),
            targets,
            using_tk,
            using_term,
            generalizing_tk,
            &generalizing_terms,
            alts,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.cases",
    decl = "Lean.Fmt.fmtTacticCases",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1104"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticCases", boxed)]
pub fn fmt_tactic_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CASES.get()))?;
        let (using_tk, using_term) = opt_pair(&stx, 2)?;
        let alts = opt_of(&stx, 3, Some(K_INDUCTION_ALTS.get()))?;
        let targets = fmt_tsep_array(m, &args(&arg(&stx, 1)))?;
        fmt_induction_like(
            m,
            arg(&stx, 0),
            targets,
            using_tk,
            using_term,
            None,
            &[],
            alts,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.funInduction",
    decl = "Lean.Fmt.fmtFunInduction",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1114"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFunInduction", boxed)]
pub fn fmt_fun_induction(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FUN_INDUCTION.get()))?;
        let (generalizing_tk, generalizing_terms) = opt_keyword_and_array(&stx, 2)?;
        let alts = opt_of(&stx, 3, Some(K_INDUCTION_ALTS.get()))?;
        let f = fmt(m, arg(&stx, 1))?;
        fmt_induction_like(
            m,
            arg(&stx, 0),
            SepArray::new(vec![f]),
            None,
            None,
            generalizing_tk,
            &generalizing_terms,
            alts,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.funCases",
    decl = "Lean.Fmt.fmtFunCases",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1125"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtFunCases", boxed)]
pub fn fmt_fun_cases(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_FUN_CASES.get()))?;
        let alts = opt_of(&stx, 2, Some(K_INDUCTION_ALTS.get()))?;
        let f = fmt(m, arg(&stx, 1))?;
        fmt_induction_like(
            m,
            arg(&stx, 0),
            SepArray::new(vec![f]),
            None,
            None,
            None,
            &[],
            alts,
        )
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.change",
    decl = "Lean.Fmt.fmtChange",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1132"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtChange", boxed)]
pub fn fmt_change(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CHANGE.get()))?;
        let loc = opt_of(&stx, 2, Some(K_LOCATION.get()))?;
        let lhs = keyword_applied(m, &stx)?;
        fmt_with_location_suffix(m, lhs, loc)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.show",
    decl = "Lean.Fmt.fmtTacticShow",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1141"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticShow", boxed)]
pub fn fmt_tactic_show(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SHOW.get()))?;
        keyword_applied(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.split",
    decl = "Lean.Fmt.fmtSplit",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1149"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSplit", boxed)]
pub fn fmt_split(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SPLIT.get()))?;
        let loc = opt_of(&stx, 2, Some(K_LOCATION.get()))?;
        let lhs = keyword_applied_to_opt_term(m, &stx)?;
        fmt_with_location_suffix(m, lhs, loc)
    })
}

/// `tk $[$e:term]?`: a keyword applied to the optional term at argument 1.
fn keyword_applied_to_opt_term(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let e = opt_of(stx, 1, None)?;
    let tk = fmt(m, arg(stx, 0))?;
    let e = fmt_opt(m, e)?;
    Ok(pseudo_app(&[tk, e]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.letToHave",
    decl = "Lean.Fmt.fmtLetToHave",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1158"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLetToHave", boxed)]
pub fn fmt_let_to_have(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LET_TO_HAVE.get()))?;
        keyword_with_location(m, &stx)
    })
}

/// `tk $es:term,*`: a keyword-prefixed fill of the terms.
fn keyword_prefixed_terms(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let tk = fmt(m, arg(stx, 0))?;
    let es = fmt_tsep_array(m, &args(&arg(stx, 1)))?;
    Ok(l::keyword_prefixed_sep_fill(
        tk,
        ",",
        es,
        l::KeywordPrefixedSepFillFormat::NonSticky,
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticExists_,,",
    decl = "Lean.Fmt.fmtTacticExists",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1165"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticExists", boxed)]
pub fn fmt_tactic_exists(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXISTS.get()))?;
        keyword_prefixed_terms(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticNomatch_,,",
    decl = "Lean.Fmt.fmtTacticNomatch",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1173"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacticNomatch", boxed)]
pub fn fmt_tactic_nomatch(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NOMATCH.get()))?;
        keyword_prefixed_terms(m, &stx)
    })
}

#[lean_obj::builtin_conditional_fmt(
    "Lean.Parser.Tactic.tacIfThenElse",
    decl = "Lean.Fmt.fmtTacIfThenElse",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1181"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacIfThenElse", boxed)]
pub fn fmt_tac_if_then_else(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<LOption<Conditional>> {
        if !is_of_kind(&stx, K_TAC_IF_THEN_ELSE.get())
            || !is_of_kind(&arg(&stx, 3), K_TACTIC_SEQ.get())
            || !is_of_kind(&arg(&stx, 5), K_TACTIC_SEQ.get())
        {
            return Ok(LOption::none());
        }
        let cond = fmt(m, arg(&stx, 1))?;
        Ok(LOption::some(Conditional::mk(
            arg(&stx, 0),
            cond,
            arg(&stx, 2),
            arg(&stx, 3),
            LArray::new(),
            LOption::some(arg(&stx, 4)),
            LOption::some(arg(&stx, 5)),
        )))
    })
}

#[lean_obj::builtin_conditional_fmt(
    "Lean.Parser.Tactic.tacDepIfThenElse",
    decl = "Lean.Fmt.fmtTacDepIfThenElse",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1189"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtTacDepIfThenElse", boxed)]
pub fn fmt_tac_dep_if_then_else(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| -> R<LOption<Conditional>> {
        if !is_of_kind(&stx, K_TAC_DEP_IF_THEN_ELSE.get())
            || !is_of_kind(&arg(&stx, 1), K_BINDER_IDENT.get())
        {
            return Ok(LOption::none());
        }
        let h = fmt(m, arg(&stx, 1))?;
        let colon_tk = fmt(m, arg(&stx, 2))?;
        let c = fmt(m, arg(&stx, 3))?;
        let cond = l::type_ascription(h, colon_tk, c, l::InfixOperatorFormat::dense());
        Ok(LOption::some(Conditional::mk(
            arg(&stx, 0),
            cond,
            arg(&stx, 4),
            arg(&stx, 5),
            LArray::new(),
            LOption::some(arg(&stx, 6)),
            LOption::some(arg(&stx, 7)),
        )))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.decide",
    decl = "Lean.Fmt.fmtDecide",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1200"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtDecide", boxed)]
pub fn fmt_decide(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_DECIDE.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.nativeDecide",
    decl = "Lean.Fmt.fmtNativeDecide",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1208"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNativeDecide", boxed)]
pub fn fmt_native_decide(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NATIVE_DECIDE.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.omega",
    decl = "Lean.Fmt.fmtOmega",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1216"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtOmega", boxed)]
pub fn fmt_omega(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_OMEGA.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticAssumption_mod_cast_",
    decl = "Lean.Fmt.fmtAssumptionModCast",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1224"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAssumptionModCast", boxed)]
pub fn fmt_assumption_mod_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ASSUMPTION_MOD_CAST.get()))?;
        keyword_with_config(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.bvTypes",
    decl = "Lean.Fmt.fmtBvTypes",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1232"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBvTypes", boxed)]
pub fn fmt_bv_types(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_TYPES.get()))?;
        let types_tk = fmt(m, arg(&stx, 0))?;
        let lb_tk = fmt(m, arg(&stx, 1))?;
        let types = fmt_tsep_array(m, &args(&arg(&stx, 2)))?;
        let rb_tk = fmt(m, arg(&stx, 3))?;
        Ok(l::keyword_prefixed_collection(
            types_tk,
            lb_tk,
            ",",
            types,
            rb_tk,
            l::ArrayLitFormat::default(),
        ))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.bvCheck",
    decl = "Lean.Fmt.fmtBvCheck",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1242"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBvCheck", boxed)]
pub fn fmt_bv_check(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_CHECK.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let types = opt_of(&stx, 2, Some(K_BV_TYPES.get()))?;
        let lrat_file = arg_of(&stx, 3, K_STR.get())?;
        let lhs = keyword_with_config_items(m, arg(&stx, 0), &cfg)?;
        let types = fmt_opt(m, types)?;
        let lrat_file = fmt(m, lrat_file)?;
        Ok(l::blocks(
            &[lhs.into(), types.into(), lrat_file.into()],
            l::BlocksFormat::default(),
        ))
    })
}

/// `tk $cfg:optConfig $[$types?:bvTypes]?`
fn bv_decide_like(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let types = opt_of(stx, 2, Some(K_BV_TYPES.get()))?;
    let lhs = keyword_with_config_items(m, arg(stx, 0), &cfg)?;
    let types = fmt_opt(m, types)?;
    Ok(l::blocks(
        &[lhs.into(), types.into()],
        l::BlocksFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.bvDecide",
    decl = "Lean.Fmt.fmtBvDecide",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1253"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBvDecide", boxed)]
pub fn fmt_bv_decide(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_DECIDE.get()))?;
        bv_decide_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.bvTrace",
    decl = "Lean.Fmt.fmtBvTrace",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1263"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBvTrace", boxed)]
pub fn fmt_bv_trace(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_TRACE.get()))?;
        bv_decide_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.bvNormalize",
    decl = "Lean.Fmt.fmtBvNormalize",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1273"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBvNormalize", boxed)]
pub fn fmt_bv_normalize(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BV_NORMALIZE.get()))?;
        bv_decide_like(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.epr",
    decl = "Lean.Fmt.fmtEpr",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1283"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtEpr", boxed)]
pub fn fmt_epr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EPR.get()))?;
        keyword_with_config(m, &stx)
    })
}

/// `tk $cfg:optConfig $[$loc:location]?`
fn keyword_with_config_and_location(m: &mut FmtM<'_>, stx: &Syntax) -> R<TaggedDoc> {
    let cfg = arg_of(stx, 1, K_OPT_CONFIG.get())?;
    let loc = opt_of(stx, 2, Some(K_LOCATION.get()))?;
    let lhs = keyword_with_config_items(m, arg(stx, 0), &cfg)?;
    fmt_with_location_suffix(m, lhs, loc)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.normCast0",
    decl = "Lean.Fmt.fmtNormCast0",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1291"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNormCast0", boxed)]
pub fn fmt_norm_cast0(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NORM_CAST0.get()))?;
        keyword_with_config_and_location(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticNorm_cast__",
    decl = "Lean.Fmt.fmtNormCast",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1300"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNormCast", boxed)]
pub fn fmt_norm_cast(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NORM_CAST.get()))?;
        keyword_with_config_and_location(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.acNf0",
    decl = "Lean.Fmt.fmtAcNf0",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1309"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAcNf0", boxed)]
pub fn fmt_ac_nf0(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_AC_NF0.get()))?;
        keyword_with_location(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.tacticAc_nf_",
    decl = "Lean.Fmt.fmtAcNf",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1316"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAcNf", boxed)]
pub fn fmt_ac_nf(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_AC_NF.get()))?;
        keyword_with_location(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.symm",
    decl = "Lean.Fmt.fmtSymm",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1323"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtSymm", boxed)]
pub fn fmt_symm(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_SYMM.get()))?;
        keyword_with_location(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.cbv",
    decl = "Lean.Fmt.fmtCbv",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1330"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCbv", boxed)]
pub fn fmt_cbv(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CBV.get()))?;
        keyword_with_location(m, &stx)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.impossible",
    decl = "Lean.Fmt.fmtImpossible",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1337"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtImpossible", boxed)]
pub fn fmt_impossible(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_IMPOSSIBLE.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let tac = arg_of(&stx, 3, K_TACTIC_SEQ.get())?;
        let lhs = keyword_with_config_items(m, arg(&stx, 0), &cfg)?;
        let by_tk = fmt(m, arg(&stx, 2))?;
        let tac = fmt(m, tac)?;
        Ok(l::keyword_separated(
            lhs,
            by_tk,
            tac,
            l::KeywordSeparatedFormat::default(),
        ))
    })
}

/// `tk $cfg:optConfig $[using%$usingTk? $ids?,*]?`: the keyword applied to the configuration's
/// items, then the `using` clause.
fn search_tactic(
    m: &mut FmtM<'_>,
    tk: Syntax,
    cfg: &Syntax,
    using_tk: Option<Syntax>,
    ids: &[Syntax],
) -> R<TaggedDoc> {
    let lhs = keyword_with_config_items(m, tk, cfg)?;
    let using_tk = fmt_opt(m, using_tk)?;
    let ids = fmt_tsep_array(m, ids)?;
    let using =
        l::keyword_prefixed_sep_fill(using_tk, ",", ids, l::KeywordPrefixedSepFillFormat::Sticky);
    Ok(pseudo_app(&[lhs, using]))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.exact?",
    decl = "Lean.Fmt.fmtExact?",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1348"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExact?", boxed)]
pub fn fmt_exact_q(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXACT_Q.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let (using_tk, ids) = opt_keyword_and_array(&stx, 2)?;
        let exact_tk = p::get_stx_arg_bang(&stx, 0)?;
        search_tactic(m, exact_tk, &cfg, using_tk, &ids)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.apply?",
    decl = "Lean.Fmt.fmtApply?",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1361"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtApply?", boxed)]
pub fn fmt_apply_q(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_APPLY_Q.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let (using_tk, ids) = opt_keyword_and_array(&stx, 2)?;
        search_tactic(m, arg(&stx, 0), &cfg, using_tk, &ids)
    })
}

/// `fmtExtractLetsLike`
pub fn fmt_extract_lets_like(
    m: &mut FmtM<'_>,
    extract_lets_tk: Syntax,
    cfg: Syntax,
    args: &[Syntax],
    loc: Option<Syntax>,
) -> R<TaggedDoc> {
    let extract_lets_tk = fmt(m, extract_lets_tk)?;
    let cfg_items = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let args = fmt_array(m, args)?;
    let mut terms = vec![extract_lets_tk];
    terms.extend(cfg_items);
    terms.extend(args);
    let extract_lets = l::pseudo_application(&terms, l::PseudoApplicationFormat::default());
    fmt_with_location_suffix(m, extract_lets, loc)
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.extractLets",
    decl = "Lean.Fmt.fmtExtractLets",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1383"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtExtractLets", boxed)]
pub fn fmt_extract_lets(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_EXTRACT_LETS.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let loc = opt_of(&stx, 3, Some(K_LOCATION.get()))?;
        fmt_extract_lets_like(m, arg(&stx, 0), cfg, &args(&arg(&stx, 2)), loc)
    })
}

/// `fmtLiftLetsLike`
pub fn fmt_lift_lets_like(m: &mut FmtM<'_>, lift_lets_tk: Syntax, cfg: Syntax) -> R<TaggedDoc> {
    let lift_lets_tk = fmt(m, lift_lets_tk)?;
    let cfg = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let mut terms = vec![lift_lets_tk];
    terms.extend(cfg);
    Ok(l::pseudo_application(
        &terms,
        l::PseudoApplicationFormat::default(),
    ))
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.liftLets",
    decl = "Lean.Fmt.fmtLiftLets",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1395"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtLiftLets", boxed)]
pub fn fmt_lift_lets(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_LIFT_LETS.get()))?;
        let cfg = arg_of(&stx, 1, K_OPT_CONFIG.get())?;
        let loc = opt_of(&stx, 2, Some(K_LOCATION.get()))?;
        let lhs = fmt_lift_lets_like(m, arg(&stx, 0), cfg)?;
        fmt_with_location_suffix(m, lhs, loc)
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Tactic.by?",
    decl = "Lean.Fmt.fmtBy?",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1401"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtBy?", boxed)]
pub fn fmt_by_q(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_BY_Q.get()))?;
        let tac = arg_of(&stx, 1, K_TACTIC_SEQ.get())?;
        let by_tk = fmt(m, arg(&stx, 0))?;
        let tac = fmt(m, tac)?;
        Ok(l::keyword_prefixed_seq(
            by_tk,
            tac,
            l::KeywordPrefixedSeqFormat::Sticky,
        ))
    })
}

#[lean_obj::builtin_fmt(
    "term‹_›",
    decl = "Lean.Fmt.fmtAnonymousHyp",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1409"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtAnonymousHyp", boxed)]
pub fn fmt_anonymous_hyp(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_ANONYMOUS_HYP.get()))?;
        let lb_tk = fmt(m, arg(&stx, 0))?;
        let t = fmt(m, arg(&stx, 1))?;
        let rb_tk = fmt(m, arg(&stx, 2))?;
        Ok(l::bracketed(lb_tk, t, rb_tk, l::BracketFormat::dense()))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.cbv_eval",
    decl = "Lean.Fmt.fmtCbvEval",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1418"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtCbvEval", boxed)]
pub fn fmt_cbv_eval(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_CBV_EVAL.get()))?;
        let rev_tk = opt_of(&stx, 1, None)?;
        let id = opt_of(&stx, 2, Some(K_IDENT.get()))?;
        let cbv_eval_tk = fmt(m, arg(&stx, 0))?;
        let rev_tk = fmt_opt(m, rev_tk)?;
        let id = fmt_opt(m, id)?;
        let rhs = l::prefix_operator(rev_tk, id, l::PrefixOperatorFormat::WithSpacing);
        Ok(pseudo_app(&[cbv_eval_tk, rhs]))
    })
}

#[lean_obj::builtin_fmt(
    "Lean.Parser.Attr.norm_cast",
    decl = "Lean.Fmt.fmtNormCastAttr",
    lean_src = "Lean/Fmt/Formatters/Init/Tactics.lean:1428"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtNormCastAttr", boxed)]
pub fn fmt_norm_cast_attr(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        check(is_of_kind(&stx, K_NORM_CAST_ATTR.get()))?;
        let label = opt_of(&stx, 1, Some(K_NORM_CAST_LABEL.get()))?;
        let prio = opt_of(&stx, 2, Some(K_NUM.get()))?;
        let norm_cast_tk = fmt(m, arg(&stx, 0))?;
        let label = fmt_opt(m, label)?;
        let prio = fmt_opt(m, prio)?;
        Ok(pseudo_app(&[norm_cast_tk, label, prio]))
    })
}
