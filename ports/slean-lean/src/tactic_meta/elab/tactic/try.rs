//! `Lean.Elab.Tactic.Try` (`Lean/Elab/Tactic/Try.lean`): the `try?` tactic, which runs a script of
//! candidate tactics and suggests those that work.
//!
//! Ported: the accessibility checks, `checkTactic`, the suggestion-list helpers (flattening,
//! filtering, deduplication, the subgoal analysis behind `<;>` chains, merging `simp`/`grind`
//! parameter lists), the handler lookup and the `evalAndSuggest` frontend's reporting. Stay
//! compiled: everything built from syntax quotations (the generated scripts and suggestion
//! syntax, `mkTrySuggestions`, `mkSeq`, the `evalSuggest*` handlers and their dispatcher), the
//! `TryTacticM` helpers generic in their result, and the initializers (the `try_tactic` attribute,
//! the suggestion-generator extension and attribute, the option).

use crate::core::rt::core_m::{CoreOps, CoreResult};
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaOps};
use crate::meta::imports::MetaResult;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax, TSyntaxApi};
use lean_types::init::r#try::{Config, ConfigApi};
use lean_types::lean::elab::tactic::r#try::Ctx as TryCtx;
use lean_types::lean::elab::term::term_elab_m::TacticSavedState;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::keyed_decls_attribute::AttributeEntry;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::r#try::collect::Result as TryInfo;
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
};
use lean_types::monad::{CoreM, MetaM, TacticM};
use lean_types::prelude::*;

crate::name! {
    TRY_RESULT = "Lean.Parser.Tactic.tryResult",
    FAIL = "Lean.Parser.Tactic.fail",
    STR_LIT = "str",
    IMPOSSIBLE = "Lean.Parser.Tactic.impossible",
    DECIDE = "Lean.Parser.Tactic.decide",
    INTROS = "Lean.Parser.Tactic.intros",
    EXACT_Q = "Lean.Parser.Tactic.exact?",
    ONLY_USER_SUGGESTIONS = "debug.tactic.try.onlyUserSuggestions",
    BY_TACTIC = "Lean.Parser.Term.byTactic",
    TERM = "term",
    CONFIG_ITEM = "Lean.Parser.Tactic.configItem",
    GRIND_EQ = "Lean.Parser.Attr.grindEq",
    GRIND_MOD = "Lean.Parser.Attr.grindMod",
    GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma",
    GRIND_PARAM = "Lean.Parser.Tactic.grindParam",
    SIMP_STAR = "Lean.Parser.Tactic.simpStar",
    TACTIC_RFL = "Lean.Parser.Tactic.tacticRfl",
    ASSUMPTION = "Lean.Parser.Tactic.assumption",
    SOLVE_BY_ELIM = "Lean.Parser.Tactic.solveByElim",
    FUN_INDUCTION = "Lean.Parser.Tactic.funInduction",
    INDUCTION = "Lean.Parser.Tactic.induction",
    ELIM_TARGET = "Lean.Parser.Tactic.elimTarget",
    EXACT = "Lean.Parser.Tactic.exact",
    EXPOSE_NAMES = "Lean.Parser.Tactic.exposeNames",
    GROUP = "group",
    FIRST = "Lean.Parser.Tactic.first",
    TACTIC_TRY = "Lean.Parser.Tactic.tacticTry_",
    ATTEMPT_ALL = "Lean.Parser.Tactic.attemptAll",
    ATTEMPT_ALL_PAR = "Lean.Parser.Tactic.attemptAllPar",
    FIRST_PAR = "Lean.Parser.Tactic.firstPar",
    SIMP_ALL = "Lean.Parser.Tactic.simpAll",
    SIMP_ALL_TRACE = "Lean.Parser.Tactic.simpAllTrace",
    SIMP_ALL_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpAllTraceArgsRest",
    DSIMP_ARGS = "Lean.Parser.Tactic.dsimpArgs",
    SEQ_FOCUS = "Lean.Parser.Tactic.tactic_<;>_",
    TRY_DEBUG = "try.debug",
    TRY_DEBUG_CHAIN = "try.debug.chain",
    TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    TACTIC_SEQ_BRACKETED = "Lean.Parser.Tactic.tacticSeqBracketed",
    CDOT = "Lean.cdot",
    CDOT_TK = "Lean.cdotTk",
    PAREN = "Lean.Parser.Tactic.paren",
    GRIND_TRACE = "Lean.Parser.Tactic.grindTrace",
    SIMP_TRACE = "Lean.Parser.Tactic.simpTrace",
    SIMP_TRACE_ARGS_REST = "Lean.Parser.Tactic.simpTraceArgsRest",
    SIMP_ARGS = "Lean.Parser.Tactic.simpArgs",
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    K_TRY_TRACE = "Lean.Parser.Tactic.tryTrace",
    K_TRY_TRACE_WITH = "Lean.Parser.Tactic.tryTraceWith",
    TACTIC_SORRY = "Lean.Parser.Tactic.tacticSorry",
    TACTIC_DONE = "Lean.Parser.Tactic.done",
    TACTIC_SKIP = "Lean.Parser.Tactic.skip",
    POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    SUGGESTIONS = "suggestions",
    LOCALS = "locals",
    SIMP = "Lean.Parser.Tactic.simp",
    GRIND = "Lean.Parser.Tactic.grind",
    TACTIC = "tactic",
    TRY_Q = "try?",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

fn tsyntax(stx: Syntax) -> TSyntax {
    TSyntax::from_obj(stx.into_obj())
}

fn raw(t: &TSyntax) -> &Syntax {
    t.raw()
}

/// `a == b` on `TSyntax`: `Syntax.structEq` of the raw syntax.
fn tsyntax_beq(a: &TSyntax, b: &TSyntax) -> bool {
    slean_init::core_data::init::meta::defs::syntax_struct_eq(raw(a), raw(b))
}

fn contains(tacs: &[TSyntax], t: &TSyntax) -> bool {
    tacs.iter().any(|x| tsyntax_beq(x, t))
}

/// `isAccessible fvarId`: whether `fvarId`'s user name is accessible (no macro scopes, not
/// shadowed).
fn is_accessible(m: &mut MetaM<'_>, fvar_id: &FVarId) -> MetaResult<bool> {
    let local_decl = m.get_fvar_decl(fvar_id)?;
    let user_name = crate::data::vocab::local_context::user_name(&local_decl);
    if crate::tactic::calls::has_macro_scopes(&user_name) {
        return Ok(false);
    }
    // Shadowed?
    let lctx = m.lctx();
    let Some(local_decl2) =
        crate::data::vocab::local_context::find_from_user_name_q(&lctx, &user_name)
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    Ok(local_decl2.fvar_id() == local_decl.fvar_id())
}

/// `isExprAccessible e`: whether every free variable of `e` is accessible (an
/// over-approximation: the variable may be implicit).
fn is_expr_accessible(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    use lean_types::lean::util::collect_f_vars::StateApi;
    let e = m.instantiate_mvars(e.clone());
    let s0 = lean_types::lean::util::collect_f_vars::State::from_obj(
        crate::lean_globals::lean::util::collect_f_vars::INST_INHABITED_STATE
            .get()
            .clone()
            .into_obj(),
    );
    let s = crate::data::util::collect_fvars::collect_fvars(s0, e);
    for fvar_id in s.fvar_ids().iter() {
        if !is_accessible(m, fvar_id)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `checkTactic savedState tac`: `tac` run in `savedState`, to validate it before suggesting it;
/// the current state is restored after, in every case.
pub fn check_tactic(
    t: &mut TacticM<'_>,
    saved_state: &TacticSavedState,
    tac: &TSyntax,
) -> TacticResult<()> {
    let curr_state = t.save_state()?;
    t.restore(saved_state, false)?;
    let r = crate::tactic::elab::tactic::basic::eval_tactic(t, raw(tac).clone());
    t.restore(&curr_state, false)?;
    r
}

/// `getSuggestionOfTactic tac`: the suggestions `tac` represents (`try_suggestions` lists them).
fn get_suggestion_of_tactic(tac: &TSyntax) -> Vec<TSyntax> {
    if syntax::is_of_kind(raw(tac), TRY_RESULT.get()) {
        syntax::args(&syntax::arg(raw(tac), 1))
            .iter()
            .map(|s| tsyntax(s.clone()))
            .collect()
    } else {
        vec![tac.clone()]
    }
}

/// `appendSuggestion suggestions tac`.
fn append_suggestion(suggestions: &[TSyntax], tac: &TSyntax) -> Vec<TSyntax> {
    let mut r = suggestions.to_vec();
    r.extend(get_suggestion_of_tactic(tac));
    r
}

/// `filterSkipDone tacs`: without `skip` and `done`.
fn filter_skip_done(tacs: &[TSyntax]) -> Vec<TSyntax> {
    tacs.iter()
        .filter(|t| {
            !syntax::is_of_kind(raw(t), TACTIC_DONE.get())
                && !syntax::is_of_kind(raw(t), TACTIC_SKIP.get())
        })
        .cloned()
        .collect()
}

/// The current ref's `SourceInfo` (`SourceInfo.fromRef ref`), as a quotation takes it.
fn ref_info(c: &CoreM<'_>) -> lean_types::init::prelude::SourceInfo {
    crate::tactic_meta::quote::info(&c.ref_())
}

/// `$tacs;*`: the tactics separated by `mkAtom ";"`.
fn semi_sep(tacs: &[TSyntax]) -> Vec<Syntax> {
    let sep = slean_init::core_data::init::meta::defs::mk_sep_array(
        &LArray::from_vec(tacs.iter().map(|t| raw(t).clone()).collect()),
        Syntax::atom(
            lean_types::init::prelude::SourceInfo::none(),
            lean_obj::LString::new(";"),
        ),
    );
    sep.iter().cloned().collect()
}

/// `tacticSeq[tacticSeq1Indented[$tacs;*]]`.
fn tactic_seq_1_indented(i: &lean_types::init::prelude::SourceInfo, tacs: &[TSyntax]) -> Syntax {
    use crate::tactic_meta::quote::{node, null_node};
    node(
        i,
        TACTIC_SEQ.get(),
        vec![node(
            i,
            TACTIC_SEQ1_INDENTED.get(),
            vec![null_node(i, semi_sep(tacs))],
        )],
    )
}

/// `mkTrySuggestions tacs`: `try_suggestions tacs*` (the tactic itself when there is one).
fn mk_try_suggestions(t: &mut TacticM<'_>, tacs: &[TSyntax]) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    if tacs.is_empty() {
        return crate::tactic::meta::tactic::util::throw_error(
            meta(t),
            crate::core::rt::message::of_str("`mkTrySuggestions` failed"),
        );
    }
    if tacs.len() == 1 {
        return Ok(tacs[0].clone());
    }
    let i = ref_info(meta(t).inner());
    Ok(tsyntax(node(
        &i,
        TRY_RESULT.get(),
        vec![
            atom(&i, "try_suggestions"),
            null_node(&i, tacs.iter().map(|t| raw(t).clone()).collect()),
        ],
    )))
}

/// `getTacSeqElems? tseq`: the tactics of `{ t;* }` or `t;*`.
fn get_tac_seq_elems_q(tseq: &Syntax) -> Option<Vec<TSyntax>> {
    if !syntax::is_of_kind(tseq, TACTIC_SEQ.get()) {
        return None;
    }
    let s = syntax::arg(tseq, 0);
    let sep = if syntax::is_of_kind(&s, TACTIC_SEQ_BRACKETED.get()) {
        syntax::args(&syntax::arg(&s, 1))
    } else if syntax::is_of_kind(&s, TACTIC_SEQ1_INDENTED.get()) {
        syntax::args(&syntax::arg(&s, 0))
    } else {
        return None;
    };
    Some(sep.iter().step_by(2).map(|x| tsyntax(x.clone())).collect())
}

/// `· tacticSeq`: the sequence, when `tac` has that shape.
fn cdot_seq(tac: &Syntax) -> Option<Syntax> {
    if syntax::is_of_kind(tac, CDOT.get())
        && syntax::is_of_kind(&syntax::arg(tac, 0), CDOT_TK.get())
        && syntax::is_of_kind(&syntax::arg(tac, 1), TACTIC_SEQ.get())
    {
        Some(syntax::arg(tac, 1))
    } else {
        None
    }
}

/// `isCDotTac tac`.
fn is_cdot_tac(tac: &TSyntax) -> bool {
    cdot_seq(raw(tac)).is_some()
}

/// `appendSeq tacs tac`: `tacs` with `tac`, or with the tactics of a `(tacs)` or `· tacs` without
/// nested `·`.
fn append_seq(tacs: &[TSyntax], tac: &TSyntax) -> Vec<TSyntax> {
    let stx = raw(tac);
    if syntax::is_of_kind(stx, PAREN.get())
        && syntax::is_of_kind(&syntax::arg(stx, 1), TACTIC_SEQ.get())
    {
        if let Some(tacs2) = get_tac_seq_elems_q(&syntax::arg(stx, 1)) {
            return tacs.iter().cloned().chain(tacs2).collect();
        }
    } else if let Some(tseq) = cdot_seq(stx) {
        if let Some(tacs2) = get_tac_seq_elems_q(&tseq) {
            if !tacs2.iter().any(is_cdot_tac) {
                return tacs.iter().cloned().chain(tacs2).collect();
            }
        }
    }
    let mut r = tacs.to_vec();
    r.push(tac.clone());
    r
}

/// `mkSeq tacs terminal`: the tactics without `skip`/`done` as one tactic: `done`/`skip` when
/// none is left, `· tacs` (terminal) or `(tacs)`.
fn mk_seq(c: &mut CoreM<'_>, tacs: &[TSyntax], terminal: bool) -> CoreResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node};
    let tacs = filter_skip_done(tacs);
    let i = ref_info(c);
    if tacs.is_empty() {
        return Ok(tsyntax(if terminal {
            node(&i, TACTIC_DONE.get(), vec![atom(&i, "done")])
        } else {
            node(&i, TACTIC_SKIP.get(), vec![atom(&i, "skip")])
        }));
    }
    if tacs.len() == 1 {
        return Ok(tacs[0].clone());
    }
    Ok(tsyntax(if terminal {
        node(
            &i,
            CDOT.get(),
            vec![
                node(&i, CDOT_TK.get(), vec![atom(&i, "·")]),
                tactic_seq_1_indented(&i, &tacs),
            ],
        )
    } else {
        node(
            &i,
            PAREN.get(),
            vec![
                atom(&i, "("),
                tactic_seq_1_indented(&i, &tacs),
                atom(&i, ")"),
            ],
        )
    }))
}

/// `evalSuggestAtomic tac`: runs `tac`; `skip` when it left the goals unchanged.
fn eval_suggest_atomic(t: &mut TacticM<'_>, tac: &TSyntax) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node};
    let goals = t.get_goals();
    crate::tactic::elab::tactic::basic::eval_tactic(t, raw(tac).clone())?;
    let goals2 = t.get_goals();
    if goals.iter().eq(goals2.iter()) {
        let i = ref_info(meta(t).inner());
        Ok(tsyntax(node(&i, TACTIC_SKIP.get(), vec![atom(&i, "skip")])))
    } else {
        Ok(tac.clone())
    }
}

/// An optional piece of a quotation pattern: `none` for an empty node, the node's argument
/// otherwise (`None` outside when the node has another shape, the pattern failing).
fn opt1(stx: &Syntax) -> Option<Option<Syntax>> {
    if syntax::is_none(stx) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        stx.clone(),
        &lean_obj::Nat::small(1),
    ) {
        Some(Some(syntax::arg(stx, 0)))
    } else {
        None
    }
}

/// `$[[$args,*]]?` inline (`[`, args, `]` in a null node): the arguments with their separators.
fn inline_args(stx: &Syntax) -> Option<Option<Syntax>> {
    if syntax::is_none(stx) {
        Some(None)
    } else if slean_init::core_data::init::prelude::syntax_matches_null(
        stx.clone(),
        &lean_obj::Nat::small(3),
    ) {
        Some(Some(syntax::arg(stx, 1)))
    } else {
        None
    }
}

/// The empty null node an omitted optional piece of a quotation pattern must be.
fn absent(stx: &Syntax) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &lean_obj::Nat::small(0))
}

/// `$[only%$only]?`: the `only` atom at the user's token.
fn only_node(i: &lean_types::init::prelude::SourceInfo, only: &Option<Syntax>) -> Syntax {
    use crate::tactic_meta::quote::{atom, info, null_node};
    null_node(i, only.iter().map(|tok| atom(&info(tok), "only")).collect())
}

/// `$[[$args,*]]?` built inline: `[`, the arguments with their separators, `]`.
fn args_inline_node(i: &lean_types::init::prelude::SourceInfo, args: &Option<Syntax>) -> Syntax {
    use crate::tactic_meta::quote::{atom, null_node};
    match args {
        Some(a) => null_node(
            i,
            vec![
                atom(i, "["),
                null_node(i, syntax::args(a).iter().cloned().collect()),
                atom(i, "]"),
            ],
        ),
        None => null_node(i, vec![]),
    }
}

/// `grindTraceToGrind tac`: `grind? cfg only? [params]?` as `grind cfg only? [params]?`.
fn grind_trace_to_grind(t: &mut TacticM<'_>, tac: &TSyntax) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let stx = raw(tac);
    let matched = (|| {
        if !syntax::is_of_kind(stx, GRIND_TRACE.get()) {
            return None;
        }
        let config = syntax::arg(stx, 1);
        if !syntax::is_of_kind(&config, OPT_CONFIG.get()) {
            return None;
        }
        let only = opt1(&syntax::arg(stx, 2))?;
        let params = inline_args(&syntax::arg(stx, 3))?;
        Some((config, only, params))
    })();
    let Some((config, only, params)) = matched else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let i = ref_info(meta(t).inner());
    Ok(tsyntax(node(
        &i,
        GRIND.get(),
        vec![
            atom(&i, "grind"),
            config,
            only_node(&i, &only),
            args_inline_node(&i, &params),
            null_node(&i, vec![]),
        ],
    )))
}

/// `simpTraceToSimp tac`: `simp? cfg only? [args]? loc?` as `simp cfg only? [args]? loc?`.
fn simp_trace_to_simp(t: &mut TacticM<'_>, tac: &TSyntax) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let stx = raw(tac);
    let matched = (|| {
        if !syntax::is_of_kind(stx, SIMP_TRACE.get()) || !absent(&syntax::arg(stx, 1)) {
            return None;
        }
        let rest = syntax::arg(stx, 2);
        if !syntax::is_of_kind(&rest, SIMP_TRACE_ARGS_REST.get()) {
            return None;
        }
        let config = syntax::arg(&rest, 0);
        if !syntax::is_of_kind(&config, OPT_CONFIG.get()) || !absent(&syntax::arg(&rest, 1)) {
            return None;
        }
        let only = opt1(&syntax::arg(&rest, 2))?;
        let args_stx = syntax::arg(&rest, 3);
        let args = if syntax::is_none(&args_stx) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            args_stx.clone(),
            &lean_obj::Nat::small(1),
        ) {
            let a = syntax::arg(&args_stx, 0);
            if !syntax::is_of_kind(&a, SIMP_ARGS.get()) {
                return None;
            }
            Some(syntax::arg(&a, 1))
        } else {
            return None;
        };
        let loc = opt1(&syntax::arg(&rest, 4))?;
        Some((config, only, args, loc))
    })();
    let Some((config, only, args, loc)) = matched else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let i = ref_info(meta(t).inner());
    Ok(tsyntax(node(
        &i,
        SIMP.get(),
        vec![
            atom(&i, "simp"),
            config,
            null_node(&i, vec![]),
            only_node(&i, &only),
            args_inline_node(&i, &args),
            null_node(&i, loc.into_iter().collect()),
        ],
    )))
}

/// `checkTerminalGoals`: in a terminal `try?` context, every goal must be solved.
fn check_terminal_goals(t: &mut TacticM<'_>, ctx: &TryCtx) -> TacticResult<()> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if ctx.terminal() && t.get_goals().iter().next().is_some() {
        return crate::tactic::meta::tactic::util::throw_error(
            meta(t),
            crate::core::rt::message::of_str("unsolved goals"),
        );
    }
    Ok(())
}

/// `isSorry tac`.
fn is_sorry(tac: &TSyntax) -> bool {
    syntax::is_of_kind(raw(tac), TACTIC_SORRY.get())
}

/// `filterSorry s`: without `sorry`.
fn filter_sorry(s: &[TSyntax]) -> Vec<TSyntax> {
    s.iter().filter(|t| !is_sorry(t)).cloned().collect()
}

/// `removeDuplicates s`, keeping the first occurrence of each.
fn remove_duplicates(s: &[TSyntax]) -> Vec<TSyntax> {
    let mut r: Vec<TSyntax> = Vec::new();
    for t in s {
        if !contains(&r, t) {
            r.push(t.clone());
        }
    }
    r
}

/// `getSuggestionsCore tac`.
fn get_suggestions_core(tac: &TSyntax) -> Vec<TSyntax> {
    let tacs = get_suggestion_of_tactic(tac);
    let tacs = filter_sorry(&tacs);
    remove_duplicates(&tacs)
}

/// `getTacsSolvedAll tacs2`: the tactics that solved every subgoal.
fn get_tacs_solved_all(tacs2: &[Vec<TSyntax>]) -> Vec<TSyntax> {
    let Some(first) = tacs2.first() else {
        return Vec::new();
    };
    let mut r = Vec::new();
    for tac2 in first {
        if tacs2[1..].iter().all(|ts| contains(ts, tac2)) {
            r.push(tac2.clone());
        }
    }
    r
}

/// `eraseTacs tacss tacs`: `tacss` without the tactics of `tacs`.
fn erase_tacs(tacss: &[Vec<TSyntax>], tacs: &[TSyntax]) -> Vec<Vec<TSyntax>> {
    tacss
        .iter()
        .map(|ts| ts.iter().filter(|t| !contains(tacs, t)).cloned().collect())
        .collect()
}

/// `getKindsSolvedAll tacss`: the tactic kinds that solved every subgoal.
fn get_kinds_solved_all(tacss: &[Vec<TSyntax>]) -> Vec<Name> {
    let Some(first) = tacss.first() else {
        return Vec::new();
    };
    let mut r = Vec::new();
    for tacs0 in first {
        let k = syntax::kind(raw(tacs0));
        if tacss[1..].iter().all(|tacs| {
            tacs.iter()
                .any(|tac| crate::tactic::calls::name_beq(&syntax::kind(raw(tac)), &k))
        }) {
            r.push(k);
        }
    }
    r
}

/// `stx[i]?`.
fn arg_q(stx: &Syntax, i: usize) -> Option<Syntax> {
    if i < syntax::num_args(stx) {
        Some(syntax::arg(stx, i))
    } else {
        None
    }
}

/// `configHasSuggestionsOrLocals config`: whether the configuration has `+suggestions` or
/// `+locals`.
fn config_has_suggestions_or_locals(config: &TSyntax) -> bool {
    // `optConfig`: (Tactic.optConfig [configItem1, configItem2, ...]); its argument is the null
    // node of the items.
    let Some(node) = arg_q(raw(config), 0) else {
        return false;
    };
    syntax::args(&node).iter().any(|config_item| {
        let Some(pos_config_item) = arg_q(config_item, 0) else {
            return false;
        };
        let Some(ident) = arg_q(&pos_config_item, 1) else {
            return false;
        };
        let id =
            slean_init::core_data::init::prelude::name_erase_macro_scopes(&syntax::get_id(&ident));
        syntax::is_of_kind(&pos_config_item, POS_CONFIG_ITEM.get())
            && (crate::tactic::calls::name_beq(&id, SUGGESTIONS.get())
                || crate::tactic::calls::name_beq(&id, LOCALS.get()))
    })
}

/// `getEvalFns kind`: the `try?` handlers registered for `kind`.
fn get_eval_fns(c: &mut CoreM<'_>, kind: &Name) -> List<AttributeEntry<lean_obj::Obj>> {
    crate::env::keyed_decls_attribute::get_entries(
        crate::lean_globals::lean::elab::tactic::r#try::TRY_TACTIC_ELAB_ATTRIBUTE.get(),
        c.env(),
        kind,
    )
}

/// `mergeParams ps1 ps2`: `ps1`, then the elements of `ps2` not in it.
fn merge_params(ps1: &[Syntax], ps2: &[Syntax]) -> Vec<Syntax> {
    let mut r = ps1.to_vec();
    for p in ps2 {
        if !r
            .iter()
            .any(|x| slean_init::core_data::init::meta::defs::syntax_struct_eq(x, p))
        {
            r.push(p.clone());
        }
    }
    r
}

/// `mergeSimp? tac1 tac2`: one `simp` with both parameter lists, when the calls differ only there.
fn merge_simp_q(tac1: &TSyntax, tac2: &TSyntax) -> Option<TSyntax> {
    let empty = LArray::new();
    if !tsyntax_beq(
        &crate::tactic::elab::tactic::simp::exports::set_simp_params(tac1.clone(), &empty),
        &crate::tactic::elab::tactic::simp::exports::set_simp_params(tac2.clone(), &empty),
    ) {
        return None;
    }
    let ps1: Vec<Syntax> = crate::tactic::elab::tactic::simp::exports::get_simp_params(tac1)
        .iter()
        .cloned()
        .collect();
    let ps2: Vec<Syntax> = crate::tactic::elab::tactic::simp::exports::get_simp_params(tac2)
        .iter()
        .cloned()
        .collect();
    Some(crate::tactic::elab::tactic::simp::exports::set_simp_params(
        tac1.clone(),
        &LArray::from_vec(merge_params(&ps1, &ps2)),
    ))
}

/// `mergeGrind? tac1 tac2`.
fn merge_grind_q(tac1: &TSyntax, tac2: &TSyntax) -> Option<TSyntax> {
    let empty = LArray::new();
    if !tsyntax_beq(
        &crate::tactic_meta::grind_elab::main_::set_grind_params(tac1.clone(), &empty),
        &crate::tactic_meta::grind_elab::main_::set_grind_params(tac2.clone(), &empty),
    ) {
        return None;
    }
    let ps1: Vec<Syntax> = crate::tactic_meta::grind_elab::main_::get_grind_params(tac1)
        .iter()
        .cloned()
        .collect();
    let ps2: Vec<Syntax> = crate::tactic_meta::grind_elab::main_::get_grind_params(tac2)
        .iter()
        .cloned()
        .collect();
    Some(crate::tactic_meta::grind_elab::main_::set_grind_params(
        tac1.clone(),
        &LArray::from_vec(merge_params(&ps1, &ps2)),
    ))
}

/// `merge? tac1 tac2`.
fn merge_q(tac1: &TSyntax, tac2: &TSyntax) -> Option<TSyntax> {
    let k = syntax::kind(raw(tac1));
    if crate::tactic::calls::name_beq(&k, SIMP.get()) {
        merge_simp_q(tac1, tac2)
    } else if crate::tactic::calls::name_beq(&k, GRIND.get()) {
        merge_grind_q(tac1, tac2)
    } else {
        None
    }
}

/// `isOnlyAndNonOnly tacs2`: whether `tacs2`, all of one kind, mixes `simp only` with `simp`
/// (or `grind only` with `grind`), a suboptimal combination.
fn is_only_and_non_only(tacs2: &[TSyntax]) -> bool {
    use crate::tactic_meta::grind_elab::main_::is_grind_only;
    let Some(first) = tacs2.first() else {
        return false;
    };
    let k = syntax::kind(raw(first));
    if !tacs2
        .iter()
        .all(|t| crate::tactic::calls::name_beq(&syntax::kind(raw(t)), &k))
    {
        return false;
    }
    if crate::tactic::calls::name_beq(&k, SIMP.get()) {
        tacs2
            .iter()
            .any(|t| crate::tactic::elab::tactic::simp::exports::is_simp_only(t.clone()))
            && tacs2
                .iter()
                .any(|t| !crate::tactic::elab::tactic::simp::exports::is_simp_only(t.clone()))
    } else if crate::tactic::calls::name_beq(&k, GRIND.get()) {
        tacs2.iter().any(|t| is_grind_only(t.clone()))
            && tacs2.iter().any(|t| !is_grind_only(t.clone()))
    } else {
        false
    }
}

/// `$tac1 <;> $tac2`.
fn seq_focus(i: &lean_types::init::prelude::SourceInfo, tac1: &TSyntax, tac2: &TSyntax) -> TSyntax {
    use crate::tactic_meta::quote::{atom, node};
    tsyntax(node(
        i,
        SEQ_FOCUS.get(),
        vec![raw(tac1).clone(), atom(i, "<;>"), raw(tac2).clone()],
    ))
}

/// `· $elems` with the given `tacticSeq1Indented` elements (tactics and separators).
fn cdot_with(i: &lean_types::init::prelude::SourceInfo, elems: Vec<Syntax>) -> TSyntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    tsyntax(node(
        i,
        CDOT.get(),
        vec![
            node(i, CDOT_TK.get(), vec![atom(i, "·")]),
            node(
                i,
                TACTIC_SEQ.get(),
                vec![node(
                    i,
                    TACTIC_SEQ1_INDENTED.get(),
                    vec![null_node(i, elems)],
                )],
            ),
        ],
    ))
}

/// `mergeAll? tacs`: the tactics (all of one kind) merged into one, under `config.merge`.
fn merge_all_q(ctx: &TryCtx, tacs: &[TSyntax]) -> Option<TSyntax> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if !ctx.config().merge() || tacs.is_empty() {
        return None;
    }
    let k0 = syntax::kind(raw(&tacs[0]));
    if tacs.iter().any(|t| syntax::kind(raw(t)) != k0) {
        return None;
    }
    let mut tac = tacs[0].clone();
    for t in &tacs[1..] {
        tac = merge_q(&tac, t)?;
    }
    Some(tac)
}

/// `mkChainResult tac1 tacss2`: the `tac1 <;> tac2` (or `· tac1` with one tactic per goal)
/// suggestions from the suggestions for each goal `tac1` produced.
fn mk_chain_result(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac1: &TSyntax,
    tacss2: &[TSyntax],
) -> TacticResult<TSyntax> {
    use crate::core::rt::message::{indent_d, of_str, of_syntax};
    use crate::core::rt::trace::{add_trace, is_tracing_enabled_for};
    let tacss2: Vec<Vec<TSyntax>> = tacss2.iter().map(get_suggestions_core).collect();
    if is_tracing_enabled_for(meta(t).inner(), TRY_DEBUG.get()) {
        add_trace(
            meta(t),
            TRY_DEBUG.get(),
            m!("mkChainResultCore tac1", indent_d(of_syntax(raw(tac1)))),
        )?;
        let mut i: u64 = 0;
        for tacs2 in &tacss2 {
            i += 1;
            add_trace(
                meta(t),
                TRY_DEBUG.get(),
                m!("goal #", of_str(&i.to_string()), " tactics"),
            )?;
            for tac2 in tacs2 {
                add_trace(meta(t), TRY_DEBUG.get(), m!("  ", of_syntax(raw(tac2)), ""))?;
            }
        }
        add_trace(meta(t), TRY_DEBUG.get(), of_str("mkChainResult -----"))?;
    }
    let mut acc: Vec<TSyntax> = Vec::new();
    let solved_all = get_tacs_solved_all(&tacss2);
    for tac2 in &solved_all {
        let i = ref_info(meta(t).inner());
        acc.push(seq_focus(&i, tac1, tac2));
    }
    // Mixed solutions using tactics in `solvedAll` are suboptimal.
    let tacss2 = erase_tacs(&tacss2, &solved_all);
    if is_tracing_enabled_for(meta(t).inner(), TRY_DEBUG_CHAIN.get()) {
        let kinds: Vec<MessageData> = get_kinds_solved_all(&tacss2)
            .iter()
            .map(crate::core::rt::message::of_name)
            .collect();
        let kinds = crate::data::vocab::message::message_of_list(List::from_vec(kinds));
        add_trace(meta(t), TRY_DEBUG_CHAIN.get(), m!("kinds: ", kinds, ""))?;
    }
    let kinds = get_kinds_solved_all(&tacss2);
    for k in &kinds {
        mk_chain_result_go(t, ctx, tac1, &tacss2, 0, &mut Vec::new(), Some(k), &mut acc)?;
    }
    let tacss2: Vec<Vec<TSyntax>> = tacss2
        .iter()
        .map(|s| {
            s.iter()
                .filter(|tac| !kinds.contains(&syntax::kind(raw(tac))))
                .cloned()
                .collect()
        })
        .collect();
    if (!acc.is_empty() && tacss2.iter().all(|s| !s.is_empty()))
        || (acc.is_empty() && tacss2.iter().any(|s| !s.is_empty()))
    {
        mk_chain_result_go(t, ctx, tac1, &tacss2, 0, &mut Vec::new(), None, &mut acc)?;
    }
    mk_try_suggestions(t, &acc)
}

/// `mkChainResult.go tacss2 i acc kind?`: every combination of one suggestion per goal (of kind
/// `kind?` when given), `sorry` for a goal without one, into the state `out`.
#[allow(clippy::too_many_arguments)]
fn mk_chain_result_go(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac1: &TSyntax,
    tacss2: &[Vec<TSyntax>],
    i: usize,
    acc: &mut Vec<TSyntax>,
    kind_q: Option<&Name>,
    out: &mut Vec<TSyntax>,
) -> TacticResult<()> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    use lean_types::init::r#try::ConfigApi as _;
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if ctx
        .config()
        .max()
        .to_small()
        .is_some_and(|max| out.len() > max)
    {
        return Ok(());
    }
    if i < tacss2.len() {
        if tacss2[i].is_empty() {
            let inf = ref_info(meta(t).inner());
            acc.push(tsyntax(node(
                &inf,
                TACTIC_SORRY.get(),
                vec![atom(&inf, "sorry")],
            )));
            let r = mk_chain_result_go(t, ctx, tac1, tacss2, i + 1, acc, kind_q, out);
            acc.pop();
            r?;
        } else {
            for tac in &tacss2[i] {
                if let Some(kind) = kind_q {
                    if syntax::kind(raw(tac)) != *kind {
                        continue;
                    }
                }
                acc.push(tac.clone());
                let r = mk_chain_result_go(t, ctx, tac1, tacss2, i + 1, acc, kind_q, out);
                acc.pop();
                r?;
            }
        }
        return Ok(());
    }
    let tacs2: Vec<TSyntax> = acc.clone();
    if kind_q.is_some() && is_only_and_non_only(&tacs2) {
        return Ok(());
    }
    let tac = if let Some(tac2) = merge_all_q(ctx, &tacs2) {
        let inf = ref_info(meta(t).inner());
        seq_focus(&inf, tac1, &tac2)
    } else {
        let mut bullets = Vec::with_capacity(tacs2.len());
        for tac2 in &tacs2 {
            let inf = ref_info(meta(t).inner());
            bullets.push(raw(&cdot_with(&inf, vec![raw(tac2).clone()])).clone());
        }
        let inf = ref_info(meta(t).inner());
        // `SepArray.ofElems ""`: the separators are `mkNullNode`.
        let sep = slean_init::core_data::init::meta::defs::mk_sep_array(
            &LArray::from_vec(bullets),
            slean_init::core_data::init::prelude::mk_null_node(LArray::new()),
        );
        let mut elems = vec![raw(tac1).clone(), null_node(&inf, vec![])];
        elems.extend(sep.iter().cloned());
        cdot_with(&inf, elems)
    };
    out.push(tac);
    Ok(())
}

/// `TacticResult α` (`EStateM.Result Exception SavedState α`) as Rust has it.
pub(crate) type TryResult<A> =
    Result<(A, TacticSavedState), (lean_types::lean::exception::Exception, TacticSavedState)>;

/// `observing x`: runs `x`, then restores the state (with the info trees); returns `x`'s result
/// or exception with the state it ended in. Interrupts and runtime exceptions propagate.
pub(crate) fn observing<A>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<A>,
) -> TacticResult<TryResult<A>> {
    use lean_obj::except::LeanException;
    let s = t.save_state()?;
    match x(t) {
        Ok(e) => {
            let s_new = t.save_state()?;
            t.restore(&s, true)?;
            Ok(Ok((e, s_new)))
        }
        Err(ex) if !(LeanException::is_interrupt(&ex) || LeanException::is_runtime(&ex)) => {
            let s_new = t.save_state()?;
            t.restore(&s, true)?;
            Ok(Err((ex, s_new)))
        }
        Err(ex) => Err(ex),
    }
}

/// `withCandidateLimits x`: a candidate tactic with its own resource limits: the `maxHeartbeats`
/// recorded at `try?`'s start with a fresh budget, and a runtime exception (heartbeats, maximum
/// recursion depth) turned into a regular error, so that `try?` moves on to the next candidate.
pub(crate) fn with_candidate_limits<R>(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use crate::tactic::runtime::TacticCtxOps;
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    let original = ctx.original_max_heartbeats().clone();
    let core_ctx = meta(t).inner().ctx().clone();
    let cold = core_ctx.to_cold().clone().with_max_heartbeats(original);
    let core_ctx = crate::core::rt::core_m::copy_of(&core_ctx).with_to_cold(cold);
    let r = t.with_core_ctx_tactic(&core_ctx, |t| {
        // `withCurrHeartbeats`
        let hb = crate::core::rt::imports::get_num_heartbeats();
        let c = meta(t).inner().ctx().clone();
        let cold = c.to_cold().clone().with_init_heartbeats(hb);
        let c = crate::core::rt::core_m::copy_of(&c).with_to_cold(cold);
        t.with_core_ctx_tactic(&c, x)
    });
    match r {
        Err(ex) if crate::env::core_m::is_runtime(ex.clone()) => {
            crate::tactic::meta::tactic::util::throw_error(
                meta(t),
                m!(
                    "tactic exceeded a resource limit:",
                    crate::core::rt::message::indent_d(
                        crate::core::rt::imports::exception_to_message_data(ex)
                    )
                ),
            )
        }
        r => r,
    }
}

/// `trace[try.debug] msg`.
fn trace_try_debug(t: &mut TacticM<'_>, msg: impl FnOnce() -> MessageData) -> TacticResult<()> {
    if crate::core::rt::trace::is_tracing_enabled_for(meta(t).inner(), TRY_DEBUG.get()) {
        crate::core::rt::trace::add_trace(meta(t), TRY_DEBUG.get(), msg())?;
    }
    Ok(())
}

/// The `grind? cfg only? [params]?` pattern: the config.
fn match_grind_trace(stx: &Syntax) -> Option<Syntax> {
    if !syntax::is_of_kind(stx, GRIND_TRACE.get()) {
        return None;
    }
    let config = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&config, OPT_CONFIG.get()) {
        return None;
    }
    opt1(&syntax::arg(stx, 2))?;
    inline_args(&syntax::arg(stx, 3))?;
    Some(config)
}

/// `evalSuggestGrindTrace tac`: `grind?` in `try?`: `grind`, or (under `config.only`) the
/// `grind only` calls it reports.
fn eval_suggest_grind_trace(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    with_candidate_limits(t, ctx, |t| {
        let Some(config_stx) = match_grind_trace(raw(tac)) else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        };
        let only = ctx.config().only();
        let mvar_id = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
        let saved = {
            use crate::tactic::runtime::TacticOps as _;
            t.save_state()?
        };
        let tacs = crate::tactic_meta::grind_elab::main_::eval_grind_trace_core(
            t,
            raw(tac).clone(),
            only,
            false,
            false,
        )?;
        let tacs: Vec<TSyntax> = tacs.iter().cloned().collect();
        let tac = grind_trace_to_grind(t, tac)?;
        trace_try_debug(t, || crate::core::rt::message::of_str("`grind` succeeded"))?;
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::nil())?;
        for tac1 in &tacs {
            trace_try_debug(t, || {
                m!(">> ", crate::core::rt::message::of_syntax(raw(tac1)), "")
            })?;
        }
        if only {
            let tacs: Vec<TSyntax> = crate::tactic_meta::grind_elab::main_::filter_closing_tactics(
                t,
                saved,
                mvar_id,
                &LArray::from_vec(tacs),
                false,
            )?
            .iter()
            .cloned()
            .collect();
            // With `+suggestions`, only the `only` version, not the original.
            if config_has_suggestions_or_locals(&tsyntax(config_stx)) && !tacs.is_empty() {
                mk_try_suggestions(t, &tacs)
            } else {
                let mut all = vec![tac];
                all.extend(tacs);
                mk_try_suggestions(t, &all)
            }
        } else {
            Ok(tac)
        }
    })
}

/// `evalSuggestSimpTrace tac`: `simp?` in `try?`: `simp`, or (under `config.only`) also its
/// `simp only` call.
fn eval_suggest_simp_trace(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    use lean_types::lean::meta::tactic::simp::types::StatsApi;
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    t.with_mvar_context_tactic(&g, |t| {
        // `(tactic| simp? $configStx:optConfig $[only%$only]? $[[$args,*]]? $(loc)?)`
        let stx = raw(tac);
        let matched = (|| {
            if !syntax::is_of_kind(stx, SIMP_TRACE.get()) || !absent(&syntax::arg(stx, 1)) {
                return None;
            }
            let rest = syntax::arg(stx, 2);
            if !syntax::is_of_kind(&rest, SIMP_TRACE_ARGS_REST.get()) {
                return None;
            }
            let config = syntax::arg(&rest, 0);
            if !syntax::is_of_kind(&config, OPT_CONFIG.get()) || !absent(&syntax::arg(&rest, 1)) {
                return None;
            }
            opt1(&syntax::arg(&rest, 2))?;
            let args_stx = syntax::arg(&rest, 3);
            if !syntax::is_none(&args_stx) {
                if !slean_init::core_data::init::prelude::syntax_matches_null(
                    args_stx.clone(),
                    &lean_obj::Nat::small(1),
                ) || !syntax::is_of_kind(&syntax::arg(&args_stx, 0), SIMP_ARGS.get())
                {
                    return None;
                }
            }
            let loc = opt1(&syntax::arg(&rest, 4))?;
            Some((config, loc))
        })();
        let Some((config_stx, loc)) = matched else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        };
        with_candidate_limits(t, ctx, |t| {
            let tac = simp_trace_to_simp(t, tac)?;
            let r = crate::tactic::elab::tactic::simp::exports::mk_simp_context(
                t,
                raw(&tac),
                false,
                lean_types::lean::elab::tactic::simp::SimpKind::from_repr(0),
                false,
                lean_obj::Value::into_obj(super::simp_trace::get_simp_theorems_pap()),
            )?;
            let loc = match &loc {
                Some(l) => crate::tactic::elab::tactic::location::exports::expand_location(l),
                None => {
                    use lean_types::lean::elab::tactic::location::{Location, LocationApi as _};
                    Location::targets(LArray::new(), true)
                }
            };
            let stats = crate::tactic::elab::tactic::simp::exports::simp_location(
                t,
                r.ctx().clone(),
                r.simprocs().clone(),
                lean_types::Option::none(),
                loc,
            )?;
            trace_try_debug(t, || crate::core::rt::message::of_str("`simp` succeeded"))?;
            check_terminal_goals(t, ctx)?;
            if ctx.config().only() {
                let tac2 =
                    super::simp_trace::mk_simp_call_stx(meta(t), raw(&tac), stats.used_theorems())?;
                if config_has_suggestions_or_locals(&tsyntax(config_stx.clone())) {
                    mk_try_suggestions(t, &[tac2])
                } else {
                    mk_try_suggestions(t, &[tac, tac2])
                }
            } else {
                Ok(tac)
            }
        })
    })
}

/// `evalSuggestSimpAllTrace tac`: `simp_all?` in `try?`.
fn eval_suggest_simp_all_trace(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    use lean_types::lean::meta::tactic::simp::types::StatsApi;
    // `(tactic| simp_all? $[!%$_bang]? $configStx:optConfig $(_discharger)? $[only%$_only]? $[[$_args,*]]?)`
    let stx = raw(tac);
    let matched = (|| {
        if !syntax::is_of_kind(stx, SIMP_ALL_TRACE.get()) {
            return None;
        }
        opt1(&syntax::arg(stx, 1))?;
        let rest = syntax::arg(stx, 2);
        if !syntax::is_of_kind(&rest, SIMP_ALL_TRACE_ARGS_REST.get()) {
            return None;
        }
        let config = syntax::arg(&rest, 0);
        if !syntax::is_of_kind(&config, OPT_CONFIG.get()) {
            return None;
        }
        opt1(&syntax::arg(&rest, 1))?;
        let only = opt1(&syntax::arg(&rest, 2))?;
        let args_stx = syntax::arg(&rest, 3);
        let args = if syntax::is_none(&args_stx) {
            None
        } else if slean_init::core_data::init::prelude::syntax_matches_null(
            args_stx.clone(),
            &lean_obj::Nat::small(1),
        ) {
            let a = syntax::arg(&args_stx, 0);
            if !syntax::is_of_kind(&a, DSIMP_ARGS.get()) {
                return None;
            }
            Some(syntax::arg(&a, 1))
        } else {
            return None;
        };
        Some((config, only, args))
    })();
    let Some((config_stx, only, args)) = matched else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    t.with_mvar_context_tactic(&g, |t| {
        with_candidate_limits(t, ctx, |t| {
            let has_suggestions_or_locals =
                config_has_suggestions_or_locals(&tsyntax(config_stx.clone()));
            // `SimpKind.simpAll` = 1.
            let config = crate::tactic::elab::tactic::simp::exports::elab_simp_config(
                t,
                config_stx.clone(),
                lean_types::lean::elab::tactic::simp::SimpKind::from_repr(1),
            )?;
            let suggestions = {
                use lean_types::init::meta_types::SimpConfigApi;
                use lean_types::lean::elab::tactic::simp::SimpConfigWithOptionsApi;
                config.config().suggestions()
            };
            let args_array =
                super::simp_trace::args_with_suggestions(t, &config, "simp_all", &None)?;
            let tac_for_exec = if suggestions {
                let i = ref_info(meta(t).inner());
                let args = if args_array.is_empty() {
                    null_node(&i, vec![])
                } else {
                    super::simp_trace::args_node(&i, &args_array)
                };
                node(
                    &i,
                    SIMP_ALL.get(),
                    vec![
                        atom(&i, "simp_all"),
                        node(&i, OPT_CONFIG.get(), vec![null_node(&i, vec![])]),
                        null_node(&i, vec![]),
                        null_node(&i, vec![]),
                        args,
                    ],
                )
            } else {
                raw(tac).clone()
            };
            let r = crate::tactic::elab::tactic::simp::exports::mk_simp_context(
                t,
                &tac_for_exec,
                true,
                lean_types::lean::elab::tactic::simp::SimpKind::from_repr(1),
                true,
                lean_obj::Value::into_obj(super::simp_trace::get_simp_theorems_pap()),
            )?;
            let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
            let empty =
                crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                    .get()
                    .clone();
            let (result, stats) = crate::simp::simp_all::simp_all(
                meta(t),
                g,
                r.ctx().clone(),
                r.simprocs().clone(),
                &empty,
            )?;
            match result {
                None => crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::nil())?,
                Some(g) => crate::tactic::elab::tactic::basic::replace_main_goal(
                    t,
                    &List::from_vec(vec![g]),
                )?,
            }
            trace_try_debug(t, || {
                crate::core::rt::message::of_str("`simp_all` succeeded")
            })?;
            check_terminal_goals(t, ctx)?;
            if ctx.config().only() {
                let filtered = super::simp_trace::filter_suggestions_and_locals_from_simp_config(
                    &tsyntax(config_stx.clone()),
                );
                let i = ref_info(meta(t).inner());
                let tac_without_trace = node(
                    &i,
                    SIMP_ALL.get(),
                    vec![
                        atom(&i, "simp_all"),
                        raw(&filtered).clone(),
                        null_node(&i, vec![]),
                        only_node(&i, &only),
                        args_inline_node(&i, &args),
                    ],
                );
                let tac2 = super::simp_trace::mk_simp_call_stx(
                    meta(t),
                    &tac_without_trace,
                    stats.used_theorems(),
                )?;
                if has_suggestions_or_locals {
                    mk_try_suggestions(t, &[tac2])
                } else {
                    mk_try_suggestions(t, &[tac.clone(), tac2])
                }
            } else {
                Ok(tac.clone())
            }
        })
    })
}

/// `withNonTerminal`: the context with `terminal := false`.
fn with_non_terminal(ctx: &TryCtx) -> TryCtx {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    ctx.clone().with_terminal(false)
}

/// `throwError msg` at `TacticM`.
fn throw<R>(t: &mut TacticM<'_>, msg: MessageData) -> TacticResult<R> {
    crate::tactic::meta::tactic::util::throw_error(meta(t), msg)
}

/// `evalSuggest tac` (`@[extern]`, implemented by `evalSuggestImpl`).
fn eval_suggest(t: &mut TacticM<'_>, ctx: &TryCtx, tac: &TSyntax) -> TacticResult<TSyntax> {
    eval_suggest_impl(t, ctx, tac)
}

/// `evalSuggestExact`: `exact?` in `try?`: the `exact` (or `(expose_names; exact)`) of the proof
/// library search finds, validated.
pub fn eval_suggest_exact(t: &mut TacticM<'_>) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let saved_state = t.save_state()?;
    let goals: Vec<lean_types::lean::expr::MVarId> = t.get_goals().iter().cloned().collect();
    let Some((mvar_id, mvar_ids)) = goals.split_first() else {
        return throw(t, crate::core::rt::message::of_str("no goals"));
    };
    let (mvar_id, mvar_ids) = (mvar_id.clone(), mvar_ids.to_vec());
    let g = mvar_id.clone();
    t.with_mvar_context_tactic(&g, |t| {
        let tactic = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
            1,
            |m, args| {
                let goals = List::<lean_types::lean::expr::MVarId>::from_obj(args[0].clone());
                crate::tactic::meta::tactic::library_search::discharger_exports::solve_by_elim(
                    m,
                    List::nil(),
                    false,
                    goals,
                    lean_obj::Nat::small(6),
                    false,
                    false,
                )
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
            },
        );
        let allow_failure = lean_obj::closure::Closure::from_monadic_fn::<
            lean_types::monad::MetaFamily,
        >(1, |_, _| Ok(lean_obj::Obj::boxed(0)));
        let r = crate::tactic::meta::tactic::library_search::exports::library_search(
            meta(t),
            mvar_id.clone(),
            lean_obj::Value::into_obj(tactic),
            lean_obj::Value::into_obj(allow_failure),
            lean_obj::Nat::small(10),
            true,
            false,
        )?;
        if r.get().is_some() {
            return throw(t, crate::core::rt::message::of_str("`exact?` failed"));
        }
        let proof =
            crate::meta::basic::MetaOps::instantiate_mvars(meta(t), Expr::mvar(mvar_id.clone()));
        let proof = crate::data::vocab::expr2::head_beta(proof);
        let tac = if is_expr_accessible(meta(t), &proof)? {
            let stx = crate::pp::delab_basic::entries7::delab_at_meta(meta(t), proof, {
                use slean_rt::containers::TreeMapExt;
                lean_types::lean_std::data::tree_map::basic::TreeMap::empty()
            })?;
            let i = ref_info(meta(t).inner());
            tsyntax(node(
                &i,
                EXACT.get(),
                vec![atom(&i, "exact"), raw(&stx).clone()],
            ))
        } else {
            crate::tactic_meta::meta::tactic::try_this::with_exposed_names(meta(t), |m| {
                let stx = crate::pp::delab_basic::entries7::delab_at_meta(m, proof, {
                    use slean_rt::containers::TreeMapExt;
                    lean_types::lean_std::data::tree_map::basic::TreeMap::empty()
                })?;
                let i = ref_info(m.inner());
                let exact = node(&i, EXACT.get(), vec![atom(&i, "exact"), raw(&stx).clone()]);
                let expose = node(&i, EXPOSE_NAMES.get(), vec![atom(&i, "expose_names")]);
                let seq = node(
                    &i,
                    TACTIC_SEQ.get(),
                    vec![node(
                        &i,
                        TACTIC_SEQ1_INDENTED.get(),
                        vec![null_node(&i, vec![expose, atom(&i, ";"), exact])],
                    )],
                );
                Ok(tsyntax(node(
                    &i,
                    PAREN.get(),
                    vec![atom(&i, "("), seq, atom(&i, ")")],
                )))
            })?
        };
        check_tactic(t, &saved_state, &tac)?;
        t.set_goals(List::from_vec(mvar_ids.clone()));
        Ok(tac)
    })
}

/// `evalSuggestChain tac1 tac2`: `tac1 <;> tac2` in `try?` (terminal positions only).
fn eval_suggest_chain(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac1: &TSyntax,
    tac2: &TSyntax,
) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node};
    use lean_types::init::r#try::ConfigApi as _;
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    crate::tactic::elab::tactic::basic::focus(t, |t| {
        if !ctx.terminal() {
            let msg = m!(
                "invalid `<;>` occurrence in non-terminal position for `try?` script",
                crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(raw(
                    ctx.root()
                )))
            );
            return throw(t, msg);
        }
        let tac1 = eval_suggest(t, &with_non_terminal(ctx), tac1)?;
        let goals = t.get_goals();
        t.set_goals(List::nil());
        let mut tac2s = Vec::new();
        for goal in goals.iter() {
            t.set_goals(List::from_vec(vec![goal.clone()]));
            let tac2b = t.or_else(
                |t| eval_suggest(t, ctx, tac2),
                |t| {
                    if ctx.config().missing() {
                        let i = ref_info(meta(t).inner());
                        Ok(tsyntax(node(
                            &i,
                            TACTIC_SORRY.get(),
                            vec![atom(&i, "sorry")],
                        )))
                    } else {
                        throw(t, crate::core::rt::message::of_str("failed"))
                    }
                },
            )?;
            tac2s.push(tac2b);
        }
        if tac2s.iter().all(is_sorry) {
            return throw(t, crate::core::rt::message::of_str("`<;>` failed"));
        }
        mk_chain_result(t, ctx, &tac1, &tac2s)
    })
}

/// `evalSuggestSeq tacs`: a tactic sequence in `try?`: in terminal position the last tactic's
/// suggestions each after the others' results.
fn eval_suggest_seq(t: &mut TacticM<'_>, ctx: &TryCtx, tacs: &[TSyntax]) -> TacticResult<TSyntax> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if ctx.terminal() {
        let mut result: Vec<TSyntax> = Vec::new();
        let nt = with_non_terminal(ctx);
        for tac in tacs.iter().take(tacs.len().saturating_sub(1)) {
            let r = eval_suggest(t, &nt, tac)?;
            result = append_seq(&result, &r);
        }
        // `tacs.back!` (an empty sequence takes the default, `Syntax.missing`).
        let last = tacs
            .last()
            .cloned()
            .unwrap_or_else(|| tsyntax(syntax::missing()));
        let last = eval_suggest(t, ctx, &last)?;
        let mut suggestions = Vec::new();
        for tac in get_suggestion_of_tactic(&last) {
            suggestions.push(mk_seq(
                meta(t).inner_mut(),
                &append_seq(&result, &tac),
                true,
            )?);
        }
        mk_try_suggestions(t, &suggestions)
    } else {
        let mut r = Vec::with_capacity(tacs.len());
        for tac in tacs {
            r.push(eval_suggest(t, ctx, tac)?);
        }
        Ok(mk_seq(meta(t).inner_mut(), &r, false)?)
    }
}

/// `evalSuggestSeqCore tacs`.
fn eval_suggest_seq_core(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tacs: &[Syntax],
) -> TacticResult<TSyntax> {
    let tacs: Vec<TSyntax> = tacs.iter().map(|s| tsyntax(s.clone())).collect();
    eval_suggest_seq(t, ctx, &tacs)
}

/// `evalSuggestTacticSeq s`.
fn eval_suggest_tactic_seq(t: &mut TacticM<'_>, ctx: &TryCtx, s: &Syntax) -> TacticResult<TSyntax> {
    let Some(tacs) = get_tac_seq_elems_q(s) else {
        return throw(t, crate::core::rt::message::of_str("unexpected sequence"));
    };
    eval_suggest_seq(t, ctx, &tacs)
}

/// `evalSuggestFirst tacs`: the first sequence that works.
fn eval_suggest_first(t: &mut TacticM<'_>, ctx: &TryCtx, tacs: &[Syntax]) -> TacticResult<TSyntax> {
    if tacs.is_empty() {
        return throw(
            t,
            crate::core::rt::message::of_str("`first` expects at least one argument"),
        );
    }
    eval_suggest_first_go(t, ctx, tacs, 0)
}

/// `evalSuggestFirst.go i`.
fn eval_suggest_first_go(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tacs: &[Syntax],
    i: usize,
) -> TacticResult<TSyntax> {
    let seq = tacs.get(i).cloned().unwrap_or_else(syntax::missing);
    if i == tacs.len().saturating_sub(1) {
        eval_suggest_tactic_seq(t, ctx, &seq)
    } else {
        t.or_else(
            |t| eval_suggest_tactic_seq(t, ctx, &seq),
            |t| eval_suggest_first_go(t, ctx, tacs, i + 1),
        )
    }
}

/// `evalSuggestTry tac`: the sequence's suggestion, `skip` when it fails.
fn eval_suggest_try(t: &mut TacticM<'_>, ctx: &TryCtx, tac: &Syntax) -> TacticResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node};
    t.or_else(
        |t| eval_suggest_tactic_seq(t, ctx, tac),
        |t| {
            let i = ref_info(meta(t).inner());
            Ok(tsyntax(node(&i, TACTIC_SKIP.get(), vec![atom(&i, "skip")])))
        },
    )
}

/// `evalSuggestAttemptAll tacs`: every sequence that works, from the first one's state.
fn eval_suggest_attempt_all(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tacs: &[Syntax],
) -> TacticResult<TSyntax> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if !ctx.terminal() {
        let msg = m!(
            "invalid occurrence of `attempt_all` in non-terminal position for `try?` script",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(
                raw(ctx.root())
            ))
        );
        return throw(t, msg);
    }
    eval_suggest_attempt_all_go(t, ctx, tacs, 0, None, Vec::new())
}

/// `evalSuggestAttemptAll.go i saved? acc`.
fn eval_suggest_attempt_all_go(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tacs: &[Syntax],
    i: usize,
    saved_q: Option<TacticSavedState>,
    acc: Vec<TSyntax>,
) -> TacticResult<TSyntax> {
    if i < tacs.len() {
        match observing(t, |t| eval_suggest_tactic_seq(t, ctx, &tacs[i]))? {
            Ok((tac, s)) => {
                trace_try_debug(t, || {
                    m!(
                        "`attempt_all` argument succeeded",
                        crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(
                            raw(&tac)
                        ))
                    )
                })?;
                let saved = saved_q.or(Some(s));
                let acc = append_suggestion(&acc, &tac);
                eval_suggest_attempt_all_go(t, ctx, tacs, i + 1, saved, acc)
            }
            Err(_) => eval_suggest_attempt_all_go(t, ctx, tacs, i + 1, saved_q, acc),
        }
    } else if let Some(saved) = saved_q {
        t.restore(&saved, false)?;
        mk_try_suggestions(t, &acc)
    } else {
        throw(t, crate::core::rt::message::of_str("`attempt_all` failed"))
    }
}

/// The jobs of `attempt_all_par`/`first_par`: each sequence under `withCandidateLimits`, as
/// `TacticM` closures.
/// The jobs run on other threads (`TacticM.par`), so what they capture is marked multi-threaded
/// (`Shared`), as Lean marks a task closure's fields.
fn par_jobs(ctx: &TryCtx, tacs: &[Syntax]) -> List<lean_obj::Obj> {
    List::from_vec(
        tacs.iter()
            .map(|seq| {
                let (ctx, seq) = (
                    lean_obj::Shared::new(ctx.clone()),
                    lean_obj::Shared::new(seq.clone()),
                );
                lean_obj::Value::into_obj(lean_obj::closure::Closure::from_monadic_fn::<
                    lean_types::monad::TacticFamily,
                >(0, move |t, _| {
                    let (ctx, seq) = (ctx.get(), seq.get());
                    with_candidate_limits(t, ctx, |t| eval_suggest_tactic_seq(t, ctx, seq))
                        .map(lean_obj::Value::into_obj)
                        .map_err(lean_obj::Value::into_obj)
                }))
            })
            .collect(),
    )
}

/// `evalSuggestAttemptAllPar tacs`: `attempt_all` with the sequences run in parallel.
fn eval_suggest_attempt_all_par(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tacs: &[Syntax],
) -> TacticResult<TSyntax> {
    use lean_types::ProdApi as _;
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if !ctx.terminal() {
        let msg = m!(
            "invalid occurrence of `attempt_all_par` in non-terminal position for `try?` script",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(
                raw(ctx.root())
            ))
        );
        return throw(t, msg);
    }
    let results: lean_types::List<
        lean_types::init::prelude::Except<
            lean_types::lean::exception::Exception,
            lean_types::Prod<TSyntax, TacticSavedState>,
        >,
    > = ::lean_obj::retype(crate::elab::parallel::tactic_par(t, par_jobs(ctx, tacs))?);
    let mut acc: Vec<TSyntax> = Vec::new();
    let mut first_saved: Option<TacticSavedState> = None;
    for result in results.iter() {
        if let lean_types::init::prelude::ExceptView::Ok { a0: p } = result.view() {
            let (tac, s) = (p.fst().clone(), p.snd().clone());
            trace_try_debug(t, || {
                m!(
                    "`attempt_all_par` argument succeeded",
                    crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(raw(
                        &tac
                    )))
                )
            })?;
            acc = append_suggestion(&acc, &tac);
            if first_saved.is_none() {
                first_saved = Some(s);
            }
        }
    }
    if let Some(saved) = first_saved {
        t.restore(&saved, false)?;
        mk_try_suggestions(t, &acc)
    } else {
        throw(
            t,
            crate::core::rt::message::of_str("`attempt_all_par` failed"),
        )
    }
}

/// `evalSuggestFirstPar tacs`: `first` with the sequences run in parallel.
fn eval_suggest_first_par(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tacs: &[Syntax],
) -> TacticResult<TSyntax> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    if !ctx.terminal() {
        let msg = m!(
            "invalid occurrence of `first_par` in non-terminal position for `try?` script",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(
                raw(ctx.root())
            ))
        );
        return throw(t, msg);
    }
    ::lean_obj::retype_result(crate::elab::parallel::tactic_par_first(
        t,
        par_jobs(ctx, tacs),
        true,
    ))
}

/// `$[| $tacs]*`: the sequences of `first`, `attempt_all`, `attempt_all_par` and `first_par`.
fn alt_seqs(stx: &Syntax, kind: &Name) -> Option<Vec<Syntax>> {
    if !syntax::is_of_kind(stx, kind) {
        return None;
    }
    let mut r = Vec::new();
    for g in syntax::args(&syntax::arg(stx, 1)).iter() {
        if !syntax::is_of_kind(g, GROUP.get()) {
            return None;
        }
        r.push(syntax::arg(g, 1));
    }
    Some(r)
}

/// `evalSuggestChainTac`.
fn eval_suggest_chain_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let stx = raw(tac);
    if !syntax::is_of_kind(stx, SEQ_FOCUS.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    eval_suggest_chain(
        t,
        ctx,
        &tsyntax(syntax::arg(stx, 0)),
        &tsyntax(syntax::arg(stx, 2)),
    )
}

/// `evalSuggestFirstTac`.
fn eval_suggest_first_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let Some(tacs) = alt_seqs(raw(tac), FIRST.get()) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    eval_suggest_first(t, ctx, &tacs)
}

/// `evalSuggestParenTac`.
fn eval_suggest_paren_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let stx = raw(tac);
    if !syntax::is_of_kind(stx, PAREN.get())
        || !syntax::is_of_kind(&syntax::arg(stx, 1), TACTIC_SEQ.get())
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    eval_suggest_tactic_seq(t, ctx, &syntax::arg(stx, 1))
}

/// `evalSuggestTryTac`.
fn eval_suggest_try_tac(t: &mut TacticM<'_>, ctx: &TryCtx, tac: &TSyntax) -> TacticResult<TSyntax> {
    let stx = raw(tac);
    if !syntax::is_of_kind(stx, TACTIC_TRY.get())
        || !syntax::is_of_kind(&syntax::arg(stx, 1), TACTIC_SEQ.get())
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    eval_suggest_try(t, ctx, &syntax::arg(stx, 1))
}

/// `evalSuggestAttemptAllTac`.
fn eval_suggest_attempt_all_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let Some(tacs) = alt_seqs(raw(tac), ATTEMPT_ALL.get()) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    eval_suggest_attempt_all(t, ctx, &tacs)
}

/// `evalSuggestAttemptAllParTac`.
fn eval_suggest_attempt_all_par_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let Some(tacs) = alt_seqs(raw(tac), ATTEMPT_ALL_PAR.get()) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    eval_suggest_attempt_all_par(t, ctx, &tacs)
}

/// `evalSuggestFirstParTac`.
fn eval_suggest_first_par_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let Some(tacs) = alt_seqs(raw(tac), FIRST_PAR.get()) else {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    };
    eval_suggest_first_par(t, ctx, &tacs)
}

/// `evalSuggestSeq1Tac`.
fn eval_suggest_seq1_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
) -> TacticResult<TSyntax> {
    let sep_args =
        slean_init::core_data::init::meta::defs::syntax_get_sep_args(&syntax::arg(raw(tac), 0));
    let tacs: Vec<Syntax> = sep_args.iter().cloned().collect();
    eval_suggest_seq_core(t, ctx, &tacs)
}

/// `evalSuggestExactTac`.
fn eval_suggest_exact_tac(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    _tac: &TSyntax,
) -> TacticResult<TSyntax> {
    with_candidate_limits(t, ctx, eval_suggest_exact)
}

/// `evalSuggestImpl tac` (`evalSuggestCore`): `tac` through its `@[try_tactic]` handlers, or run
/// as an atomic tactic.
fn eval_suggest_impl(t: &mut TacticM<'_>, ctx: &TryCtx, tac: &TSyntax) -> TacticResult<TSyntax> {
    trace_try_debug(t, || {
        m!("", crate::core::rt::message::of_syntax(raw(tac)), "")
    })?;
    let eval_fns = get_eval_fns(meta(t).inner_mut(), &syntax::kind(raw(tac)));
    let eval_fns: Vec<AttributeEntry<lean_obj::Obj>> = eval_fns.iter().cloned().collect();
    if eval_fns.is_empty() {
        let r = with_candidate_limits(t, ctx, |t| eval_suggest_atomic(t, tac))?;
        check_terminal_goals(t, ctx)?;
        return Ok(r);
    }
    let s = t.save_state()?;
    eval_suggest_impl_eval(t, ctx, tac, &s, &eval_fns, Vec::new())
}

/// `evalSuggestImpl.throwExs tac failures`: the last failure, in its state.
fn eval_suggest_impl_throw_exs(
    t: &mut TacticM<'_>,
    tac: &TSyntax,
    failures: &[(lean_types::lean::exception::Exception, TacticSavedState)],
) -> TacticResult<TSyntax> {
    if let Some((ex, state)) = failures.last() {
        t.restore(state, true)?;
        Err(ex.clone())
    } else {
        let msg = m!(
            "unexpected syntax ",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(raw(tac)))
        );
        use crate::tactic::runtime::TacticCtxOps as _;
        t.with_ref_tactic(raw(tac), |t| throw(t, msg))
    }
}

/// `evalSuggestImpl.eval tac s evalFns failures`: the handlers in turn, from state `s`.
fn eval_suggest_impl_eval(
    t: &mut TacticM<'_>,
    ctx: &TryCtx,
    tac: &TSyntax,
    s: &TacticSavedState,
    eval_fns: &[AttributeEntry<lean_obj::Obj>],
    mut failures: Vec<(lean_types::lean::exception::Exception, TacticSavedState)>,
) -> TacticResult<TSyntax> {
    use lean_types::lean::keyed_decls_attribute::AttributeEntryApi as _;
    use lean_types::lean::keyed_decls_attribute::OLeanEntryApi as _;
    let Some((eval_fn, rest)) = eval_fns.split_first() else {
        return eval_suggest_impl_throw_exs(t, tac, &failures);
    };
    let decl_name = eval_fn.to_o_lean_entry().decl_name().clone();
    let value = eval_fn.value().clone();
    use lean_obj::except::LeanException;
    let r = t.try_catch_restore(
        |t| {
            t.with_elaborator(decl_name, |t| {
                use lean_obj::Value as _;
                let f = lean_obj::closure::Closure::from_obj(value);
                f.call(
                    t,
                    vec![
                        lean_obj::Value::into_obj(tac.clone()),
                        lean_obj::Value::into_obj(ctx.clone()),
                    ],
                )
                .map(TSyntax::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
            })
        },
        |_, ex| Err(ex),
    );
    match r {
        Ok(v) => Ok(v),
        Err(ex) if LeanException::is_interrupt(&ex) || LeanException::is_runtime(&ex) => Err(ex),
        Err(ex) => {
            use lean_types::lean::exception::ExceptionView;
            match ex.view() {
                ExceptionView::Error { .. } => {
                    failures.push((ex.clone(), t.save_state()?));
                    t.restore(s, true)?;
                    eval_suggest_impl_eval(t, ctx, tac, s, rest, failures)
                }
                ExceptionView::Internal { .. } => {
                    if crate::elab::exception::is_unsupported_syntax_exception(&ex) {
                        t.restore(s, true)?;
                        eval_suggest_impl_eval(t, ctx, tac, s, rest, failures)
                    } else if crate::elab::exception::is_abort_tactic_exception(&ex) {
                        failures.push((ex.clone(), t.save_state()?));
                        t.restore(s, true)?;
                        eval_suggest_impl_eval(t, ctx, tac, s, rest, failures)
                    } else {
                        Err(ex)
                    }
                }
            }
        }
    }
}

/// `tacticSeq[tacticSeq1Indented[tac]]` with one tactic.
fn seq1(i: &lean_types::init::prelude::SourceInfo, tac: &Syntax) -> Syntax {
    use crate::tactic_meta::quote::{node, null_node};
    node(
        i,
        TACTIC_SEQ.get(),
        vec![node(
            i,
            TACTIC_SEQ1_INDENTED.get(),
            vec![null_node(i, vec![tac.clone()])],
        )],
    )
}

/// `| tac` of `first`-like tactics.
fn alt_group(i: &lean_types::init::prelude::SourceInfo, tac: &Syntax) -> Syntax {
    use crate::tactic_meta::quote::{atom, node};
    node(i, GROUP.get(), vec![atom(i, "|"), seq1(i, tac)])
}

/// `kind tok | tacs*`: `first`, `first_par`, `attempt_all`.
fn alts(
    i: &lean_types::init::prelude::SourceInfo,
    kind: &Name,
    tok: &str,
    tacs: &[Syntax],
) -> Syntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    node(
        i,
        kind,
        vec![
            atom(i, tok),
            null_node(i, tacs.iter().map(|t| alt_group(i, t)).collect()),
        ],
    )
}

/// An identifier as a quotation with `hygiene false` has it: `n` with its text, no scopes.
fn plain_ident(i: &lean_types::init::prelude::SourceInfo, s: &str) -> Syntax {
    let n = Name::str(Name::anonymous(), lean_obj::LString::new(s));
    Syntax::ident(
        i.clone(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(
            lean_obj::LString::new(s),
        ),
        n,
        List::nil(),
    )
}

/// `optConfig` with `+item`s.
fn pos_config(i: &lean_types::init::prelude::SourceInfo, items: &[&str]) -> Syntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    node(
        i,
        OPT_CONFIG.get(),
        vec![null_node(
            i,
            items
                .iter()
                .map(|it| {
                    node(
                        i,
                        CONFIG_ITEM.get(),
                        vec![node(
                            i,
                            POS_CONFIG_ITEM.get(),
                            vec![atom(i, "+"), plain_ident(i, it)],
                        )],
                    )
                })
                .collect(),
        )],
    )
}

/// `toIdent declName`: the shortest unambiguous name for `declName`, avoiding locals.
fn to_ident(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<Syntax> {
    let n = crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
        m, decl_name, false,
    )?;
    Ok(slean_init::core_data::init::meta::defs::mk_ident(n)
        .raw()
        .clone())
}

/// `mkFirstStx tacs`: `first | tacs*` (the tactic itself when there is one).
fn mk_first_stx(c: &mut CoreM<'_>, tacs: &[TSyntax]) -> CoreResult<TSyntax> {
    if tacs.len() == 1 {
        return Ok(tacs[0].clone());
    }
    let i = ref_info(c);
    let tacs: Vec<Syntax> = tacs.iter().map(|t| raw(t).clone()).collect();
    Ok(tsyntax(alts(&i, FIRST.get(), "first", &tacs)))
}

/// `setGrindParams tac params`: `tac` with `[params,*]`.
fn set_grind_params(tac: &TSyntax, params: &[Syntax]) -> TSyntax {
    let none = lean_types::init::prelude::SourceInfo::none();
    let sep = slean_init::core_data::init::meta::defs::mk_sep_array(
        &LArray::from_vec(params.to_vec()),
        Syntax::atom(none.clone(), lean_obj::LString::new(",")),
    );
    let params_stx = vec![
        Syntax::atom(none.clone(), lean_obj::LString::new("[")),
        slean_init::core_data::init::prelude::mk_null_node(sep),
        Syntax::atom(none, lean_obj::LString::new("]")),
    ];
    tsyntax(slean_init::core_data::init::syntax::syntax_set_arg(
        raw(tac).clone(),
        &lean_obj::Nat::small(3),
        slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(params_stx)),
    ))
}

/// `mkGrindEqnParams declNames`: `= declName` for each.
fn mk_grind_eqn_params(m: &mut MetaM<'_>, decl_names: &[Name]) -> MetaResult<Vec<Syntax>> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let mut r = Vec::with_capacity(decl_names.len());
    for d in decl_names {
        let id = to_ident(m, d)?;
        let i = ref_info(m.inner());
        let eq = node(
            &i,
            GRIND_EQ.get(),
            vec![atom(&i, "="), null_node(&i, vec![])],
        );
        let md = node(&i, GRIND_MOD.get(), vec![eq]);
        let lemma = node(&i, GRIND_LEMMA.get(), vec![null_node(&i, vec![md]), id]);
        r.push(node(&i, GRIND_PARAM.get(), vec![lemma]));
    }
    Ok(r)
}

/// `grind?` (no configuration or parameters).
fn grind_trace_plain(i: &lean_types::init::prelude::SourceInfo, config: Syntax) -> Syntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    node(
        i,
        GRIND_TRACE.get(),
        vec![
            atom(i, "grind?"),
            config,
            null_node(i, vec![]),
            null_node(i, vec![]),
        ],
    )
}

/// `mkGrindStx info`: `grind?`, with the equation and unfolding candidates as parameters.
fn mk_grind_stx(m: &mut MetaM<'_>, info: &TryInfo) -> MetaResult<TSyntax> {
    use crate::tactic_meta::quote::{node, null_node};
    use lean_types::lean::meta::tactic::r#try::collect::{OrdSetApi as _, ResultApi as _};
    let i = ref_info(m.inner());
    let grind = tsyntax(grind_trace_plain(
        &i,
        node(&i, OPT_CONFIG.get(), vec![null_node(&i, vec![])]),
    ));
    let mut tacs = vec![grind.clone()];
    if !info.eqn_candidates().elems().is_empty() {
        let names: Vec<Name> = info.eqn_candidates().elems().iter().cloned().collect();
        let params = mk_grind_eqn_params(m, &names)?;
        tacs.push(set_grind_params(&grind, &params));
    }
    if !info.unfold_candidates().elems().is_empty() {
        let names: Vec<Name> = info.unfold_candidates().elems().iter().cloned().collect();
        let params = mk_grind_eqn_params(m, &names)?;
        tacs.push(set_grind_params(&grind, &params));
    }
    Ok(mk_first_stx(m.inner_mut(), &tacs)?)
}

/// `simp? cfg [*]?` as `try?`'s generators write it.
fn simp_trace_stx(i: &lean_types::init::prelude::SourceInfo, config: Syntax, star: bool) -> Syntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let args = if star {
        null_node(
            i,
            vec![node(
                i,
                SIMP_ARGS.get(),
                vec![
                    atom(i, "["),
                    null_node(i, vec![node(i, SIMP_STAR.get(), vec![atom(i, "*")])]),
                    atom(i, "]"),
                ],
            )],
        )
    } else {
        null_node(i, vec![])
    };
    node(
        i,
        SIMP_TRACE.get(),
        vec![
            atom(i, "simp?"),
            null_node(i, vec![]),
            node(
                i,
                SIMP_TRACE_ARGS_REST.get(),
                vec![
                    config,
                    null_node(i, vec![]),
                    null_node(i, vec![]),
                    args,
                    null_node(i, vec![]),
                ],
            ),
        ],
    )
}

/// `mkSimpStx`: `first | simp? | simp? [*] | simp? +arith | simp? +arith [*]`.
fn mk_simp_stx(c: &mut CoreM<'_>) -> CoreResult<TSyntax> {
    use crate::tactic_meta::quote::{node, null_node};
    let i = ref_info(c);
    let plain = || node(&i, OPT_CONFIG.get(), vec![null_node(&i, vec![])]);
    let tacs = vec![
        simp_trace_stx(&i, plain(), false),
        simp_trace_stx(&i, plain(), true),
        simp_trace_stx(&i, pos_config(&i, &["arith"]), false),
        simp_trace_stx(&i, pos_config(&i, &["arith"]), true),
    ];
    Ok(tsyntax(alts(&i, FIRST.get(), "first", &tacs)))
}

/// `mkAtomicWithSuggestionsStx`: `first_par | grind? +suggestions | grind? +locals |
/// grind? +locals +suggestions`.
fn mk_atomic_with_suggestions_stx(c: &mut CoreM<'_>) -> CoreResult<TSyntax> {
    let i = ref_info(c);
    let tacs = vec![
        grind_trace_plain(&i, pos_config(&i, &["suggestions"])),
        grind_trace_plain(&i, pos_config(&i, &["locals"])),
        grind_trace_plain(&i, pos_config(&i, &["locals", "suggestions"])),
    ];
    Ok(tsyntax(alts(&i, FIRST_PAR.get(), "first_par", &tacs)))
}

/// `mkSimpleTacStx`: `first | (attempt_all | rfl | assumption) | solve_by_elim`.
fn mk_simple_tac_stx(c: &mut CoreM<'_>) -> CoreResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let i = ref_info(c);
    let rfl = node(&i, TACTIC_RFL.get(), vec![atom(&i, "rfl")]);
    let assumption = node(&i, ASSUMPTION.get(), vec![atom(&i, "assumption")]);
    let attempt_all = alts(&i, ATTEMPT_ALL.get(), "attempt_all", &[rfl, assumption]);
    let paren = node(
        &i,
        PAREN.get(),
        vec![atom(&i, "("), seq1(&i, &attempt_all), atom(&i, ")")],
    );
    let solve_by_elim = node(
        &i,
        SOLVE_BY_ELIM.get(),
        vec![
            atom(&i, "solve_by_elim"),
            null_node(&i, vec![]),
            node(&i, OPT_CONFIG.get(), vec![null_node(&i, vec![])]),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
        ],
    );
    Ok(tsyntax(alts(
        &i,
        FIRST.get(),
        "first",
        &[paren, solve_by_elim],
    )))
}

/// `(expose_names; tac)`.
fn expose_names_paren(i: &lean_types::init::prelude::SourceInfo, tac: &TSyntax) -> TSyntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let expose = node(i, EXPOSE_NAMES.get(), vec![atom(i, "expose_names")]);
    let seq = node(
        i,
        TACTIC_SEQ.get(),
        vec![node(
            i,
            TACTIC_SEQ1_INDENTED.get(),
            vec![null_node(i, vec![expose, atom(i, ";"), raw(tac).clone()])],
        )],
    );
    tsyntax(node(i, PAREN.get(), vec![atom(i, "("), seq, atom(i, ")")]))
}

/// `fun_induction $e <;> $cont`.
fn fun_induction_stx(
    i: &lean_types::init::prelude::SourceInfo,
    e: Syntax,
    cont: &TSyntax,
) -> TSyntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    let fi = tsyntax(node(
        i,
        FUN_INDUCTION.get(),
        vec![
            atom(i, "fun_induction"),
            e,
            null_node(i, vec![]),
            null_node(i, vec![]),
        ],
    ));
    seq_focus(i, &fi, cont)
}

/// `mkFunIndStx uniques expr cont`: `fun_induction` on the call `expr` (by its function's name when
/// that is unique), then `cont`.
fn mk_fun_ind_stx(
    m: &mut MetaM<'_>,
    uniques: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    expr: &Expr,
    cont: &TSyntax,
) -> MetaResult<TSyntax> {
    let f = crate::data::vocab::expr::const_name_bang(&crate::data::vocab::expr::get_app_fn(expr));
    if crate::data::data::name_map::basic::name_set_contains(uniques, &f) {
        let id = to_ident(m, &f)?;
        let i = ref_info(m.inner());
        return Ok(fun_induction_stx(&i, id, cont));
    }
    let is_accessible = is_expr_accessible(m, expr)?;
    crate::tactic_meta::meta::tactic::try_this::with_exposed_names(m, |m| {
        let stx = crate::pp::delab_basic::entries7::delab_at_meta(m, expr.clone(), {
            use slean_rt::containers::TreeMapExt;
            lean_types::lean_std::data::tree_map::basic::TreeMap::empty()
        })?;
        let i = ref_info(m.inner());
        let tac1 = fun_induction_stx(&i, raw(&stx).clone(), cont);
        if is_accessible {
            Ok(tac1)
        } else {
            let i = ref_info(m.inner());
            let tac2 = expose_names_paren(&i, &tac1);
            Ok(mk_first_stx(m.inner_mut(), &[tac1, tac2])?)
        }
    })
}

/// `mkAllFunIndStx info cont`.
fn mk_all_fun_ind_stx(m: &mut MetaM<'_>, info: &TryInfo, cont: &TSyntax) -> MetaResult<TSyntax> {
    use lean_types::lean::meta::tactic::fun_ind_collect::SeenCallsApi as _;
    use lean_types::lean::meta::tactic::r#try::collect::ResultApi as _;
    let uniques =
        crate::tactic::meta::tactic::fun_ind_collect::seen_calls_uniques(info.fun_ind_candidates());
    let calls: Vec<Expr> = info.fun_ind_candidates().calls().iter().cloned().collect();
    let mut tacs = Vec::with_capacity(calls.len());
    for e in &calls {
        tacs.push(mk_fun_ind_stx(m, &uniques, e, cont)?);
    }
    Ok(mk_first_stx(m.inner_mut(), &tacs)?)
}

/// `mkIndStx cand cont`: `induction` on the candidate, then `cont`.
fn mk_ind_stx(
    m: &mut MetaM<'_>,
    cand: &lean_types::lean::meta::tactic::r#try::collect::InductionCandidate,
    cont: &TSyntax,
) -> MetaResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    use lean_types::lean::meta::tactic::r#try::collect::InductionCandidateApi as _;
    let fvar = Expr::fvar(cand.fvar_id().clone());
    let is_accessible = is_expr_accessible(m, &fvar)?;
    crate::tactic_meta::meta::tactic::try_this::with_exposed_names(m, |m| {
        let stx = crate::pp::delab_basic::entries7::delab_at_meta(m, fvar.clone(), {
            use slean_rt::containers::TreeMapExt;
            lean_types::lean_std::data::tree_map::basic::TreeMap::empty()
        })?;
        let i = ref_info(m.inner());
        let target = node(
            &i,
            ELIM_TARGET.get(),
            vec![null_node(&i, vec![]), raw(&stx).clone()],
        );
        let ind = tsyntax(node(
            &i,
            INDUCTION.get(),
            vec![
                atom(&i, "induction"),
                null_node(&i, vec![target]),
                null_node(&i, vec![]),
                null_node(&i, vec![]),
                null_node(&i, vec![]),
            ],
        ));
        let tac1 = seq_focus(&i, &ind, cont);
        if is_accessible {
            Ok(tac1)
        } else {
            let i = ref_info(m.inner());
            let tac2 = expose_names_paren(&i, &tac1);
            Ok(mk_first_stx(m.inner_mut(), &[tac1, tac2])?)
        }
    })
}

/// `mkAllIndStx info cont`.
fn mk_all_ind_stx(m: &mut MetaM<'_>, info: &TryInfo, cont: &TSyntax) -> MetaResult<TSyntax> {
    use lean_types::lean::meta::tactic::r#try::collect::ResultApi as _;
    let cands: Vec<_> = info.ind_candidates().iter().cloned().collect();
    let mut tacs = Vec::with_capacity(cands.len());
    for c in &cands {
        tacs.push(mk_ind_stx(m, c, cont)?);
    }
    Ok(mk_first_stx(m.inner_mut(), &tacs)?)
}

/// `fail "msg"`.
fn fail_stx(i: &lean_types::init::prelude::SourceInfo, quoted: &str) -> Syntax {
    use crate::tactic_meta::quote::{atom, node, null_node};
    node(
        i,
        FAIL.get(),
        vec![
            atom(i, "fail"),
            null_node(i, vec![node(i, STR_LIT.get(), vec![atom(i, quoted)])]),
        ],
    )
}

/// `optConfig` without items.
fn empty_config(i: &lean_types::init::prelude::SourceInfo) -> Syntax {
    use crate::tactic_meta::quote::{node, null_node};
    node(i, OPT_CONFIG.get(), vec![null_node(i, vec![])])
}

/// `impossible by tac`.
fn impossible_by(i: &lean_types::init::prelude::SourceInfo, tac: Syntax) -> Syntax {
    use crate::tactic_meta::quote::{atom, node};
    node(
        i,
        IMPOSSIBLE.get(),
        vec![
            atom(i, "impossible"),
            empty_config(i),
            atom(i, "by"),
            seq1(i, &tac),
        ],
    )
}

crate::name! {
    N_TRY_THIS_INFO = "Lean.Meta.Tactic.TryThis.TryThisInfo",
    N_TACTIC_CAT = "tactic",
}

/// `expandUserTactic tac goal`: runs a user `try?` tactic on `goal` (in a fresh `TermElabM`, state
/// restored afterwards) and returns it followed by the "Try this" suggestions it recorded in the
/// info trees (`TryThisInfo` nodes).
fn expand_user_tactic(
    m: &mut MetaM<'_>,
    tac: &TSyntax,
    goal: &lean_types::lean::expr::MVarId,
) -> MetaResult<Vec<TSyntax>> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::ProdApi as _;
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CustomInfoApi as _, InfoStateApi as _, InfoView,
    };
    use lean_types::lean::meta::try_this::{
        SuggestionApi as _, SuggestionTextView, TryThisInfo, TryThisInfoApi as _,
    };
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let (tac, goal) = (tac.clone(), goal.clone());
    let body = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |t, _| {
        (|| -> MetaResult<LArray<TSyntax>> {
            // spec 023 FR8: `try?` extracts tactic suggestions from `infoState.trees`; ensure
            // full info recording is active even when batch elision auto-disabled `infoState`.
            let _full = crate::elab::info_tree::batch::enter_full_info();
            let initial_state = crate::elab::term::term_elab_m::save_state(t)?;
            let was_enabled = t.inner().inner().get_state().info_state().enabled();
            if !was_enabled && crate::elab::info_tree::batch::is_auto_elided() {
                crate::elab::info_tree::main::enable_info_tree(t, true);
            }
            let trees_of = |t: &mut lean_types::monad::TermM<'_>| {
                t.inner().inner().get_state().info_state().trees().clone()
            };
            let initial_tree_size = PersistentArrayExt::size(&trees_of(t));
            let r = (|| -> MetaResult<Vec<TSyntax>> {
                let (tac, goal) = (tac.clone(), goal.clone());
                // `withSaveInfoContext (Term.withoutErrToSorry? run goal (evalTactic tac))` at TermElabM
                // through slean-tactic's Rust withSaveInfoContext.
                crate::tactic::elab::tactic::basic::with_save_info_context_term(t, |t| {
                    let k = Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(0, move |t, _| {
                        crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(t, raw(&tac).clone())
                            .map_err(Value::into_obj)
                    });
                    crate::tactic::elab::tactic::basic::exports::tactic_run(t, goal.clone(), k.into_obj()).map(drop)
                })?;
                let trees = trees_of(t);
                let env = crate::core::rt::core_m::CoreOps::env(t.inner().inner());
                let mut acc: Vec<TSyntax> = Vec::new();
                for i in initial_tree_size..PersistentArrayExt::size(&trees) {
                    let tree = PersistentArrayExt::get(&trees, i).expect("in bounds").clone();
                    let f = Closure::from_fn_with(vec![env.clone().into_obj()], 3, |caps, args| {
                        let env = lean_types::lean::environment::LeanEnvironment::cast_ref(&caps[0]);
                        let mut acc = LArray::<TSyntax>::from_obj(args[2].clone());
                        let info = lean_types::lean::elab::info_tree::types::Info::from_obj(args[1].clone());
                        if let InfoView::OfCustomInfo { i } = info.view() {
                            if let Some(v) = crate::elab::linter::info_util::dynamic_get(i.value(), N_TRY_THIS_INFO.get()) {
                                let tti = TryThisInfo::from_obj(v);
                                match tti.suggestion().suggestion().view() {
                                    SuggestionTextView::Tsyntax { a1, .. } => {
                                        acc = acc.push(TSyntax::from_obj(raw(a1).clone().into_obj()));
                                    }
                                    SuggestionTextView::String { a0 } => {
                                        if let lean_types::init::prelude::ExceptView::Ok { a0: stx } =
                                            crate::parser::safe::extension::ext_entries3::run_parser_category(
                                                env.clone(),
                                                N_TACTIC_CAT.get().clone(),
                                                a0.clone(),
                                                lean_obj::LString::new("<input>"),
                                            )
                                            .view()
                                        {
                                            acc = acc.push(TSyntax::from_obj(stx.clone().into_obj()));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        acc.into_obj()
                    });
                    let out = crate::elab::info_tree::util::fold_info(
                        f.into_obj(),
                        LArray::from_vec(std::mem::take(&mut acc)).into_obj(),
                        tree,
                    );
                    acc = LArray::<TSyntax>::from_obj(out).iter().cloned().collect();
                }
                Ok(acc)
            })();
            let result = match r {
                Ok(v) => v,
                Err(e) if lean_obj::except::LeanException::is_interrupt(&e) => return Err(e),
                Err(_) => Vec::new(),
            };
            crate::elab::term::term_elab_m::saved_state_restore(t, initial_state, false)?;
            let mut out = vec![tac.clone()];
            out.extend(result);
            Ok(LArray::from_vec(out))
        })()
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    });
    let st = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let r: lean_types::Prod<LArray<TSyntax>, lean_types::lean::elab::term::term_elab_m::TermState> =
        ::lean_obj::retype(crate::elab::term::term_elab_m::term_elab_m_run(
            m,
            body.into_obj(),
            crate::meta::mk_iff::default_term_context(),
            st,
        )?);
    Ok(r.fst().iter().cloned().collect())
}

/// `mkTryEvalSuggestStxUnsafe goal info`: the `try?` script: the built-in branches (simple
/// tactics, `simp`, `grind`, `simp_all`, `impossible`, library suggestions, (function) induction,
/// `intros` and `exact?`), then the `@[try_suggestion]` generators' tactics.
fn mk_try_eval_suggest_stx_unsafe(
    m: &mut MetaM<'_>,
    goal: &lean_types::lean::expr::MVarId,
    info: &TryInfo,
) -> MetaResult<TSyntax> {
    use crate::tactic_meta::quote::{atom, node, null_node};
    use lean_obj::Value as _;
    use lean_types::lean::elab::tactic::r#try::TrySuggestionEntryApi as _;
    use lean_types::lean::environment::EnvExtensionApi as _;
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_types::lean::elab::tactic::r#try::TrySuggestionEntry,
        lean_types::lean::elab::tactic::r#try::TrySuggestionEntry,
        LArray<lean_types::lean::elab::tactic::r#try::TrySuggestionEntry>,
    >::from_obj(
        crate::lean_globals::lean::elab::tactic::r#try::TRY_SUGGESTION_EXTENSION
            .get()
            .clone(),
    );
    let env = m.inner().env().clone();
    let inst = lean_types::init::prelude::Inhabited::from_obj(lean_obj::Value::into_obj(LArray::<
        lean_types::lean::elab::tactic::r#try::TrySuggestionEntry,
    >::new(
    )));
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    let user_entries =
        crate::env::typed::scoped_ext_get_state(&inst, &ext, env, &async_mode, false);
    let mut user_tactics: Vec<TSyntax> = Vec::new();
    for entry in user_entries.iter() {
        let r = (|| -> MetaResult<Vec<TSyntax>> {
            // `evalConst TryTactic entry.name` (`ofExcept`: its error message thrown).
            let generator = {
                use crate::core::rt::core_m::CoreOps as _;
                use lean_types::init::prelude::ExceptView;
                let (env, opts) = (m.inner().env().clone(), m.inner().options().clone());
                let r = crate::env::environment::eval_const(&env, &opts, entry.name(), true);
                match r.view() {
                    ExceptView::Ok { a0 } => a0.clone(),
                    ExceptView::Error { a0 } => {
                        return crate::tactic::meta::tactic::util::throw_error(
                            m,
                            crate::core::rt::message::of_str(a0.as_str()),
                        );
                    }
                }
            };
            let generator = lean_obj::closure::Closure::from_obj(generator);
            let suggestions = generator
                .call(
                    m,
                    vec![
                        lean_obj::Value::into_obj(goal.clone()),
                        lean_obj::Value::into_obj(info.clone()),
                    ],
                )
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            let suggestions = LArray::<TSyntax>::from_obj(suggestions);
            let mut acc = Vec::new();
            for user_tac in suggestions.iter() {
                let expanded = expand_user_tactic(m, &user_tac, &goal)?;
                acc.extend(expanded.iter().cloned());
            }
            Ok(acc)
        })();
        match r {
            Ok(acc) => user_tactics.extend(acc),
            Err(e)
                if lean_obj::except::LeanException::is_interrupt(&e)
                    || lean_obj::except::LeanException::is_runtime(&e) =>
            {
                return Err(e);
            }
            Err(e) => {
                let msg = m!(
                    "try_suggestion generator ",
                    crate::core::rt::message::of_name(entry.name()),
                    " failed: ",
                    crate::env::exception::to_message_data(e),
                    ""
                );
                crate::core::rt::log::log_warning(m, msg)?;
            }
        }
    }
    let opts = m.inner().options().clone();
    if crate::core::rt::options::get_bool(&opts, ONLY_USER_SUGGESTIONS.get(), false) {
        let i = ref_info(m.inner());
        if user_tactics.is_empty() {
            return Ok(tsyntax(fail_stx(
                &i,
                "\"debug.tactic.try.onlyUserSuggestions is set but no user suggestions were produced\"",
            )));
        }
        let tacs: Vec<Syntax> = user_tactics.iter().map(|t| raw(t).clone()).collect();
        return Ok(tsyntax(alts(
            &i,
            ATTEMPT_ALL_PAR.get(),
            "attempt_all_par",
            &tacs,
        )));
    }
    let simple = mk_simple_tac_stx(m.inner_mut())?;
    let simp = mk_simp_stx(m.inner_mut())?;
    let grind = mk_grind_stx(m, info)?;
    let i = ref_info(m.inner());
    let simp_all = node(
        &i,
        SIMP_ALL.get(),
        vec![
            atom(&i, "simp_all"),
            empty_config(&i),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
        ],
    );
    let atomic = tsyntax(alts(
        &i,
        ATTEMPT_ALL_PAR.get(),
        "attempt_all_par",
        &[
            raw(&simple).clone(),
            raw(&simp).clone(),
            raw(&grind).clone(),
            simp_all,
        ],
    ));
    let i = ref_info(m.inner());
    let decide = node(&i, DECIDE.get(), vec![atom(&i, "decide"), empty_config(&i)]);
    let simp_plain = node(
        &i,
        SIMP.get(),
        vec![
            atom(&i, "simp"),
            empty_config(&i),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
        ],
    );
    let grind_plain = node(
        &i,
        GRIND.get(),
        vec![
            atom(&i, "grind"),
            empty_config(&i),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
            null_node(&i, vec![]),
        ],
    );
    let impossible = tsyntax(alts(
        &i,
        FIRST_PAR.get(),
        "first_par",
        &[
            impossible_by(&i, decide),
            impossible_by(&i, simp_plain),
            impossible_by(&i, grind_plain),
        ],
    ));
    let atomic_suggestions = mk_atomic_with_suggestions_stx(m.inner_mut())?;
    let i = ref_info(m.inner());
    let atomic_or_suggestions = tsyntax(alts(
        &i,
        FIRST.get(),
        "first",
        &[raw(&atomic).clone(), raw(&atomic_suggestions).clone()],
    ));
    let fun_inds = mk_all_fun_ind_stx(m, info, &atomic_or_suggestions)?;
    let inds = mk_all_ind_stx(m, info, &atomic_or_suggestions)?;
    let i = ref_info(m.inner());
    let intros = node(
        &i,
        INTROS.get(),
        vec![atom(&i, "intros"), null_node(&i, vec![])],
    );
    let exact_q = node(
        &i,
        EXACT_Q.get(),
        vec![atom(&i, "exact?"), empty_config(&i), null_node(&i, vec![])],
    );
    let first = alts(
        &i,
        FIRST.get(),
        "first",
        &[raw(&simple).clone(), raw(&simp).clone(), exact_q],
    );
    let seq = node(
        &i,
        TACTIC_SEQ.get(),
        vec![node(
            &i,
            TACTIC_SEQ1_INDENTED.get(),
            vec![null_node(&i, vec![intros, atom(&i, ";"), first])],
        )],
    );
    let extra = node(&i, PAREN.get(), vec![atom(&i, "("), seq, atom(&i, ")")]);
    let mut branches = vec![
        raw(&atomic).clone(),
        raw(&impossible).clone(),
        raw(&atomic_suggestions).clone(),
        raw(&fun_inds).clone(),
        raw(&inds).clone(),
        extra,
    ];
    if !user_tactics.is_empty() {
        let i = ref_info(m.inner());
        let tacs: Vec<Syntax> = user_tactics.iter().map(|t| raw(t).clone()).collect();
        branches.push(alts(&i, ATTEMPT_ALL_PAR.get(), "attempt_all_par", &tacs));
    }
    let i = ref_info(m.inner());
    Ok(tsyntax(alts(&i, FIRST.get(), "first", &branches)))
}

/// `toSuggestion t`: the tactic as a suggestion (the `TSyntax` coercion).
fn to_suggestion(t: &TSyntax) -> Suggestion {
    Suggestion::mk(
        SuggestionText::tsyntax(TACTIC.get().clone(), t.clone()),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `getSuggestions tac`.
fn get_suggestions(tac: &TSyntax) -> Vec<Suggestion> {
    get_suggestions_core(tac)
        .iter()
        .map(to_suggestion)
        .collect()
}

/// `throwEvalAndSuggestFailed config`.
fn throw_eval_and_suggest_failed<T>(t: &mut TacticM<'_>, config: &Config) -> TacticResult<T> {
    let goal = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let msg = if config.missing() {
        "consider using `grind` manually"
    } else {
        "consider using `grind` manually, or `try? +missing` for partial proofs containing `sorry`"
    };
    crate::tactic::meta::tactic::util::throw_tactic_ex(
        meta(t),
        TRY_Q.get(),
        &goal,
        Some(&crate::core::rt::message::of_str(msg)),
    )
}

/// `addSuggestions tk s`: one suggestion, or a list, replacing the current reference.
fn add_suggestions(t: &mut TacticM<'_>, tk: &Syntax, s: &[Suggestion]) -> TacticResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    let orig_span = lean_types::Option::some(meta(t).inner().ref_());
    let none = crate::lean_globals::lean::message::NIL.get().clone();
    let c = meta(t).inner_mut();
    if s.len() == 1 {
        crate::tactic_meta::meta::tactic::try_this::add_suggestion(
            c,
            tk,
            s[0].clone(),
            orig_span,
            &lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            none,
        )
    } else {
        crate::tactic_meta::meta::tactic::try_this::add_suggestions(
            c,
            tk,
            &LArray::from_vec(s.to_vec()),
            orig_span,
            &lean_obj::LString::new("Try these:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            none,
        )
    }
}

/// `evalAndCollectSuggestions tac originalMaxHeartbeats config`: runs `tac` as a `try?` script
/// (messages suppressed) and returns at most `config.max` of its suggestions.
pub fn eval_and_collect_suggestions(
    t: &mut TacticM<'_>,
    tac: &TSyntax,
    original_max_heartbeats: &lean_obj::Nat,
    config: &Config,
) -> TacticResult<Vec<Suggestion>> {
    use lean_types::lean::elab::tactic::r#try::CtxApi as _;
    let ctx = TryCtx::mk(
        tac.clone(),
        true,
        config.clone(),
        original_max_heartbeats.clone(),
    );
    let (tac2, config2) = (tac.clone(), config.clone());
    let action = std::cell::RefCell::new(Some(move |t: &mut TacticM<'_>| {
        t.try_catch_restore(
            |t| eval_suggest(t, &ctx, &tac2),
            |t, _| throw_eval_and_suggest_failed(t, &config2),
        )
    }));
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::TacticFamily>(
        0,
        move |t, _| {
            let f = action.borrow_mut().take().expect("run once");
            f(t).map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
        },
    );
    let tac_q: TSyntax = ::lean_obj::retype(
        crate::tactic::elab::tactic::basic::exports::with_suppressed_messages(
            t,
            lean_obj::Value::into_obj(k),
        )?,
    );
    let max = config.max().to_small().unwrap_or(usize::MAX);
    let s: Vec<Suggestion> = get_suggestions(&tac_q).into_iter().take(max).collect();
    if s.is_empty() {
        return throw_eval_and_suggest_failed(t, config);
    }
    Ok(s)
}

/// `wrapSuggestionWithBy sugg`: a tactic suggestion as the term `by tac`.
fn wrap_suggestion_with_by(t: &mut TacticM<'_>, sugg: &Suggestion) -> TacticResult<Suggestion> {
    use crate::tactic_meta::quote::{atom, node};
    use lean_types::lean::meta::try_this::{
        SuggestionApi as _, SuggestionTextApi as _, SuggestionTextView,
    };
    match sugg.suggestion().view() {
        SuggestionTextView::Tsyntax { kind, a1: tac } if *kind == *TACTIC.get() => {
            let i = ref_info(meta(t).inner());
            let term = tsyntax(node(
                &i,
                BY_TACTIC.get(),
                vec![atom(&i, "by"), seq1(&i, raw(tac))],
            ));
            Ok(sugg.clone().with_suggestion(
                lean_types::lean::meta::try_this::SuggestionText::tsyntax(TERM.get().clone(), term),
            ))
        }
        _ => Ok(sugg.clone()),
    }
}

/// `evalAndSuggest tk tac originalMaxHeartbeats config`.
pub fn eval_and_suggest(
    t: &mut TacticM<'_>,
    tk: &Syntax,
    tac: &TSyntax,
    original_max_heartbeats: &lean_obj::Nat,
    config: &Config,
) -> TacticResult<()> {
    let s = eval_and_collect_suggestions(t, tac, original_max_heartbeats, config)?;
    add_suggestions(t, tk, &s)
}

/// `withUnlimitedHeartbeats x` at `TacticM`: `x` with `maxHeartbeats := 0`, counted from now
/// (`withCurrHeartbeats`).
fn with_unlimited_heartbeats<R>(
    t: &mut TacticM<'_>,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    use crate::tactic::runtime::TacticCtxOps;
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let ctx = meta(t).inner().ctx().clone();
    let cold = ctx
        .to_cold()
        .clone()
        .with_max_heartbeats(lean_obj::Nat::small(0));
    let ctx = crate::core::rt::core_m::copy_of(&ctx).with_to_cold(cold);
    t.with_core_ctx_tactic(&ctx, |t| {
        let hb = crate::core::rt::imports::get_num_heartbeats();
        let ctx = meta(t).inner().ctx().clone();
        let cold = ctx.to_cold().clone().with_init_heartbeats(hb);
        let ctx = crate::core::rt::core_m::copy_of(&ctx).with_to_cold(cold);
        t.with_core_ctx_tactic(&ctx, x)
    })
}

/// `getMaxHeartbeats`.
fn get_max_heartbeats(t: &mut TacticM<'_>) -> lean_obj::Nat {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    meta(t).inner().ctx().to_cold().max_heartbeats().clone()
}

/// `evalAndSuggestWithBy tk tac originalMaxHeartbeats config footer`: `evalAndSuggest` with each
/// tactic suggestion wrapped as `by tac`, for term mode.
fn eval_and_suggest_with_by(
    t: &mut TacticM<'_>,
    tk: &Syntax,
    tac: &TSyntax,
    original_max_heartbeats: &lean_obj::Nat,
    config: &Config,
    footer: lean_types::lean::message::MessageData,
) -> TacticResult<()> {
    let suggestions = eval_and_collect_suggestions(t, tac, original_max_heartbeats, config)?;
    let mut term_suggestions = Vec::new();
    for s in suggestions.iter() {
        term_suggestions.push(wrap_suggestion_with_by(t, s)?);
    }
    let orig_span = lean_types::Option::some(meta(t).inner().ref_());
    let c = meta(t).inner_mut();
    if term_suggestions.len() == 1 {
        crate::tactic_meta::meta::tactic::try_this::add_suggestion(
            c,
            tk,
            term_suggestions[0].clone(),
            orig_span,
            &lean_obj::LString::new("Try this:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            footer,
        )
    } else {
        crate::tactic_meta::meta::tactic::try_this::add_suggestions(
            c,
            tk,
            &LArray::from_vec(term_suggestions),
            orig_span,
            &lean_obj::LString::new("Try these:"),
            lean_types::Option::none(),
            lean_types::lean::meta::hint::DiffGranularity::None,
            footer,
        )
    }
}

/// `elabTryCore tk config footer`: `try?` itself: collect what the goal mentions, build the
/// candidate script, run it and suggest what worked.
pub fn elab_try_core(
    t: &mut TacticM<'_>,
    tk: &Syntax,
    config: &Config,
    footer: lean_types::lean::message::MessageData,
) -> TacticResult<()> {
    crate::tactic::elab::tactic::basic::focus(t, |t| {
        crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
            let original_max_heartbeats = get_max_heartbeats(t);
            with_unlimited_heartbeats(t, |t| {
                let goal = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
                let info = crate::tactic_meta::meta::tactic::r#try::collect::collect(
                    meta(t),
                    &goal,
                    config,
                )?;
                let stx = mk_try_eval_suggest_stx_unsafe(meta(t), &goal, &info)?;
                if config.wrap_with_by() {
                    eval_and_suggest_with_by(t, tk, &stx, &original_max_heartbeats, config, footer)
                } else {
                    eval_and_suggest(t, tk, &stx, &original_max_heartbeats, config)
                }
            })
        })
    })
}

/// `collectTryCoreSuggestions config`: `elabTryCore`'s suggestions as tactic syntax, not reported.
pub fn collect_try_core_suggestions(
    t: &mut TacticM<'_>,
    config: &Config,
) -> TacticResult<Vec<TSyntax>> {
    crate::tactic::elab::tactic::basic::focus(t, |t| {
        crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
            let original_max_heartbeats = get_max_heartbeats(t);
            with_unlimited_heartbeats(t, |t| {
                let goal = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
                let info = crate::tactic_meta::meta::tactic::r#try::collect::collect(
                    meta(t),
                    &goal,
                    config,
                )?;
                let stx = mk_try_eval_suggest_stx_unsafe(meta(t), &goal, &info)?;
                let suggs =
                    eval_and_collect_suggestions(t, &stx, &original_max_heartbeats, config)?;
                Ok(suggs
                    .iter()
                    .filter_map(|s| match s.suggestion().view() {
                        lean_types::lean::meta::try_this::SuggestionTextView::Tsyntax {
                            kind,
                            a1,
                        } if crate::tactic::calls::name_beq(kind, TACTIC.get()) => Some(a1.clone()),
                        _ => None,
                    })
                    .collect())
            })
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `Try.Config`'s defaults (`{}`).
pub(crate) fn default_try_config() -> Config {
    Config::mk(
        true,
        true,
        false,
        lean_obj::Nat::small(8),
        false,
        true,
        false,
        true,
        false,
    )
}

/// `elabTryConfig cfg init logExceptions` (`declare_config_elab elabTryConfig Try.Config`,
/// `Lean/Elab/Tactic/Try.lean`) through the shared configuration elaborator
/// (`crate::elab::config_eval::engine`, spec 002 FR20).
fn elab_try_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: Config,
    log: bool,
) -> TacticResult<Config> {
    let log = log && t.recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(
        c,
        &<Config as lean_types::derive_config::LeanConfigTy>::TY,
        &crate::elab::config_eval::engine::View::default(),
        cfg,
        init.into_obj(),
        log,
    )
    .map(Config::from_obj)
}

/// `evalTryTrace` (`try?`): the configuration elaborated over the defaults, then `elabTryCore`.
fn eval_try_trace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, K_TRY_TRACE.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let config = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&config, OPT_CONFIG.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = syntax::arg(stx, 0);
    let config = elab_try_config(t, config, default_try_config(), true)?;
    elab_try_core(
        t,
        &tk,
        &config,
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}

/// `evalTryTraceWith` (`try? => tacs`): the script `(tacs)` evaluated with unlimited heartbeats
/// (`try?`'s own limit recorded for the candidates), its suggestions reported.
fn eval_try_trace_with(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic_meta::quote::{atom, node};
    if !syntax::is_of_kind(stx, K_TRY_TRACE_WITH.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let config = syntax::arg(stx, 1);
    if !syntax::is_of_kind(&config, OPT_CONFIG.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tac = syntax::arg(stx, 3);
    if !syntax::is_of_kind(&tac, TACTIC_SEQ.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = syntax::arg(stx, 0);
    crate::tactic::elab::tactic::basic::focus(t, |t| {
        crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
            let config = elab_try_config(t, config, default_try_config(), true)?;
            let original = get_max_heartbeats(t);
            let i = ref_info(meta(t).inner());
            let tac = tsyntax(node(
                &i,
                PAREN.get(),
                vec![atom(&i, "("), tac, atom(&i, ")")],
            ));
            with_unlimited_heartbeats(t, |t| {
                if config.wrap_with_by() {
                    eval_and_suggest_with_by(
                        t,
                        &tk,
                        &tac,
                        &original,
                        &config,
                        crate::lean_globals::lean::message::NIL.get().clone(),
                    )
                } else {
                    eval_and_suggest(t, &tk, &tac, &original, &config)
                }
            })
        })
    })
}

/// A `TryTacticM` computation `x` run at `m`.
fn call_try(
    m: &mut lean_types::monad::TryTacticM<'_>,
    x: &lean_obj::Obj,
) -> TacticResult<lean_obj::Obj> {
    use lean_obj::Value as _;
    lean_obj::closure::Closure::cast_ref(x)
        .call(m, vec![])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// The command `register_try?_tactic` elaborates (its quotation's syntax, with the preresolved
/// names the compiled quotation carries): an `open … in` `meta def name` returning the tactic text
/// parsed at run time, registered with `@[try_suggestion prio]`.
fn register_try_tactic_cmd(
    q: &crate::tactic::quote::Q,
    prio_stx: &Syntax,
    name_id: &Syntax,
    tac_text: &Syntax,
) -> Syntax {
    use lean_types::init::prelude::{Preresolved, PreresolvedApi as _};
    fn dotted(parts: &[&str]) -> Name {
        parts
            .iter()
            .fold(crate::tactic::names::anonymous(), |n, s| {
                Name::str(n, lean_obj::LString::new(s))
            })
    }
    // Built bottom-up, one node per binding (a single nested expression takes rustfmt minutes).
    let s0 = q.ident(
        "Lean",
        &dotted(&["Lean"]),
        vec![Preresolved::namespace(dotted(&["Lean"]))],
    );
    let s1 = q.ident(
        "Meta",
        &dotted(&["Meta"]),
        vec![Preresolved::namespace(dotted(&["Lean", "Meta"]))],
    );
    let s2 = q.ident(
        "Elab",
        &dotted(&["Elab"]),
        vec![Preresolved::namespace(dotted(&["Lean", "Elab"]))],
    );
    let s3 = q.ident(
        "Tactic",
        &dotted(&["Tactic"]),
        vec![
            Preresolved::decl(
                dotted(&["Lean", "Elab", "Tactic", "Tactic"]),
                List::from_vec(vec![]),
            ),
            Preresolved::namespace(dotted(&["Lean", "Elab", "Tactic"])),
            Preresolved::namespace(dotted(&["Lean", "Meta", "Tactic"])),
        ],
    );
    let s4 = q.ident(
        "Try",
        &dotted(&["Try"]),
        vec![
            Preresolved::namespace(dotted(&["Lean", "Elab", "Tactic", "Try"])),
            Preresolved::namespace(dotted(&["Lean", "Meta", "Try"])),
        ],
    );
    let s5 = q.null(vec![s0, s1, s2, s3, s4]);
    let s6 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "openSimple"]),
        vec![s5],
    );
    let s7 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "open"]),
        vec![q.atom("open"), s6],
    );
    let s8 = q.null(vec![]);
    let s9 = q.null(vec![]);
    let s10 = q.node_of(&dotted(&["Lean", "Parser", "Term", "attrKind"]), vec![s9]);
    let s11 = q.ident("try_suggestion", &dotted(&["try_suggestion"]), vec![]);
    let s12 = prio_stx.clone();
    let s13 = q.null(vec![s12]);
    let s14 = q.node_of(
        &dotted(&["Lean", "Parser", "Attr", "simple"]),
        vec![s11, s13],
    );
    let s15 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "attrInstance"]),
        vec![s10, s14],
    );
    let s16 = q.null(vec![s15]);
    let s17 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "attributes"]),
        vec![q.atom("@["), s16, q.atom("]")],
    );
    let s18 = q.null(vec![s17]);
    let s19 = q.null(vec![]);
    let s20 = q.null(vec![]);
    let s21 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "meta"]),
        vec![q.atom("meta")],
    );
    let s22 = q.null(vec![s21]);
    let s23 = q.null(vec![]);
    let s24 = q.null(vec![]);
    let s25 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "declModifiers"]),
        vec![s8, s18, s19, s20, s22, s23, s24],
    );
    let s26 = q.null(vec![]);
    let s27 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "declId"]),
        vec![name_id.clone(), s26],
    );
    let s28 = q.ident("_goal", &dotted(&["_goal"]), vec![]);
    let s29 = q.null(vec![s28]);
    let s30 = q.ident(
        "MVarId",
        &dotted(&["MVarId"]),
        vec![
            Preresolved::decl(dotted(&["Lean", "MVarId"]), List::from_vec(vec![])),
            Preresolved::namespace(dotted(&["Lean", "MVarId"])),
        ],
    );
    let s31 = q.null(vec![q.atom(":"), s30]);
    let s32 = q.null(vec![]);
    let s33 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "explicitBinder"]),
        vec![q.atom("("), s29, s31, s32, q.atom(")")],
    );
    let s34 = q.ident("_info", &dotted(&["_info"]), vec![]);
    let s35 = q.null(vec![s34]);
    let s36 = q.ident(
        "Try.Info",
        &dotted(&["Try", "Info"]),
        vec![Preresolved::decl(
            dotted(&["Lean", "Meta", "Try", "Info"]),
            List::from_vec(vec![]),
        )],
    );
    let s37 = q.null(vec![q.atom(":"), s36]);
    let s38 = q.null(vec![]);
    let s39 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "explicitBinder"]),
        vec![q.atom("("), s35, s37, s38, q.atom(")")],
    );
    let s40 = q.null(vec![s33, s39]);
    let s41 = q.ident(
        "MetaM",
        &dotted(&["MetaM"]),
        vec![
            Preresolved::decl(dotted(&["Lean", "Meta", "MetaM"]), List::from_vec(vec![])),
            Preresolved::namespace(dotted(&["Lean", "Meta", "MetaM"])),
        ],
    );
    let s42 = q.ident(
        "",
        &dotted(&[]),
        vec![
            Preresolved::namespace(dotted(&["Lean", "Elab", "Tactic", "Try"])),
            Preresolved::namespace(dotted(&["Lean", "Meta"])),
        ],
    );
    let s43 = q.node_of(&dotted(&["hygieneInfo"]), vec![s42]);
    let s44 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![q.atom("("), s43],
    );
    let s45 = q.ident(
        "Array",
        &dotted(&["Array"]),
        vec![
            Preresolved::decl(dotted(&["Array"]), List::from_vec(vec![])),
            Preresolved::namespace(dotted(&["Lean", "Array"])),
        ],
    );
    let s46 = q.ident(
        "",
        &dotted(&[]),
        vec![
            Preresolved::namespace(dotted(&["Lean", "Elab", "Tactic", "Try"])),
            Preresolved::namespace(dotted(&["Lean", "Meta"])),
        ],
    );
    let s47 = q.node_of(&dotted(&["hygieneInfo"]), vec![s46]);
    let s48 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![q.atom("("), s47],
    );
    let s49 = q.ident(
        "TSyntax",
        &dotted(&["TSyntax"]),
        vec![
            Preresolved::decl(dotted(&["Lean", "TSyntax"]), List::from_vec(vec![])),
            Preresolved::namespace(dotted(&["Lean", "TSyntax"])),
        ],
    );
    let s50 = q.node_of(&dotted(&["name"]), vec![q.atom("`tactic")]);
    let s51 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "quotedName"]),
        vec![s50],
    );
    let s52 = q.null(vec![s51]);
    let s53 = q.node_of(&dotted(&["Lean", "Parser", "Term", "app"]), vec![s49, s52]);
    let s54 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "paren"]),
        vec![s48, s53, q.atom(")")],
    );
    let s55 = q.null(vec![s54]);
    let s56 = q.node_of(&dotted(&["Lean", "Parser", "Term", "app"]), vec![s45, s55]);
    let s57 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "paren"]),
        vec![s44, s56, q.atom(")")],
    );
    let s58 = q.null(vec![s57]);
    let s59 = q.node_of(&dotted(&["Lean", "Parser", "Term", "app"]), vec![s41, s58]);
    let s60 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "typeSpec"]),
        vec![q.atom(":"), s59],
    );
    let s61 = q.null(vec![s60]);
    let s62 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "optDeclSig"]),
        vec![s40, s61],
    );
    let s63 = q.null(vec![]);
    let s64 = q.null(vec![]);
    let s65 = q.node_of(&dotted(&["Lean", "Parser", "Term", "letConfig"]), vec![s64]);
    let s66 = q.ident("env", &dotted(&["env"]), vec![]);
    let s67 = q.null(vec![]);
    let s68 = q.ident(
        "getEnv",
        &dotted(&["getEnv"]),
        vec![Preresolved::decl(
            dotted(&["Lean", "MonadEnv", "getEnv"]),
            List::from_vec(vec![]),
        )],
    );
    let s69 = q.node_of(&dotted(&["Lean", "Parser", "Term", "doExpr"]), vec![s68]);
    let s70 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doIdDecl"]),
        vec![s66, s67, q.atom("←"), s69],
    );
    let s71 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doLetArrow"]),
        vec![q.atom("let"), s63, s65, s70],
    );
    let s72 = q.null(vec![]);
    let s73 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s71, s72],
    );
    let s74 = q.null(vec![]);
    let s75 = q.null(vec![]);
    let s76 = q.null(vec![]);
    let s77 = q.null(vec![]);
    let s78 = q.ident(
        "Parser.runParserCategory",
        &dotted(&["Parser", "runParserCategory"]),
        vec![Preresolved::decl(
            dotted(&["Lean", "Parser", "runParserCategory"]),
            List::from_vec(vec![]),
        )],
    );
    let s79 = q.ident("env", &dotted(&["env"]), vec![]);
    let s80 = q.node_of(&dotted(&["name"]), vec![q.atom("`tactic")]);
    let s81 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "quotedName"]),
        vec![s80],
    );
    let s82 = tac_text.clone();
    let s83 = q.null(vec![s79, s81, s82]);
    let s84 = q.node_of(&dotted(&["Lean", "Parser", "Term", "app"]), vec![s78, s83]);
    let s85 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "matchDiscr"]),
        vec![s77, s84],
    );
    let s86 = q.null(vec![s85]);
    let s87 = q.ident(
        "Except.ok",
        &dotted(&["Except", "ok"]),
        vec![
            Preresolved::decl(dotted(&["Except", "ok"]), List::from_vec(vec![])),
            Preresolved::namespace(dotted(&["Except", "ok"])),
        ],
    );
    let s88 = q.ident("stx", &dotted(&["stx"]), vec![]);
    let s89 = q.null(vec![s88]);
    let s90 = q.node_of(&dotted(&["Lean", "Parser", "Term", "app"]), vec![s87, s89]);
    let s91 = q.null(vec![s90]);
    let s92 = q.null(vec![s91]);
    let s93 = q.ident("stx", &dotted(&["stx"]), vec![]);
    let s94 = q.null(vec![s93]);
    let s95 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "anonymousCtor"]),
        vec![q.atom("⟨"), s94, q.atom("⟩")],
    );
    let s96 = q.null(vec![s95]);
    let s97 = q.node_of(
        &dotted(&["term#[_,]"]),
        vec![q.atom("#["), s96, q.atom("]")],
    );
    let s98 = q.null(vec![s97]);
    let s99 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doReturn"]),
        vec![q.atom("return"), s98],
    );
    let s100 = q.null(vec![]);
    let s101 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s99, s100],
    );
    let s102 = q.null(vec![s101]);
    let s103 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqIndent"]),
        vec![s102],
    );
    let s104 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "matchAlt"]),
        vec![q.atom("|"), s92, q.atom("=>"), s103],
    );
    let s105 = q.ident(
        "Except.error",
        &dotted(&["Except", "error"]),
        vec![
            Preresolved::decl(dotted(&["Except", "error"]), List::from_vec(vec![])),
            Preresolved::namespace(dotted(&["Except", "error"])),
        ],
    );
    let s106 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "hole"]),
        vec![q.atom("_")],
    );
    let s107 = q.null(vec![s106]);
    let s108 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "app"]),
        vec![s105, s107],
    );
    let s109 = q.null(vec![s108]);
    let s110 = q.null(vec![s109]);
    let s111 = q.null(vec![]);
    let s112 = q.node_of(
        &dotted(&["term#[_,]"]),
        vec![q.atom("#["), s111, q.atom("]")],
    );
    let s113 = q.null(vec![s112]);
    let s114 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doReturn"]),
        vec![q.atom("return"), s113],
    );
    let s115 = q.null(vec![]);
    let s116 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s114, s115],
    );
    let s117 = q.null(vec![s116]);
    let s118 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqIndent"]),
        vec![s117],
    );
    let s119 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "matchAlt"]),
        vec![q.atom("|"), s110, q.atom("=>"), s118],
    );
    let s120 = q.null(vec![s104, s119]);
    let s121 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "matchAlts"]),
        vec![s120],
    );
    let s122 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doMatch"]),
        vec![q.atom("match"), s74, s75, s76, s86, q.atom("with"), s121],
    );
    let s123 = q.null(vec![]);
    let s124 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s122, s123],
    );
    let s125 = q.null(vec![s73, s124]);
    let s126 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "doSeqIndent"]),
        vec![s125],
    );
    let s127 = q.node_of(
        &dotted(&["Lean", "Parser", "Term", "do"]),
        vec![q.atom("do"), s126],
    );
    let s128 = q.null(vec![]);
    let s129 = q.null(vec![]);
    let s130 = q.node_of(
        &dotted(&["Lean", "Parser", "Termination", "suffix"]),
        vec![s128, s129],
    );
    let s131 = q.null(vec![]);
    let s132 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "declValSimple"]),
        vec![q.atom(":="), s127, s130, s131],
    );
    let s133 = q.null(vec![]);
    let s134 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "definition"]),
        vec![q.atom("def"), s27, s62, s132, s133],
    );
    let s135 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "declaration"]),
        vec![s25, s134],
    );
    let s136 = q.node_of(
        &dotted(&["Lean", "Parser", "Command", "in"]),
        vec![s7, q.atom("in"), s135],
    );
    s136
}

/// `elabRegisterTryTactic`: `register_try?_tactic (priority := p)? tac` adds a `try?` suggestion
/// generator for `tac`, named after the hash of its text. It needs `Lean.Elab.Tactic.Try` imported.
pub fn elab_register_try_tactic(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    let env = c.with_state(|s| s.env().clone());
    let try_module = ["Lean", "Elab", "Tactic", "Try"]
        .iter()
        .fold(crate::tactic::names::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        });
    let mods = crate::env::environment::all_imported_module_names(&env);
    if !mods
        .iter()
        .any(|n| crate::tactic::calls::name_beq(n, &try_module))
    {
        let msg = crate::tactic::calls::string_to_message_data(
            "Add `import Lean.Elab.Tactic.Try` before using the `register_try?_tactic` command.",
        );
        return crate::core::rt::log::log_warning(c, msg);
    }
    let doc = syntax::arg(stx, 0);
    let prio_opt = syntax::arg(stx, 2);
    let prio = if syntax::is_none(&prio_opt) {
        lean_obj::Nat::small(1000)
    } else {
        let lit = syntax::arg(&syntax::arg(&prio_opt, 0), 3);
        slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&lit)
            .get()
            .cloned()
            .unwrap_or_else(|| lean_obj::Nat::small(1000))
    };
    let tac_stx = syntax::arg(stx, 3);
    let pretty = |s: &Syntax| {
        slean_init::core_data::init::data::format::basic::pretty(
            crate::elab::util::syntax_pretty_print(s.clone()),
            &lean_obj::Nat::small(120),
            lean_obj::Nat::small(0),
            lean_obj::Nat::small(0),
        )
    };
    let text = pretty(&tac_stx);
    let tac_hash = lean_types::externs::init::prelude::hash(&text);
    let name = crate::tactic::names::simple(&format!("_auxTryTactic{tac_hash}"));
    let none = lean_types::init::prelude::SourceInfo::none();
    let prio_stx: Syntax = lean_obj::Value::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_num_lit(
            lean_obj::LString::new(&prio.to_string()),
            none.clone(),
        )
        .into_obj(),
    );
    let name_id: Syntax = lean_obj::Value::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident(name).into_obj(),
    );
    let tac_text: Syntax = lean_obj::Value::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(pretty(&tac_stx), none)
            .into_obj(),
    );
    let q = crate::tactic::quote::Q::from_command(c);
    let cmd = register_try_tactic_cmd(&q, &prio_stx, &name_id, &tac_text);
    let final_cmd = if syntax::is_none(&doc) {
        cmd
    } else {
        slean_init::core_data::init::syntax::syntax_set_arg(doc, &lean_obj::Nat::small(1), cmd)
    };
    crate::elab::command::elab_command(c, final_cmd)
}

pub mod exports {
    use super::*;

    /// Elaborate `register_try?_tactic` command
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.registerTryTactic",
        decl = "Lean.Elab.Tactic.Try.elabRegisterTryTactic",
        lean_src = "Lean/Elab/Tactic/Try.lean:318",
        doc
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.elabRegisterTryTactic", boxed)]
    pub fn elab_register_try_tactic(
        c: &mut lean_types::monad::CommandM<'_>,
        stx: &Syntax,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        super::elab_register_try_tactic(c, stx)
    }

    /// `evalTryTrace` (the `try?` tactic).
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.tryTrace",
        decl = "Lean.Elab.Tactic.Try.evalTryTrace",
        lean_src = "Lean/Elab/Tactic/Try.lean:1132"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.evalTryTrace", boxed)]
    pub fn eval_try_trace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_meta::init_ports();
        // spec 023 FR8: `try?` runs parallel candidate tactics (`first_par`) and inspects
        // `infoState.trees`; force full info recording across worker threads.
        let _full = crate::elab::info_tree::batch::enter_full_info();
        super::eval_try_trace(t, &stx)
    }

    /// `elabTryConfig` (`declare_config_elab elabTryConfig Try.Config`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.elabTryConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn elab_try_config(
        t: &mut TacticM<'_>,
        cfg: Syntax,
        init: Config,
        log: bool,
    ) -> TacticResult<Config> {
        crate::tactic_meta::init_ports();
        super::elab_try_config(t, cfg, init, log)
    }

    /// `evalTryTraceWith` (the `try? => tacs` tactic).
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.tryTraceWith",
        decl = "Lean.Elab.Tactic.Try.evalTryTraceWith",
        lean_src = "Lean/Elab/Tactic/Try.lean:1138"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.evalTryTraceWith", boxed)]
    pub fn eval_try_trace_with(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_meta::init_ports();
        let _full = crate::elab::info_tree::batch::enter_full_info();
        super::eval_try_trace_with(t, &stx)
    }

    /// `withNonTerminal x`: `x` with the context's `terminal` false.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.withNonTerminal", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_non_terminal(
        m: &mut lean_types::monad::TryTacticM<'_>,
        x: Obj,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        let ctx = super::with_non_terminal(m.ctx());
        m.with_ctx(&ctx, |m| super::call_try(m, &x))
    }

    /// `focus x` (`fun ctx => Tactic.focus (x ctx)`).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.focus", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn focus(m: &mut lean_types::monad::TryTacticM<'_>, x: Obj) -> TacticResult<Obj> {
        use lean_obj::monad::MonadHandle as _;
        crate::tactic_meta::init_ports();
        let ctx = m.ctx().clone();
        crate::tactic::elab::tactic::basic::focus(m.inner_mut(), |t| {
            let mut m = lean_obj::monad::ReaderLayer::new(&ctx, t.reborrow());
            super::call_try(&mut m, &x)
        })
    }

    /// `observing x`: `x`'s result or exception with the state it ended in, the state restored.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.observing", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn observing(
        m: &mut lean_types::monad::TryTacticM<'_>,
        x: Obj,
    ) -> TacticResult<
        lean_types::init::prelude::Result<
            lean_types::lean::exception::Exception,
            TacticSavedState,
            Obj,
        >,
    > {
        use lean_obj::monad::MonadHandle as _;
        use lean_types::init::prelude::{Result as EResult, ResultApi as _};
        crate::tactic_meta::init_ports();
        let ctx = m.ctx().clone();
        let r = super::observing(m.inner_mut(), |t| {
            let mut m = lean_obj::monad::ReaderLayer::new(&ctx, t.reborrow());
            super::call_try(&mut m, &x)
        })?;
        Ok(match r {
            Ok((e, s)) => EResult::ok(e, s),
            Err((ex, s)) => EResult::error(ex, s),
        })
    }

    /// `withCandidateLimits x`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.withCandidateLimits", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_candidate_limits(
        m: &mut lean_types::monad::TryTacticM<'_>,
        x: Obj,
    ) -> TacticResult<Obj> {
        use lean_obj::monad::MonadHandle as _;
        crate::tactic_meta::init_ports();
        let ctx = m.ctx().clone();
        super::with_candidate_limits(m.inner_mut(), &ctx.clone(), |t| {
            let mut m = lean_obj::monad::ReaderLayer::new(&ctx, t.reborrow());
            super::call_try(&mut m, &x)
        })
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.expandUserTactic",
        boxed
    )]
    pub fn expand_user_tactic(
        m: &mut MetaM<'_>,
        tac: TSyntax,
        goal: lean_types::lean::expr::MVarId,
    ) -> MetaResult<LArray<TSyntax>> {
        super::expand_user_tactic(m, &tac, &goal).map(LArray::from_vec)
    }
    use lean_obj::Obj;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkTryEvalSuggestStxUnsafe",
        boxed
    )]
    pub fn mk_try_eval_suggest_stx_unsafe(
        m: &mut MetaM<'_>,
        goal: lean_types::lean::expr::MVarId,
        info: TryInfo,
    ) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_try_eval_suggest_stx_unsafe(m, &goal, &info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.evalAndCollectSuggestions", boxed)]
    pub fn eval_and_collect_suggestions(
        t: &mut TacticM<'_>,
        tac: TSyntax,
        original_max_heartbeats: lean_obj::Nat,
        config: Config,
    ) -> TacticResult<LArray<Suggestion>> {
        crate::tactic_meta::init_ports();
        super::eval_and_collect_suggestions(t, &tac, &original_max_heartbeats, &config)
            .map(LArray::from_vec)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.wrapSuggestionWithBy", boxed, red_arg(x0, x7 borrowed, void), red_arg_boxed)]
    pub fn wrap_suggestion_with_by(
        t: &mut TacticM<'_>,
        sugg: Suggestion,
    ) -> TacticResult<Suggestion> {
        crate::tactic_meta::init_ports();
        super::wrap_suggestion_with_by(t, &sugg)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.toIdent", boxed)]
    pub fn to_ident(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::to_ident(m, &decl_name).map(tsyntax)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkFirstStx", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn mk_first_stx(c: &mut CoreM<'_>, tacs: LArray<TSyntax>) -> CoreResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_first_stx(c, &vec(&tacs))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.setGrindParams",
        boxed
    )]
    pub fn set_grind_params(tac: TSyntax, params: &LArray<TSyntax>) -> TSyntax {
        crate::tactic_meta::init_ports();
        let params: Vec<Syntax> = params.iter().map(|p| raw(p).clone()).collect();
        super::set_grind_params(&tac, &params)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkGrindEqnParams",
        boxed
    )]
    pub fn mk_grind_eqn_params(
        m: &mut MetaM<'_>,
        decl_names: LArray<Name>,
    ) -> MetaResult<LArray<TSyntax>> {
        crate::tactic_meta::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_grind_eqn_params(m, &names)
            .map(|v| LArray::from_vec(v.into_iter().map(tsyntax).collect()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkGrindStx",
        boxed
    )]
    pub fn mk_grind_stx(m: &mut MetaM<'_>, info: TryInfo) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_grind_stx(m, &info)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkSimpStx", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn mk_simp_stx(c: &mut CoreM<'_>) -> CoreResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_simp_stx(c)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkAtomicWithSuggestionsStx", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn mk_atomic_with_suggestions_stx(c: &mut CoreM<'_>) -> CoreResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_atomic_with_suggestions_stx(c)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkSimpleTacStx", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn mk_simple_tac_stx(c: &mut CoreM<'_>) -> CoreResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_simple_tac_stx(c)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkFunIndStx",
        boxed
    )]
    pub fn mk_fun_ind_stx(
        m: &mut MetaM<'_>,
        uniques: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        expr: Expr,
        cont: TSyntax,
    ) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_fun_ind_stx(m, uniques, &expr, &cont)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkAllFunIndStx",
        boxed
    )]
    pub fn mk_all_fun_ind_stx(
        m: &mut MetaM<'_>,
        info: TryInfo,
        cont: TSyntax,
    ) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_all_fun_ind_stx(m, &info, &cont)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkIndStx", boxed)]
    pub fn mk_ind_stx(
        m: &mut MetaM<'_>,
        cand: lean_types::lean::meta::tactic::r#try::collect::InductionCandidate,
        cont: TSyntax,
    ) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_ind_stx(m, &cand, &cont)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkAllIndStx",
        boxed
    )]
    pub fn mk_all_ind_stx(m: &mut MetaM<'_>, info: TryInfo, cont: TSyntax) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_all_ind_stx(m, &info, &cont)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.evalSuggestExact", boxed)]
    pub fn eval_suggest_exact(t: &mut TacticM<'_>) -> TacticResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::eval_suggest_exact(t)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestChain",
        boxed
    )]
    pub fn eval_suggest_chain(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac1: TSyntax,
        tac2: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_chain(t, &ctx, &tac1, &tac2)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSeq",
        boxed
    )]
    pub fn eval_suggest_seq(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_seq(t, &ctx, &vec(&tacs))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSeqCore",
        boxed
    )]
    pub fn eval_suggest_seq_core(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: LArray<Syntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_seq_core(t, &ctx, &tacs.iter().cloned().collect::<Vec<_>>())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestTacticSeq",
        boxed
    )]
    pub fn eval_suggest_tactic_seq(
        m: &mut lean_types::monad::TryTacticM<'_>,
        s: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_tactic_seq(t, &ctx, raw(&s))
    }

    fn seqs(a: &LArray<TSyntax>) -> Vec<Syntax> {
        a.iter().map(|s| raw(s).clone()).collect()
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirst",
        boxed
    )]
    pub fn eval_suggest_first(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: &LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_first(t, &ctx, &seqs(tacs))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirst.go",
        boxed
    )]
    pub fn eval_suggest_first_go(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: &LArray<TSyntax>,
        i: lean_obj::Nat,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_first_go(t, &ctx, &seqs(tacs), i.to_small().unwrap_or(usize::MAX))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestTry",
        boxed
    )]
    pub fn eval_suggest_try(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_try(t, &ctx, raw(&tac))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAll",
        boxed
    )]
    pub fn eval_suggest_attempt_all(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: &LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_attempt_all(t, &ctx, &seqs(&tacs))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAll.go",
        boxed
    )]
    pub fn eval_suggest_attempt_all_go(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: &LArray<TSyntax>,
        i: lean_obj::Nat,
        saved_q: lean_types::Option<TacticSavedState>,
        acc: LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_attempt_all_go(
            t,
            &ctx,
            &seqs(&tacs),
            i.to_small().unwrap_or(usize::MAX),
            saved_q.get().cloned(),
            vec(&acc),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAllPar",
        boxed
    )]
    pub fn eval_suggest_attempt_all_par(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_attempt_all_par(t, &ctx, &seqs(&tacs))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirstPar",
        boxed
    )]
    pub fn eval_suggest_first_par(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_first_par(t, &ctx, &seqs(&tacs))
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.tactic_<;>_",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestChainTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:791"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestChainTac",
        boxed
    )]
    pub fn eval_suggest_chain_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_chain_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.first",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirstTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:796"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirstTac",
        boxed
    )]
    pub fn eval_suggest_first_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_first_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.paren",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestParenTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:801"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestParenTac",
        boxed
    )]
    pub fn eval_suggest_paren_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_paren_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.tacticTry_",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestTryTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:806"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestTryTac",
        boxed
    )]
    pub fn eval_suggest_try_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_try_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.attemptAll",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAllTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:811"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAllTac",
        boxed
    )]
    pub fn eval_suggest_attempt_all_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_attempt_all_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.attemptAllPar",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAllParTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:816"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAttemptAllParTac",
        boxed
    )]
    pub fn eval_suggest_attempt_all_par_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_attempt_all_par_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.firstPar",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirstParTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:821"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestFirstParTac",
        boxed
    )]
    pub fn eval_suggest_first_par_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_first_par_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.seq1",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSeq1Tac",
        lean_src = "Lean/Elab/Tactic/Try.lean:826"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSeq1Tac",
        boxed
    )]
    pub fn eval_suggest_seq1_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: &TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_seq1_tac(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.exact?",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestExactTac",
        lean_src = "Lean/Elab/Tactic/Try.lean:830"
    )]
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestExactTac", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn eval_suggest_exact_tac(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: &TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_exact_tac(t, &ctx, &tac)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestImpl", symbol = "lean_eval_suggest_tactic", owned_slots = [0, 1, 2, 3, 4, 5, 6, 7, 8], boxed)]
    pub fn eval_suggest_impl(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_impl(t, &ctx, &tac)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestImpl.evalSuggestCore", owned_slots = [0, 2, 3, 4, 5, 6, 7, 8], boxed)]
    pub fn eval_suggest_impl_eval_suggest_core(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_impl(t, &ctx, &tac)
    }

    fn failures(
        a: &LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> Vec<(lean_types::lean::exception::Exception, TacticSavedState)> {
        use lean_types::lean::elab::tactic::basic::EvalTacticFailureApi as _;
        a.iter()
            .map(|f| (f.exception().clone(), f.state().clone()))
            .collect()
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestImpl.throwExs", boxed, red_arg(x0, x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn eval_suggest_impl_throw_exs(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
        fs: &LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> TacticResult<TSyntax> {
        let _ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_impl_throw_exs(t, &tac, &failures(fs))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestImpl.eval", owned_slots = [0, 2, 3, 4, 5, 6, 7, 8], boxed)]
    pub fn eval_suggest_impl_eval(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
        s: TacticSavedState,
        eval_fns: List<AttributeEntry<Obj>>,
        fs: LArray<lean_types::lean::elab::tactic::basic::EvalTacticFailure>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        let eval_fns: Vec<AttributeEntry<Obj>> = eval_fns.iter().cloned().collect();
        super::eval_suggest_impl_eval(t, &ctx, &tac, &s, &eval_fns, failures(&fs))
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.grindTrace",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestGrindTrace",
        lean_src = "Lean/Elab/Tactic/Try.lean:562"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestGrindTrace",
        boxed
    )]
    pub fn eval_suggest_grind_trace(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_grind_trace(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.simpTrace",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSimpTrace",
        lean_src = "Lean/Elab/Tactic/Try.lean:581"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSimpTrace",
        boxed
    )]
    pub fn eval_suggest_simp_trace(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_simp_trace(t, &ctx, &tac)
    }

    #[lean_obj::builtin_try_tactic(
        "Lean.Parser.Tactic.simpAllTrace",
        decl = "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSimpAllTrace",
        lean_src = "Lean/Elab/Tactic/Try.lean:602"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestSimpAllTrace",
        boxed
    )]
    pub fn eval_suggest_simp_all_trace(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac: TSyntax,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::eval_suggest_simp_all_trace(t, &ctx, &tac)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mergeAll?",
        boxed
    )]
    pub fn merge_all_q(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tacs: &LArray<TSyntax>,
    ) -> TacticResult<lean_types::Option<TSyntax>> {
        let ctx = m.ctx().clone();
        crate::tactic_meta::init_ports();
        Ok(lean_types::Option::from_option(super::merge_all_q(
            &ctx,
            &vec(tacs),
        )))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkChainResult",
        boxed
    )]
    pub fn mk_chain_result(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac1: TSyntax,
        tacss2: LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::mk_chain_result(t, &ctx, &tac1, &vec(&tacss2))
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkChainResult.go",
        boxed
    )]
    pub fn mk_chain_result_go(
        m: &mut lean_types::monad::TryTacticM<'_>,
        tac1: TSyntax,
        tacss2: &LArray<LArray<TSyntax>>,
        i: lean_obj::Nat,
        acc: List<TSyntax>,
        kind_q: lean_types::Option<Name>,
        s: LArray<TSyntax>,
    ) -> TacticResult<lean_types::Prod<Obj, LArray<TSyntax>>> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        let tacss2: Vec<Vec<TSyntax>> = tacss2.iter().map(vec).collect();
        let mut acc: Vec<TSyntax> = acc.iter().cloned().collect();
        acc.reverse();
        let mut out = vec(&s);
        let i = i.to_small().unwrap_or(usize::MAX);
        super::mk_chain_result_go(t, &ctx, &tac1, &tacss2, i, &mut acc, kind_q.get(), &mut out)?;
        Ok(lean_types::Prod::new(Obj::boxed(0), LArray::from_vec(out)))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkTrySuggestions", boxed, red_arg(x0 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn mk_try_suggestions(
        t: &mut TacticM<'_>,
        tacs: &LArray<TSyntax>,
    ) -> TacticResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_try_suggestions(t, &vec(tacs))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getTacSeqElems?")]
    pub fn get_tac_seq_elems_q(tseq: TSyntax) -> lean_types::Option<LArray<TSyntax>> {
        crate::tactic_meta::init_ports();
        lean_types::Option::from_option(
            super::get_tac_seq_elems_q(raw(&tseq)).map(LArray::from_vec),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.isCDotTac",
        boxed
    )]
    pub fn is_cdot_tac(tac: TSyntax) -> bool {
        crate::tactic_meta::init_ports();
        super::is_cdot_tac(&tac)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.appendSeq")]
    pub fn append_seq(tacs: LArray<TSyntax>, tac: TSyntax) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::append_seq(&vec(&tacs), &tac))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mkSeq", boxed, red_arg(x0 borrowed, x1, x2 borrowed, void), red_arg_boxed)]
    pub fn mk_seq(
        c: &mut CoreM<'_>,
        tacs: &LArray<TSyntax>,
        terminal: bool,
    ) -> CoreResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::mk_seq(c, &vec(tacs), terminal)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalSuggestAtomic",
        boxed
    )]
    pub fn eval_suggest_atomic(t: &mut TacticM<'_>, tac: TSyntax) -> TacticResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::eval_suggest_atomic(t, &tac)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.grindTraceToGrind",
        boxed
    )]
    pub fn grind_trace_to_grind(t: &mut TacticM<'_>, tac: TSyntax) -> TacticResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::grind_trace_to_grind(t, &tac)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.simpTraceToSimp", boxed, red_arg(x0, x7 borrowed, void), red_arg_boxed)]
    pub fn simp_trace_to_simp(t: &mut TacticM<'_>, tac: TSyntax) -> TacticResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::simp_trace_to_simp(t, &tac)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.checkTerminalGoals",
        boxed,
        types(ret = "()")
    )]
    pub fn check_terminal_goals(m: &mut lean_types::monad::TryTacticM<'_>) -> TacticResult<Obj> {
        let ctx = m.ctx().clone();
        let t = m.inner_mut();
        crate::tactic_meta::init_ports();
        super::check_terminal_goals(t, &ctx).map(|()| Obj::boxed(0))
    }

    fn vec(a: &LArray<TSyntax>) -> Vec<TSyntax> {
        a.iter().cloned().collect()
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.isAccessible", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_accessible(m: &mut MetaM<'_>, fvar_id: FVarId) -> MetaResult<bool> {
        crate::tactic_meta::init_ports();
        super::is_accessible(m, &fvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.isExprAccessible",
        boxed
    )]
    pub fn is_expr_accessible(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        crate::tactic_meta::init_ports();
        super::is_expr_accessible(m, &e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.checkTactic", boxed, types(ret = "()"))]
    pub fn check_tactic(
        t: &mut TacticM<'_>,
        saved_state: TacticSavedState,
        tac: TSyntax,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::check_tactic(t, &saved_state, &tac).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getSuggestionOfTactic"
    )]
    pub fn get_suggestion_of_tactic(tac: TSyntax) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::get_suggestion_of_tactic(&tac))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.appendSuggestion"
    )]
    pub fn append_suggestion(suggestions: LArray<TSyntax>, tac: TSyntax) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::append_suggestion(&vec(&suggestions), &tac))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.filterSkipDone",
        boxed
    )]
    pub fn filter_skip_done(tacs: &LArray<TSyntax>) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::filter_skip_done(&vec(tacs)))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.isSorry", boxed)]
    pub fn is_sorry(tac: TSyntax) -> bool {
        crate::tactic_meta::init_ports();
        super::is_sorry(&tac)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.filterSorry",
        boxed
    )]
    pub fn filter_sorry(s: &LArray<TSyntax>) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::filter_sorry(&vec(s)))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.removeDuplicates",
        boxed
    )]
    pub fn remove_duplicates(s: &LArray<TSyntax>) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::remove_duplicates(&vec(s)))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getSuggestionsCore"
    )]
    pub fn get_suggestions_core(tac: TSyntax) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::get_suggestions_core(&tac))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getTacsSolvedAll"
    )]
    pub fn get_tacs_solved_all(tacs2: LArray<LArray<TSyntax>>) -> LArray<TSyntax> {
        crate::tactic_meta::init_ports();
        let v: Vec<Vec<TSyntax>> = tacs2.iter().map(vec).collect();
        LArray::from_vec(super::get_tacs_solved_all(&v))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.eraseTacs",
        boxed
    )]
    pub fn erase_tacs(
        tacss: LArray<LArray<TSyntax>>,
        tacs: &LArray<TSyntax>,
    ) -> LArray<LArray<TSyntax>> {
        crate::tactic_meta::init_ports();
        let v: Vec<Vec<TSyntax>> = tacss.iter().map(vec).collect();
        LArray::from_vec(
            super::erase_tacs(&v, &vec(tacs))
                .into_iter()
                .map(LArray::from_vec)
                .collect(),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getKindsSolvedAll"
    )]
    pub fn get_kinds_solved_all(tacss: LArray<LArray<TSyntax>>) -> LArray<Name> {
        crate::tactic_meta::init_ports();
        let v: Vec<Vec<TSyntax>> = tacss.iter().map(vec).collect();
        LArray::from_vec(super::get_kinds_solved_all(&v))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.configHasSuggestionsOrLocals",
        boxed
    )]
    pub fn config_has_suggestions_or_locals(config: &TSyntax) -> bool {
        crate::tactic_meta::init_ports();
        super::config_has_suggestions_or_locals(config)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getEvalFns", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_eval_fns(c: &mut CoreM<'_>, kind: &Name) -> CoreResult<List<AttributeEntry<Obj>>> {
        crate::tactic_meta::init_ports();
        Ok(super::get_eval_fns(c, kind))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mergeParams",
        boxed
    )]
    pub fn merge_params(ps1: LArray<Syntax>, ps2: &LArray<Syntax>) -> LArray<Syntax> {
        crate::tactic_meta::init_ports();
        let a: Vec<Syntax> = ps1.iter().cloned().collect();
        let b: Vec<Syntax> = ps2.iter().cloned().collect();
        LArray::from_vec(super::merge_params(&a, &b))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.merge?")]
    pub fn merge_q(tac1: TSyntax, tac2: TSyntax) -> lean_types::Option<TSyntax> {
        crate::tactic_meta::init_ports();
        lean_types::Option::from_option(super::merge_q(&tac1, &tac2))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.isOnlyAndNonOnly",
        boxed
    )]
    pub fn is_only_and_non_only(tacs2: &LArray<TSyntax>) -> bool {
        crate::tactic_meta::init_ports();
        super::is_only_and_non_only(&vec(tacs2))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.getSuggestions")]
    pub fn get_suggestions(tac: TSyntax) -> LArray<Suggestion> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::get_suggestions(&tac))
    }

    /// `toSuggestion t` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.toSuggestion")]
    pub fn to_suggestion(t: TSyntax) -> Suggestion {
        crate::tactic_meta::init_ports();
        super::to_suggestion(&t)
    }

    /// `mergeSimp? tac1 tac2` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mergeSimp?")]
    pub fn merge_simp_q(tac1: TSyntax, tac2: TSyntax) -> lean_types::Option<TSyntax> {
        crate::tactic_meta::init_ports();
        match super::merge_simp_q(&tac1, &tac2) {
            Some(t) => lean_types::Option::some(t),
            None => lean_types::Option::none(),
        }
    }

    /// `mergeGrind? tac1 tac2` (private).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.mergeGrind?")]
    pub fn merge_grind_q(tac1: TSyntax, tac2: TSyntax) -> lean_types::Option<TSyntax> {
        crate::tactic_meta::init_ports();
        match super::merge_grind_q(&tac1, &tac2) {
            Some(t) => lean_types::Option::some(t),
            None => lean_types::Option::none(),
        }
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.throwEvalAndSuggestFailed", erased = [0], boxed, red_arg(x1 borrowed, x3 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn throw_eval_and_suggest_failed(
        t: &mut TacticM<'_>,
        config: &Config,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::throw_eval_and_suggest_failed(t, config)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.addSuggestions", boxed, red_arg(x0, x1, x8 borrowed, x9 borrowed, void), red_arg_boxed, types(ret = "()"))]
    pub fn add_suggestions(
        t: &mut TacticM<'_>,
        tk: Syntax,
        s: LArray<Suggestion>,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        let v: Vec<Suggestion> = s.iter().cloned().collect();
        super::add_suggestions(t, &tk, &v).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.elabTryCore", boxed, types(ret = "()"))]
    pub fn elab_try_core(
        t: &mut TacticM<'_>,
        tk: Syntax,
        config: Config,
        footer: lean_types::lean::message::MessageData,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::elab_try_core(t, &tk, &config, footer).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.collectTryCoreSuggestions", boxed)]
    pub fn collect_try_core_suggestions(
        t: &mut TacticM<'_>,
        config: Config,
    ) -> TacticResult<LArray<TSyntax>> {
        crate::tactic_meta::init_ports();
        super::collect_try_core_suggestions(t, &config).map(LArray::from_vec)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.Try.evalAndSuggestWithBy",
        boxed,
        types(ret = "()")
    )]
    pub fn eval_and_suggest_with_by(
        t: &mut TacticM<'_>,
        tk: Syntax,
        tac: TSyntax,
        original_max_heartbeats: lean_obj::Nat,
        config: Config,
        footer: lean_types::lean::message::MessageData,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::eval_and_suggest_with_by(t, &tk, &tac, &original_max_heartbeats, &config, footer)
            .map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Try.evalAndSuggest", boxed, types(ret = "()"))]
    pub fn eval_and_suggest(
        t: &mut TacticM<'_>,
        tk: Syntax,
        tac: TSyntax,
        original_max_heartbeats: lean_obj::Nat,
        config: Config,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::eval_and_suggest(t, &tk, &tac, &original_max_heartbeats, &config)
            .map(|()| Obj::boxed(0))
    }
}

/// `instance : MonadBacktrack SavedState TryTacticM`: `saveState := fun _ => saveState`,
/// `restoreState s := fun _ => restoreState s` (the tactic state, the reader's context unused).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Try.instMonadBacktrackSavedStateTryTacticM",
    module = "Lean.Elab.Tactic.Try"
)]
pub fn inst_monad_backtrack_saved_state_try_tactic_m()
-> lean_types::lean::util::monad_backtrack::MonadBacktrack<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::lean::util::monad_backtrack::{MonadBacktrack, MonadBacktrackApi as _};
    let save = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TryTacticFamily>(
        0,
        |t, _| {
            t.inner_mut()
                .save_state()
                .map(|s| s.into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let restore = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::TryTacticFamily>(
        1,
        |t, mut args| {
            let s = TacticSavedState::from_obj(args.pop().expect("one argument"));
            t.inner_mut()
                .restore(&s, false)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    MonadBacktrack::mk(save.into_obj(), restore.into_obj())
}

/// Global ports of src/Lean/Elab/Tactic/Try.lean's `register_builtin_option` values.
pub mod option_globals {
    use lean_obj::LString;
    use lean_types::init::prelude::Name;
    use lean_types::lean::data::options::{Option as LeanOption, OptionApi as _};
    use lean_types::prelude::*;

    /// `debug.tactic.try.onlyUserSuggestions : Option Bool` (`defValue := false`).
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.debug.tactic.try.onlyUserSuggestions",
        module = "Lean.Elab.Tactic.Try"
    )]
    pub fn only_user_suggestions() -> LeanOption<lean_types::Boxed<bool>> {
        let n = ["debug", "tactic", "try", "onlyUserSuggestions"]
            .iter()
            .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
        LeanOption::mk(n, lean_types::Boxed::new(false))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_private_lean_elab_tactic_try_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Try_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.instEvalExprConfig", module = "Lean.Elab.Tactic.Try")] pub c_l_private_lean_elab_tactic_try_0_lean_elab_tactic_instevalexprconfig "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.instEvalExprConfig" = {
        let v2099_x_1 = boxed(0);
        let v2104_x_1 = s("Config");
        let v2104_x_2 = s("Try");
        let v2104_x_3 = s("Lean");
        let v2099_x_2 = f_l_lean_name_mkstr3(v2104_x_3.clone(), v2104_x_2.clone(), v2104_x_1.clone());
        let v2100_x_1 = f_l_lean_expr_const_override(v2099_x_2.clone(), v2099_x_1.clone());
        let v2101_x_1 = ctor(1, [v2100_x_1.clone()], 0).finish();
        let v2101_x_2 = obj(p_l_private_lean_elab_tactic_try_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0());
        ctor(0, [v2101_x_2.clone(), v2101_x_1.clone()], 0).finish()
    } }
}

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.elabTryConfig.evalConfigItem", module = "Lean.Elab.Tactic.Try")] pub c_l_try_evalconfigitem "_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.elabTryConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::init::r#try::Config as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
}
