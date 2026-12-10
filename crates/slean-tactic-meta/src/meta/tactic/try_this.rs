//! `Lean.Meta.Tactic.TryThis` (`Lean/Meta/Tactic/TryThis.lean`): "Try this" suggestions, as an
//! info message with a widget and a code action, and the tactic-specific helpers (`exact`,
//! `refine`, term suggestions) that replay a generated tactic to validate it.
//!
//! Stay compiled: the code action provider (server code), the functions built from syntax
//! quotations (`mkValidatedTactic`, `mkExactSuggestionSyntax`, `addHaveSuggestion`,
//! `addRewriteSuggestion`), `delabToRefinableSyntax` and `addExactSuggestionCore` (inlined
//! `withOptions` and `withExposedNames`); this module's ports call them.

use lean_obj::{LArray, LString};
use lean_types::init::core::{Sum, SumView};
use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::elab::term::term_elab_m::{ContextApi as TermContextApi, TacticSavedState};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::hint::{
    DiffGranularity, Suggestion as HintSuggestion, SuggestionApi as HintSuggestionApi,
};
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
};
use lean_types::monad::{CoreM, MetaM, TacticM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::core_m::CoreResult;
use slean_meta::imports::MetaResult;
use slean_tactic::runtime::{TacticCtxOps, TacticOps, TacticResult};

use lean_calls::lean::meta::tactic::try_this as orig;

slean_sym::name! {
    TERM = "term",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

fn core<'a, 'b>(m: &'a mut MetaM<'b>) -> &'a mut CoreM<'b> {
    m.inner_mut()
}

/// `delabToRefinableSuggestion e`: `e` delaborated for `refine`, shown as `e` itself.
pub fn delab_to_refinable_suggestion(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Suggestion> {
    let stx = orig::delab_to_refinable_syntax(m, e.clone())?;
    let msg =
        slean_core::rt::trace::TraceM::add_message_context(m, slean_core::rt::message::of_expr(e))?;
    Ok(Suggestion::mk(
        SuggestionText::tsyntax(TERM.get().clone(), stx),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::some(msg),
        lean_types::Option::none(),
    ))
}

/// `addSuggestion ref s origSpan? header codeActionPrefix? diffGranularity footer`: logs
/// `header`, the suggestion's widget and `footer` at `ref`.
#[allow(clippy::too_many_arguments)]
pub fn add_suggestion(
    c: &mut CoreM<'_>,
    r#ref: &Syntax,
    s: Suggestion,
    orig_span: lean_types::Option<Syntax>,
    header: &LString,
    code_action_prefix: lean_types::Option<LString>,
    diff_granularity: DiffGranularity,
    footer: MessageData,
) -> CoreResult<()> {
    let hint_suggestion =
        HintSuggestion::mk(s, orig_span, lean_types::Option::none(), diff_granularity);
    let suggs = lean_calls::lean::meta::hint::mk_suggestions_message(
        c,
        &LArray::from_vec(vec![hint_suggestion]),
        r#ref.clone(),
        code_action_prefix,
        false,
    )?;
    orig::log_info_at_at_add_suggestion(
        c,
        r#ref,
        m!(
            slean_core::rt::message::of_str(header.as_str()),
            suggs,
            footer
        ),
    )
    .map(drop)
}

/// `addSuggestions ref suggestions origSpan? header style? codeActionPrefix? diffGranularity
/// footer`: the suggestions as one "try these" list (`style?` is unused).
#[allow(clippy::too_many_arguments)]
pub fn add_suggestions(
    c: &mut CoreM<'_>,
    r#ref: &Syntax,
    suggestions: &LArray<Suggestion>,
    orig_span: lean_types::Option<Syntax>,
    header: &LString,
    code_action_prefix: lean_types::Option<LString>,
    diff_granularity: DiffGranularity,
    footer: MessageData,
) -> CoreResult<()> {
    if suggestions.is_empty() {
        return orig::throw_error_at_at_add_suggestions(
            c,
            r#ref,
            slean_core::rt::message::of_str("No suggestions available"),
        )
        .map(drop);
    }
    let hint_suggestions: Vec<HintSuggestion> = suggestions
        .iter()
        .map(|s| {
            HintSuggestion::mk(
                s.clone(),
                orig_span.clone(),
                lean_types::Option::none(),
                diff_granularity,
            )
        })
        .collect();
    let suggs = lean_calls::lean::meta::hint::mk_suggestions_message(
        c,
        &LArray::from_vec(hint_suggestions),
        r#ref.clone(),
        code_action_prefix,
        true,
    )?;
    orig::log_info_at_at_add_suggestion(
        c,
        r#ref,
        m!(
            slean_core::rt::message::of_str(header.as_str()),
            suggs,
            footer
        ),
    )
    .map(drop)
}

/// `evalTacticWithState initialState tac expectedType?`: `tac` replayed in `initialState`
/// without recovery or `sorry` on elaboration errors; with `expectedType?`, the resulting goal
/// must be it (up to instantiation). The current state is restored after, in every case.
fn eval_tactic_with_state(
    t: &mut TacticM<'_>,
    initial_state: &TacticSavedState,
    tac: &TSyntax,
    expected_type: Option<&Expr>,
) -> TacticResult<()> {
    let curr_state = t.save_state()?;
    t.restore(initial_state, false)?;
    let r = (|| {
        let ctx = t.inner().ctx().clone().with_err_to_sorry(false);
        t.with_term_ctx_tactic(&ctx, |t| {
            t.without_recover(|t| {
                slean_tactic::elab::tactic::basic::eval_tactic(t, tac.raw().clone())
            })
        })?;
        if let Some(expected_type) = expected_type {
            let g = slean_tactic::elab::tactic::basic::get_main_goal(t)?;
            let ty = slean_tactic::meta::tactic::util::get_type(meta(t), &g)?;
            let ty = slean_meta::basic::MetaOps::instantiate_mvars(meta(t), ty);
            let expected =
                slean_meta::basic::MetaOps::instantiate_mvars(meta(t), expected_type.clone());
            if !slean_tactic::calls::expr_eqv(&ty, &expected) {
                return slean_tactic::meta::tactic::util::throw_error(
                    meta(t),
                    slean_core::rt::message::of_str("Tactic did not produce expected goal"),
                );
            }
        }
        Ok(())
    })();
    // `finally`: the restore runs either way, and its own failure wins.
    t.restore(&curr_state, false)?;
    r
}

/// `isValidTactic initialState tac expectedType?`: whether `tac` succeeds when replayed in
/// `initialState`.
pub fn is_valid_tactic(
    t: &mut TacticM<'_>,
    initial_state: &TacticSavedState,
    tac: &TSyntax,
    expected_type: Option<&Expr>,
) -> TacticResult<bool> {
    t.try_catch_restore(
        |t| {
            eval_tactic_with_state(t, initial_state, tac, expected_type)?;
            Ok(true)
        },
        |_, _| Ok(false),
    )
}

/// `mkFailedToMakeTacticMsg targetKind invalidTactic`.
fn mk_failed_to_make_tactic_msg(
    target_kind: MessageData,
    invalid_tactic: MessageData,
) -> MessageData {
    m!(
        "found ",
        target_kind,
        ", but the corresponding tactic failed:",
        slean_core::rt::message::indent_d(invalid_tactic),
        "\n\nIt may be possible to correct this proof by adding type annotations, explicitly specifying implicit arguments, or eliminating unnecessary function abstractions."
    )
}

/// `addExactSuggestion ref e origSpan? addSubgoalsMsg codeActionPrefix? checkState?
/// tacticErrorAsInfo`: an `exact e` (or `refine e`) suggestion.
#[allow(clippy::too_many_arguments)]
pub fn add_exact_suggestion(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    e: Expr,
    orig_span: lean_types::Option<Syntax>,
    add_subgoals_msg: bool,
    code_action_prefix: lean_types::Option<LString>,
    check_state: lean_types::Option<TacticSavedState>,
    tactic_error_as_info: bool,
) -> TacticResult<()> {
    let r = orig::add_exact_suggestion_core(t, add_subgoals_msg, check_state, e)?;
    match r.view() {
        SumView::Inl { val: suggestion } => add_suggestion(
            core(meta(t)),
            r#ref,
            suggestion.clone(),
            orig_span,
            &LString::new("Try this:"),
            code_action_prefix,
            DiffGranularity::None,
            lean_calls::lean::message::NIL.get().clone(),
        ),
        SumView::Inr { val: message } => {
            if tactic_error_as_info {
                orig::log_info_at_add_exact_suggestion(t, message.clone()).map(drop)
            } else {
                slean_tactic::meta::tactic::util::throw_error(meta(t), message.clone())
            }
        }
    }
}

/// `addExactSuggestions ref es origSpan? addSubgoalsMsg codeActionPrefix? checkState?
/// tacticErrorAsInfo`: the suggestions that could be generated, then a message for each that
/// could not.
#[allow(clippy::too_many_arguments)]
pub fn add_exact_suggestions(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    es: &LArray<Expr>,
    orig_span: lean_types::Option<Syntax>,
    add_subgoals_msg: bool,
    code_action_prefix: lean_types::Option<LString>,
    check_state: lean_types::Option<TacticSavedState>,
    tactic_error_as_info: bool,
) -> TacticResult<()> {
    let mut suggestion_or_messages: Vec<Sum<Suggestion, MessageData>> = Vec::new();
    for e in es.iter() {
        suggestion_or_messages.push(orig::add_exact_suggestion_core(
            t,
            add_subgoals_msg,
            check_state.clone(),
            e.clone(),
        )?);
    }
    let mut suggestions: Vec<Suggestion> = Vec::new();
    let mut messages: Vec<MessageData> = Vec::new();
    for s in &suggestion_or_messages {
        match s.view() {
            SumView::Inl { val } => suggestions.push(val.clone()),
            SumView::Inr { val } => {
                if !tactic_error_as_info {
                    return slean_tactic::meta::tactic::util::throw_error(meta(t), val.clone());
                }
                messages.push(val.clone());
            }
        }
    }
    add_suggestions(
        core(meta(t)),
        r#ref,
        &LArray::from_vec(suggestions),
        orig_span,
        &LString::new("Try these:"),
        code_action_prefix,
        DiffGranularity::None,
        lean_calls::lean::message::NIL.get().clone(),
    )?;
    for message in messages {
        orig::log_info_at_add_exact_suggestion(t, message)?;
    }
    Ok(())
}

/// `addTermSuggestion ref e origSpan? header codeActionPrefix?`.
pub fn add_term_suggestion(
    m: &mut MetaM<'_>,
    r#ref: &Syntax,
    e: &Expr,
    orig_span: lean_types::Option<Syntax>,
    header: &LString,
    code_action_prefix: lean_types::Option<LString>,
) -> MetaResult<()> {
    let s = delab_to_refinable_suggestion(m, e)?;
    add_suggestion(
        core(m),
        r#ref,
        s,
        orig_span,
        header,
        code_action_prefix,
        DiffGranularity::None,
        lean_calls::lean::message::NIL.get().clone(),
    )
}

/// `addTermSuggestions ref es origSpan? header codeActionPrefix?`.
pub fn add_term_suggestions(
    m: &mut MetaM<'_>,
    r#ref: &Syntax,
    es: &LArray<Expr>,
    orig_span: lean_types::Option<Syntax>,
    header: &LString,
    code_action_prefix: lean_types::Option<LString>,
) -> MetaResult<()> {
    let mut suggestions = Vec::new();
    for e in es.iter() {
        suggestions.push(delab_to_refinable_suggestion(m, e)?);
    }
    add_suggestions(
        core(m),
        r#ref,
        &LArray::from_vec(suggestions),
        orig_span,
        header,
        code_action_prefix,
        DiffGranularity::None,
        lean_calls::lean::message::NIL.get().clone(),
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn delab_to_refinable_suggestion(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Suggestion> {
        crate::init_ports();
        super::delab_to_refinable_suggestion(m, &e)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_suggestion(
        c: &mut CoreM<'_>,
        r#ref: Syntax,
        s: Suggestion,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        code_action_prefix: lean_types::Option<LString>,
        diff_granularity: DiffGranularity,
        footer: MessageData,
    ) -> CoreResult<Obj> {
        crate::init_ports();
        super::add_suggestion(
            c,
            &r#ref,
            s,
            orig_span,
            &header,
            code_action_prefix,
            diff_granularity,
            footer,
        )
        .map(|()| Obj::boxed(0))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_suggestions(
        c: &mut CoreM<'_>,
        r#ref: Syntax,
        suggestions: LArray<Suggestion>,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        _style: lean_types::Option<lean_types::lean::data::json::basic::Json>,
        code_action_prefix: lean_types::Option<LString>,
        diff_granularity: DiffGranularity,
        footer: MessageData,
    ) -> CoreResult<Obj> {
        crate::init_ports();
        super::add_suggestions(
            c,
            &r#ref,
            &suggestions,
            orig_span,
            &header,
            code_action_prefix,
            diff_granularity,
            footer,
        )
        .map(|()| Obj::boxed(0))
    }

    pub fn eval_tactic_with_state(
        t: &mut TacticM<'_>,
        initial_state: TacticSavedState,
        tac: TSyntax,
        expected_type: lean_types::Option<Expr>,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::eval_tactic_with_state(t, &initial_state, &tac, expected_type.get())
            .map(|()| Obj::boxed(0))
    }

    pub fn is_valid_tactic(
        t: &mut TacticM<'_>,
        initial_state: TacticSavedState,
        tac: TSyntax,
        expected_type: lean_types::Option<Expr>,
    ) -> TacticResult<bool> {
        crate::init_ports();
        super::is_valid_tactic(t, &initial_state, &tac, expected_type.get())
    }

    pub fn mk_failed_to_make_tactic_msg(
        target_kind: MessageData,
        invalid_tactic: MessageData,
    ) -> MessageData {
        crate::init_ports();
        super::mk_failed_to_make_tactic_msg(target_kind, invalid_tactic)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_exact_suggestion(
        t: &mut TacticM<'_>,
        r#ref: Syntax,
        e: Expr,
        orig_span: lean_types::Option<Syntax>,
        add_subgoals_msg: bool,
        code_action_prefix: lean_types::Option<LString>,
        check_state: lean_types::Option<TacticSavedState>,
        tactic_error_as_info: bool,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::add_exact_suggestion(
            t,
            &r#ref,
            e,
            orig_span,
            add_subgoals_msg,
            code_action_prefix,
            check_state,
            tactic_error_as_info,
        )
        .map(|()| Obj::boxed(0))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_exact_suggestions(
        t: &mut TacticM<'_>,
        r#ref: Syntax,
        es: LArray<Expr>,
        orig_span: lean_types::Option<Syntax>,
        add_subgoals_msg: bool,
        code_action_prefix: lean_types::Option<LString>,
        check_state: lean_types::Option<TacticSavedState>,
        tactic_error_as_info: bool,
    ) -> TacticResult<Obj> {
        crate::init_ports();
        super::add_exact_suggestions(
            t,
            &r#ref,
            &es,
            orig_span,
            add_subgoals_msg,
            code_action_prefix,
            check_state,
            tactic_error_as_info,
        )
        .map(|()| Obj::boxed(0))
    }

    pub fn add_term_suggestion(
        m: &mut MetaM<'_>,
        r#ref: Syntax,
        e: Expr,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        code_action_prefix: lean_types::Option<LString>,
    ) -> MetaResult<Obj> {
        crate::init_ports();
        super::add_term_suggestion(m, &r#ref, &e, orig_span, &header, code_action_prefix)
            .map(|()| Obj::boxed(0))
    }

    pub fn add_term_suggestions(
        m: &mut MetaM<'_>,
        r#ref: Syntax,
        es: LArray<Expr>,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        code_action_prefix: lean_types::Option<LString>,
    ) -> MetaResult<Obj> {
        crate::init_ports();
        super::add_term_suggestions(m, &r#ref, &es, orig_span, &header, code_action_prefix)
            .map(|()| Obj::boxed(0))
    }

    use lean_obj::Obj;
}
