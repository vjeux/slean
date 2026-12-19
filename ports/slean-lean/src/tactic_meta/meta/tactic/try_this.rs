//! `Lean.Meta.Tactic.TryThis` (`Lean/Meta/Tactic/TryThis.lean`): "Try this" suggestions, as an
//! info message with a widget and a code action, and the tactic-specific helpers (`exact`,
//! `refine`, term suggestions) that replay a generated tactic to validate it.
//!
//! Stay compiled: the code action provider (server code), the functions built from syntax
//! quotations (`mkValidatedTactic`, `mkExactSuggestionSyntax`, `addHaveSuggestion`,
//! `addRewriteSuggestion`), `delabToRefinableSyntax` and `addExactSuggestionCore` (inlined
//! `withOptions` and `withExposedNames`); this module's ports call them.

use crate::core::rt::core_m::CoreResult;
use crate::m;
use crate::meta::imports::MetaResult;
use crate::tactic::runtime::{TacticCtxOps, TacticOps, TacticResult};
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

crate::name! {
    TERM = "term",
    TACTIC = "tactic",
    PP_MVARS = "pp.mvars",
    PP_MVARS_ANONYMOUS = "pp.mvars.anonymous",
    EXPOSE_NAMES = "Lean.Parser.Tactic.exposeNames",
    RW_RULE = "Lean.Parser.Tactic.rwRule",
    RW_SEQ = "Lean.Parser.Tactic.rwSeq",
    RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq",
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    LOCATION = "Lean.Parser.Tactic.location",
    LOCATION_HYP = "Lean.Parser.Tactic.locationHyp",
    TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    PAREN = "Lean.Parser.Tactic.paren",
    EXACT = "Lean.Parser.Tactic.exact",
    REFINE = "Lean.Parser.Tactic.refine",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

fn core<'a, 'b>(m: &'a mut MetaM<'b>) -> &'a mut CoreM<'b> {
    m.inner_mut()
}

/// `delabToRefinableSuggestion e`: `e` delaborated for `refine`, shown as `e` itself.
pub fn delab_to_refinable_suggestion(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Suggestion> {
    let stx = delab_to_refinable_syntax(m, e)?;
    let msg = crate::core::rt::trace::TraceM::add_message_context(
        m,
        crate::core::rt::message::of_expr(e),
    )?;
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
    let suggs = crate::meta::hint::exports::mk_suggestions_message(
        c,
        &LArray::from_vec(vec![hint_suggestion]),
        r#ref.clone(),
        code_action_prefix,
        false,
    )?;
    crate::core::rt::log::log_info_at(
        c,
        r#ref,
        m!(
            crate::core::rt::message::of_str(header.as_str()),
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
        return crate::tactic_meta::helpers::throw_error_at(
            c,
            r#ref,
            crate::core::rt::message::of_str("No suggestions available"),
        );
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
    let suggs = crate::meta::hint::exports::mk_suggestions_message(
        c,
        &LArray::from_vec(hint_suggestions),
        r#ref.clone(),
        code_action_prefix,
        true,
    )?;
    crate::core::rt::log::log_info_at(
        c,
        r#ref,
        m!(
            crate::core::rt::message::of_str(header.as_str()),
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
                crate::tactic::elab::tactic::basic::eval_tactic(t, tac.raw().clone())
            })
        })?;
        if let Some(expected_type) = expected_type {
            let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
            let ty = crate::tactic::meta::tactic::util::get_type(meta(t), &g)?;
            let ty = crate::meta::basic::MetaOps::instantiate_mvars(meta(t), ty);
            let expected =
                crate::meta::basic::MetaOps::instantiate_mvars(meta(t), expected_type.clone());
            if !crate::tactic::calls::expr_eqv(&ty, &expected) {
                return crate::tactic::meta::tactic::util::throw_error(
                    meta(t),
                    crate::core::rt::message::of_str("Tactic did not produce expected goal"),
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
        crate::core::rt::message::indent_d(invalid_tactic),
        "\n\nIt may be possible to correct this proof by adding type annotations, explicitly specifying implicit arguments, or eliminating unnecessary function abstractions."
    )
}

/// `withOptions f`'s context (`MonadWithOptions CoreM`): the options replaced (unchanged, with
/// Lean's panic, inside a computation recording its dependencies), their flags and
/// `maxRecDepth` with them; the kernel's diagnostics flag is switched to match first, in the
/// environment.
fn with_options_ctx(
    c: &mut CoreM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
) -> lean_types::lean::core_m::Context {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::imports as li;
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let ctx = c.ctx().clone();
    let opts = ctx.to_cold().options().clone();
    let options = if ctx.is_recording_deps() {
        crate::env::globals::core_report_violation(opts)
    } else {
        f(opts)
    };
    let flags = li::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if li::kernel_is_diagnostics_enabled(&c.env()) != diag {
        c.modify_env(|env| li::kernel_enable_diag(env, diag));
    }
    let (name, default) = li::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &name, default);
    let cold = ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(lean_obj::Nat::small(max_rec_depth));
    lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags)
}

/// `opts.set name false`, a `Bool` option.
fn set_false(
    name: lean_types::init::prelude::Name,
) -> impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options
{
    move |o| crate::data::data::options::set_bool(o, name, false)
}

/// `delabToRefinableSyntax e`: `e` delaborated for `refine` (anonymous metavariables as `?_`).
pub fn delab_to_refinable_syntax(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<TSyntax> {
    let ctx = with_options_ctx(core(m), set_false(PP_MVARS_ANONYMOUS.get().clone()));
    let e = e.clone();
    m.with_inner(
        |c| c.rebind(&ctx),
        |m| {
            use slean_rt::containers::TreeMapExt;
            crate::pp::delab_basic::entries7::delab_at_meta(
                m,
                e,
                lean_types::lean_std::data::tree_map::basic::TreeMap::empty(),
            )
        },
    )
}

/// `withExposedNames k`: `k` in the local context with inaccessible and shadowed names exposed,
/// at a new metavariable context depth.
pub(crate) fn with_exposed_names<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use crate::meta::basic::MetaOps;
    let lctx = crate::tactic::meta::tactic::expose_names::exports::get_lctx_with_exposed_names(m)?;
    let insts = m.local_instances().clone();
    m.with_new_mctx_depth(false, |m| m.with_local_context(lctx, insts, k))
}

/// `mkValidatedTactic tac msg initialState expectedType?`: `tac` when it succeeds in
/// `initialState`, else `(expose_names; tac)` when that does, else `none`. The `(expose_names;
/// _)` form (not `· expose_names; _`) avoids spurious tactic-abort exceptions for tactics that
/// may not close the goal.
fn mk_validated_tactic(
    t: &mut TacticM<'_>,
    tac: &TSyntax,
    msg: &MessageData,
    initial_state: &TacticSavedState,
    expected_type: Option<&Expr>,
) -> TacticResult<Option<(TSyntax, MessageData)>> {
    use crate::core::rt::core_m::CoreOps;
    use crate::tactic_meta::quote::{atom, info, node, null_node, tsyntax};
    // v4.35 factored the two replays into `isValidTactic`; v4.34's `try … catch _` around
    // `evalTacticWithState` behaves the same (no `if_else_ge_4_35!`).
    if is_valid_tactic(t, initial_state, tac, expected_type)? {
        return Ok(Some((tac.clone(), msg.clone())));
    }
    let i = info(&meta(t).inner().ref_());
    let expose_names = node(&i, EXPOSE_NAMES.get(), vec![atom(&i, "expose_names")]);
    let seq = null_node(&i, vec![expose_names, atom(&i, ";"), tac.raw().clone()]);
    let tac_seq = node(
        &i,
        TACTIC_SEQ.get(),
        vec![node(&i, TACTIC_SEQ1_INDENTED.get(), vec![seq])],
    );
    let tac = tsyntax(node(
        &i,
        PAREN.get(),
        vec![atom(&i, "("), tac_seq, atom(&i, ")")],
    ));
    if is_valid_tactic(t, initial_state, &tac, expected_type)? {
        Ok(Some((tac, m!("(expose_names; ", msg.clone(), ")"))))
    } else {
        Ok(None)
    }
}

/// `mkExactSuggestionSyntax e useRefine`: `exact e` (or `refine e`) and its message with hover
/// information, generated with exposed names (no unprintable characters).
fn mk_exact_suggestion_syntax(
    m: &mut MetaM<'_>,
    e: &Expr,
    use_refine: bool,
) -> MetaResult<(TSyntax, MessageData)> {
    use crate::core::rt::core_m::CoreOps;
    use crate::tactic_meta::quote::{atom, info, node, tsyntax};
    let ctx = with_options_ctx(core(m), set_false(PP_MVARS.get().clone()));
    m.with_inner(
        |c| c.rebind(&ctx),
        |m| {
            with_exposed_names(m, |m| {
                let expr_stx = delab_to_refinable_syntax(m, e)?;
                let i = info(&m.inner().ref_());
                let tac = if use_refine {
                    tsyntax(node(
                        &i,
                        REFINE.get(),
                        vec![atom(&i, "refine"), expr_stx.raw().clone()],
                    ))
                } else {
                    tsyntax(node(
                        &i,
                        EXACT.get(),
                        vec![atom(&i, "exact"), expr_stx.raw().clone()],
                    ))
                };
                // The message context added here, for the exposed names.
                let expr_message = crate::core::rt::trace::TraceM::add_message_context(
                    m,
                    crate::core::rt::message::of_expr(e),
                )?;
                let tac_message = if use_refine {
                    m!("refine ", expr_message)
                } else {
                    m!("exact ", expr_message)
                };
                Ok((tac, tac_message))
            })
        },
    )
}

/// `addExactSuggestionCore addSubgoalsMsg checkState? e`: the `exact e` (or `refine e`)
/// suggestion, validated in `checkState?` when given (with `expose_names` if needed), or the
/// message saying the generated tactic failed.
fn add_exact_suggestion_core(
    t: &mut TacticM<'_>,
    add_subgoals_msg: bool,
    check_state: Option<&TacticSavedState>,
    e: &Expr,
) -> TacticResult<Sum<Suggestion, MessageData>> {
    let ctx = with_options_ctx(core(meta(t)), set_false(PP_MVARS.get().clone()));
    t.with_core_ctx_tactic(&ctx, |t| {
        let mvars = crate::meta::collect_mvars::exports::get_mvars(meta(t), e.clone())?;
        let has_mvars = !mvars.is_empty();
        let (suggestion, message_data) = mk_exact_suggestion_syntax(meta(t), e, has_mvars)?;
        let Some(check_state) = check_state else {
            return Ok(Sum::inl(tactic_suggestion(
                &suggestion,
                lean_types::Option::none(),
                None,
            )));
        };
        let validated = mk_validated_tactic(t, &suggestion, &message_data, check_state, None)?;
        let Some((suggestion, message_data)) = validated else {
            let message_data = m!("(expose_names; ", message_data, ")");
            return Ok(Sum::inr(mk_failed_to_make_tactic_msg(
                m!("a ", if has_mvars { "partial " } else { "" }, "proof"),
                message_data,
            )));
        };
        let post_info = if !add_subgoals_msg || mvars.is_empty() {
            lean_types::Option::none()
        } else {
            use lean_types::init::data::format::basic::Format;
            let mut s = String::from("\n-- Remaining subgoals:");
            for g in mvars.iter() {
                let ty = crate::tactic::meta::tactic::util::get_type(meta(t), g)?;
                let ty = crate::meta::basic::MetaOps::instantiate_mvars(meta(t), ty);
                let e = with_exposed_names(meta(t), |m| {
                    crate::pp::pretty_printer::entries3::pp_expr(m, ty)
                })?;
                let f = Format::append(Format::text(LString::new("\n-- ⊢ ")), e);
                let p = slean_init::core_data::init::data::format::basic::pretty(
                    f,
                    &lean_obj::Nat::small(120),
                    lean_obj::Nat::small(0),
                    lean_obj::Nat::small(0),
                );
                s.push_str(p.as_str());
            }
            lean_types::Option::some(LString::new(&s))
        };
        Ok(Sum::inl(tactic_suggestion(
            &suggestion,
            post_info,
            Some(message_data),
        )))
    })
}

crate::name! {
    K_TACTIC_LET = "Lean.Parser.Tactic.tacticLet__",
    K_TACTIC_HAVE = "Lean.Parser.Tactic.tacticHave__",
    K_LET_CONFIG = "Lean.Parser.Term.letConfig",
    K_LET_DECL = "Lean.Parser.Term.letDecl",
    K_LET_ID_DECL = "Lean.Parser.Term.letIdDecl",
    K_LET_ID = "Lean.Parser.Term.letId",
    K_TYPE_SPEC = "Lean.Parser.Term.typeSpec",
    K_HYGIENE_INFO = "hygieneInfo",
    N_UNDERSCORE = "_",
    NS_LEAN = "Lean",
    NS_LEAN_META = "Lean.Meta",
    NS_LEAN_META_TACTIC = "Lean.Meta.Tactic",
    NS_LEAN_META_TACTIC_TRY_THIS = "Lean.Meta.Tactic.TryThis",
    NS_LEAN_PRETTY_PRINTER = "Lean.PrettyPrinter",
    NS_LEAN_ELAB = "Lean.Elab",
    NS_LEAN_ELAB_TACTIC = "Lean.Elab.Tactic",
    NS_LEAN_SERVER = "Lean.Server",
    NS_LEAN_SERVER_REQUEST_M = "Lean.Server.RequestM",
}

/// The namespaces open where `addHaveSuggestion`'s quotations are written, as their
/// `hygieneInfo` identifiers carry them (the compiled closed term's list).
fn have_hygiene_namespaces() -> Vec<lean_types::init::prelude::Name> {
    let (lean, meta, meta_tactic, try_this) = (
        NS_LEAN.get(),
        NS_LEAN_META.get(),
        NS_LEAN_META_TACTIC.get(),
        NS_LEAN_META_TACTIC_TRY_THIS.get(),
    );
    let (pp, elab, elab_tactic, server, request_m) = (
        NS_LEAN_PRETTY_PRINTER.get(),
        NS_LEAN_ELAB.get(),
        NS_LEAN_ELAB_TACTIC.get(),
        NS_LEAN_SERVER.get(),
        NS_LEAN_SERVER_REQUEST_M.get(),
    );
    [
        try_this,
        meta,
        meta,
        meta,
        pp,
        pp,
        pp,
        elab_tactic,
        elab_tactic,
        elab_tactic,
        elab,
        elab,
        elab,
        lean,
        request_m,
        request_m,
        server,
        server,
        meta,
        meta,
        pp,
        pp,
        elab_tactic,
        elab_tactic,
        meta_tactic,
        elab,
        elab,
        lean,
    ]
    .iter()
    .map(|n| (*n).clone())
    .collect()
}

/// `addHaveSuggestion ref h? t? e origSpan? checkState?`: a `have h : t := e` suggestion (`let`
/// when `e` is not a proof; `h` and `: t` optional).
#[allow(clippy::too_many_arguments)]
pub fn add_have_suggestion(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    h_q: Option<&lean_types::init::prelude::Name>,
    t_q: Option<&Expr>,
    e: &Expr,
    orig_span_q: lean_types::Option<Syntax>,
    check_state_q: Option<&TacticSavedState>,
) -> TacticResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::message::{of_expr, of_name};
    let ty = crate::meta::basic::MetaOps::infer_type(meta(t), e.clone())?;
    let prop = crate::tactic::calls::is_prop(meta(t), ty)?;
    let (tac, msg) = with_exposed_names(meta(t), |m| -> MetaResult<(TSyntax, MessageData)> {
        let estx = delab_to_refinable_syntax(m, e)?;
        let q = crate::tactic::quote::Q::new(m.inner().context());
        // `let`/`have` `[letConfig] letDecl[letIdDecl[letId, binders, type?, ":=", value]]`
        let mk = |kind: &'static lean_obj::LeanLazy<lean_types::init::prelude::Name>,
                  kw: &str,
                  id: Syntax,
                  ty: Option<Syntax>| {
            let ty = match ty {
                Some(ty) => q.null(vec![q.node_of(K_TYPE_SPEC.get(), vec![q.atom(":"), ty])]),
                None => q.null(vec![]),
            };
            q.node_of(
                kind.get(),
                vec![
                    q.atom(kw),
                    q.node_of(K_LET_CONFIG.get(), vec![q.null(vec![])]),
                    q.node_of(
                        K_LET_DECL.get(),
                        vec![q.node_of(
                            K_LET_ID_DECL.get(),
                            vec![
                                q.node_of(K_LET_ID.get(), vec![id]),
                                q.null(vec![]),
                                ty,
                                q.atom(":="),
                                estx.raw().clone(),
                            ],
                        )],
                    ),
                ],
            )
        };
        let ident = |h: &lean_types::init::prelude::Name| crate::tactic::quote::mk_ident(h);
        let this = || {
            let pre = have_hygiene_namespaces()
                .into_iter()
                .map(lean_types::init::prelude::Preresolved::namespace)
                .collect();
            q.node_of(
                K_HYGIENE_INFO.get(),
                vec![q.ident("", &lean_types::init::prelude::Name::anonymous(), pre)],
            )
        };
        let (stx, msg) = if let Some(tt) = t_q {
            let tstx = delab_to_refinable_syntax(m, tt)?.raw().clone();
            if prop {
                match h_q {
                    Some(h) => (
                        mk(&K_TACTIC_HAVE, "have", ident(h), Some(tstx)),
                        m!(
                            "have ",
                            of_name(h),
                            " : ",
                            of_expr(tt),
                            " := ",
                            of_expr(e),
                            ""
                        ),
                    ),
                    None => (
                        mk(&K_TACTIC_HAVE, "have", this(), Some(tstx)),
                        m!("have : ", of_expr(tt), " := ", of_expr(e)),
                    ),
                }
            } else {
                let h = h_q.cloned().unwrap_or_else(|| N_UNDERSCORE.get().clone());
                (
                    mk(&K_TACTIC_LET, "let", ident(&h), Some(tstx)),
                    m!(
                        "let ",
                        of_name(&h),
                        " : ",
                        of_expr(tt),
                        " := ",
                        of_expr(e),
                        ""
                    ),
                )
            }
        } else if prop {
            match h_q {
                Some(h) => (
                    mk(&K_TACTIC_HAVE, "have", ident(h), None),
                    m!("have ", of_name(h), " := ", of_expr(e)),
                ),
                None => (
                    mk(&K_TACTIC_HAVE, "have", this(), None),
                    m!("have := ", of_expr(e)),
                ),
            }
        } else {
            let h = h_q.cloned().unwrap_or_else(|| N_UNDERSCORE.get().clone());
            (
                mk(&K_TACTIC_LET, "let", ident(&h), None),
                m!("let ", of_name(&h), " := ", of_expr(e)),
            )
        };
        let msg = crate::core::rt::trace::TraceM::add_message_context(m, msg)?;
        Ok((TSyntax::from_obj(stx.into_obj()), msg))
    })?;
    let (mut tac, mut msg) = (tac, msg);
    if let Some(check_state) = check_state_q {
        let Some((tac2, msg2)) = mk_validated_tactic(t, &tac, &msg, check_state, None)? else {
            let m = mk_failed_to_make_tactic_msg(m!("a proof"), msg);
            return crate::core::rt::log::log_info(meta(t), m);
        };
        tac = tac2;
        msg = msg2;
    }
    let s = tactic_suggestion(&tac, lean_types::Option::none(), Some(msg));
    add_suggestion(
        meta(t).inner_mut(),
        r#ref,
        s,
        orig_span_q,
        &LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::None,
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}

/// `addRewriteSuggestion ref rules type? loc? origSpan? checkState?`: a `rw [rules] at loc?`
/// suggestion, with the goal after it (`type?`) as a comment, validated in `checkState?`
/// (inserting `expose_names` when needed).
#[allow(clippy::too_many_arguments)]
pub fn add_rewrite_suggestion(
    t: &mut TacticM<'_>,
    r#ref: &Syntax,
    rules: &[(Expr, bool)],
    type_q: &lean_types::lean::data::l_option::LOption<Expr>,
    loc_q: Option<&Expr>,
    orig_span_q: lean_types::Option<Syntax>,
    check_state_q: Option<&TacticSavedState>,
) -> TacticResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::tactic_meta::quote::{atom, info, node, null_node, tsyntax};
    use lean_types::lean::data::l_option::LOptionView;
    let (tac, tac_msg, extra_msg) = with_exposed_names(meta(t), |m| {
        let mut rule_stxs = Vec::with_capacity(rules.len());
        for (e, symm) in rules {
            let term = delab_to_refinable_syntax(m, e)?;
            let i = info(&m.inner().ref_());
            let arrow = if *symm { vec![atom(&i, "←")] } else { vec![] };
            rule_stxs.push(node(
                &i,
                RW_RULE.get(),
                vec![null_node(&i, arrow), term.raw().clone()],
            ));
        }
        let rules_stx = slean_init::core_data::init::meta::defs::mk_sep_array(
            &LArray::from_vec(rule_stxs),
            Syntax::atom(
                lean_types::init::prelude::SourceInfo::none(),
                LString::new(","),
            ),
        );
        let loc = match loc_q {
            Some(loc) => {
                let d = crate::pp::delab_basic::entries7::delab_at_meta(m, loc.clone(), {
                    use slean_rt::containers::TreeMapExt;
                    lean_types::lean_std::data::tree_map::basic::TreeMap::empty()
                })?;
                let i = info(&m.inner().ref_());
                let hyp = node(
                    &i,
                    LOCATION_HYP.get(),
                    vec![null_node(&i, vec![d.raw().clone()])],
                );
                Some(node(&i, LOCATION.get(), vec![atom(&i, "at"), hyp]))
            }
            None => None,
        };
        let i = info(&m.inner().ref_());
        let tac = tsyntax(node(
            &i,
            RW_SEQ.get(),
            vec![
                atom(&i, "rw"),
                node(&i, OPT_CONFIG.get(), vec![null_node(&i, vec![])]),
                node(
                    &i,
                    RW_RULE_SEQ.get(),
                    vec![
                        atom(&i, "["),
                        null_node(&i, rules_stx.iter().cloned().collect()),
                        atom(&i, "]"),
                    ],
                ),
                null_node(&i, loc.into_iter().collect()),
            ],
        ));
        // The message is rebuilt with the rules' `Expr`s embedded, for the hovers.
        let to_message_data = |e: &Expr| {
            if matches!(e.view(), lean_types::lean::expr::ExprView::Const { .. }) {
                crate::pp::pretty_printer::entries5::of_const(e.clone())
            } else {
                crate::core::rt::message::of_expr(e)
            }
        };
        let parts: Vec<MessageData> = rules
            .iter()
            .map(|(e, symm)| m!(if *symm { "← " } else { "" }, to_message_data(e)))
            .collect();
        let rules_msg = crate::data::vocab::message::message_sbracket(
            crate::data::vocab::message::message_join_sep(
                lean_types::List::from_vec(parts),
                crate::core::rt::message::of_str(", "),
            ),
        );
        let tac_msg = match loc_q {
            Some(loc) => m!(
                "rw ",
                rules_msg,
                " at ",
                crate::core::rt::message::of_expr(loc),
                ""
            ),
            None => m!("rw ", rules_msg, ""),
        };
        let tac_msg = crate::core::rt::trace::TraceM::add_message_context(m, tac_msg)?;
        let extra_msg = match type_q.view() {
            LOptionView::Some { a0: ty } => crate::core::rt::trace::TraceM::add_message_context(
                m,
                m!("\n-- ", crate::core::rt::message::of_expr(ty), ""),
            )?,
            LOptionView::None => m!("\n-- no goals"),
            LOptionView::Undef => m!(""),
        };
        Ok((tac, tac_msg, extra_msg))
    })?;
    let (mut tac, mut tac_msg) = (tac, tac_msg);
    if let Some(check_state) = check_state_q {
        let ty = match type_q.view() {
            LOptionView::Some { a0: ty } => Some(ty.clone()),
            _ => None,
        };
        let Some((tac2, tac_msg2)) =
            mk_validated_tactic(t, &tac, &tac_msg, check_state, ty.as_ref())?
        else {
            let tac_msg = m!("(expose_names; ", tac_msg, ")");
            let msg = mk_failed_to_make_tactic_msg(
                m!("an applicable rewrite lemma"),
                m!(tac_msg, extra_msg),
            );
            return crate::core::rt::log::log_info(meta(t), msg);
        };
        tac = tac2;
        tac_msg = tac_msg2;
    }
    let s = tactic_suggestion(
        &tac,
        lean_types::Option::none(),
        Some(m!(tac_msg, extra_msg)),
    );
    add_suggestion(
        meta(t).inner_mut(),
        r#ref,
        s,
        orig_span_q,
        &LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::None,
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}

/// `{ suggestion := tac, postInfo?, messageData? }` for a tactic.
fn tactic_suggestion(
    tac: &TSyntax,
    post_info: lean_types::Option<LString>,
    message_data: Option<MessageData>,
) -> Suggestion {
    Suggestion::mk(
        SuggestionText::tsyntax(TACTIC.get().clone(), tac.clone()),
        lean_types::Option::none(),
        post_info,
        lean_types::Option::none(),
        lean_types::Option::from_option(message_data),
        lean_types::Option::none(),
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
    let r = add_exact_suggestion_core(t, add_subgoals_msg, check_state.get(), &e)?;
    match r.view() {
        SumView::Inl { val: suggestion } => add_suggestion(
            core(meta(t)),
            r#ref,
            suggestion.clone(),
            orig_span,
            &LString::new("Try this:"),
            code_action_prefix,
            DiffGranularity::None,
            crate::lean_globals::lean::message::NIL.get().clone(),
        ),
        SumView::Inr { val: message } => {
            if tactic_error_as_info {
                crate::core::rt::log::log_info(meta(t), message.clone())
            } else {
                crate::tactic::meta::tactic::util::throw_error(meta(t), message.clone())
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
        suggestion_or_messages.push(add_exact_suggestion_core(
            t,
            add_subgoals_msg,
            check_state.get(),
            e,
        )?);
    }
    let mut suggestions: Vec<Suggestion> = Vec::new();
    let mut messages: Vec<MessageData> = Vec::new();
    for s in &suggestion_or_messages {
        match s.view() {
            SumView::Inl { val } => suggestions.push(val.clone()),
            SumView::Inr { val } => {
                if !tactic_error_as_info {
                    return crate::tactic::meta::tactic::util::throw_error(meta(t), val.clone());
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
        crate::lean_globals::lean::message::NIL.get().clone(),
    )?;
    for message in messages {
        crate::core::rt::log::log_info(meta(t), message)?;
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
        crate::lean_globals::lean::message::NIL.get().clone(),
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
        crate::lean_globals::lean::message::NIL.get().clone(),
    )
}

/// `attribute [builtin_widget_module] Hint.tryThisDiffWidget` (TryThis.lean:30): the widget
/// module's value is the declaration's global (slean-meta's generated constant), so this body never
/// runs.
#[lean_obj::builtin_registrar(
    "Lean.Widget.addBuiltinModule",
    names = "Lean.Meta.Hint.tryThisDiffWidget",
    arity = "0",
    decl = "Lean.Meta.Hint.tryThisDiffWidget",
    lean_src = "Lean/Meta/Tactic/TryThis.lean:30"
)]
pub fn try_this_diff_widget_registration() {}

/// `attribute [builtin_widget_module] Hint.textInsertionWidget` (TryThis.lean:31): the widget
/// module's value is the declaration's global (slean-meta's generated constant).
#[lean_obj::builtin_registrar(
    "Lean.Widget.addBuiltinModule",
    names = "Lean.Meta.Hint.textInsertionWidget",
    arity = "0",
    decl = "Lean.Meta.Hint.textInsertionWidget",
    lean_src = "Lean/Meta/Tactic/TryThis.lean:31"
)]
pub fn text_insertion_widget_registration() {}

/// `tryThisProvider params snap` (the builtin code action provider): a quickfix for each
/// `TryThisInfo` in the snapshot's info tree whose syntax spans lines overlapping the requested
/// range, applying its edit to the document.
pub fn try_this_provider(
    params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
    snap: lean_types::lean::server::snapshots::Snapshot,
    rc: &lean_types::lean::server::requests::RequestContext,
) -> lean_obj::LArray<lean_types::lean::server::code_actions::basic::LazyCodeAction> {
    use lean_obj::Value as _;
    use lean_types::lean::data::lsp::basic::{
        PartialResultParams, PartialResultParamsApi as _, WorkDoneProgressParams,
        WorkDoneProgressParamsApi as _,
    };
    use lean_types::lean::data::lsp::basic_aux::{
        PositionApi as _, Range as LspRange, RangeApi as _,
    };
    use lean_types::lean::data::lsp::code_actions::{
        CodeAction, CodeActionApi as _, CodeActionParamsApi as _,
    };
    use lean_types::lean::elab::info_tree::types::{CustomInfoApi as _, Info, InfoView};
    use lean_types::lean::meta::try_this::{TryThisInfo, TryThisInfoApi as _};
    use lean_types::lean::server::code_actions::basic::{LazyCodeAction, LazyCodeActionApi as _};
    use lean_types::lean::server::file_worker::utils::{
        EditableDocumentApi as _, EditableDocumentCoreApi as _,
    };
    use lean_types::lean::server::utils::DocumentMetaApi as _;
    let doc = rc.doc().clone();
    let text = doc.to_editable_document_core().meta().text().clone();
    let vid =
        crate::server::server::file_worker::utils::editable_document_versioned_identifier(doc);
    let range = params.range().clone();
    let caps = vec![text.into_obj(), vid.into_obj(), range.into_obj()];
    let f = lean_obj::closure::Closure::from_fn_with(caps, 3, |caps, mut args| {
        let result = lean_obj::LArray::<LazyCodeAction>::from_obj(args.remove(2));
        let info = Info::from_obj(args.remove(1));
        let InfoView::OfCustomInfo { i } = info.view() else {
            return result.into_obj();
        };
        let Some(v) = crate::elab::linter::info_util::dynamic_get(i.value(), N_TRY_THIS_INFO.get())
        else {
            return result.into_obj();
        };
        let tti = TryThisInfo::from_obj(v);
        let Some(stx_range) = crate::data::vocab::syntax::get_range_q(i.stx(), false)
            .get()
            .cloned()
        else {
            return result.into_obj();
        };
        let text = lean_types::lean::data::position::FileMap::cast_ref(&caps[0]).clone();
        let stx_range = crate::data::data::lsp_utf16::utf8_range_to_lsp_range(text, stx_range);
        let params_range = LspRange::cast_ref(&caps[2]);
        if !(stx_range.start().line() <= params_range.end().line()) {
            return result.into_obj();
        }
        if !(params_range.start().line() <= stx_range.end().line()) {
            return result.into_obj();
        }
        let vid =
            lean_types::lean::data::lsp::basic::VersionedTextDocumentIdentifier::cast_ref(&caps[1])
                .clone();
        let edit = crate::data::data::lsp::workspace_edit_of_text_edit(vid, tti.edit().clone());
        let eager = CodeAction::mk(
            WorkDoneProgressParams::mk(lean_types::Option::none()),
            PartialResultParams::mk(lean_types::Option::none()),
            tti.code_action_title().clone(),
            lean_types::Option::some(lean_obj::LString::new("quickfix")),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::some(edit),
            lean_types::Option::none(),
            lean_types::Option::none(),
        );
        result
            .push(LazyCodeAction::mk(eager, lean_types::Option::none()))
            .into_obj()
    });
    let tree = crate::server::server::snapshots::snapshot_info_tree(snap);

    lean_obj::retype(crate::elab::info_tree::util::fold_info(
        f.into_obj(),
        lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new()),
        tree,
    ))
}

crate::name! {
    N_TRY_THIS_INFO = "Lean.Meta.Tactic.TryThis.TryThisInfo",
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    #[lean_obj::builtin_registrar(
        "Lean.Server.addBuiltinCodeActionProvider",
        names = "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.tryThisProvider",
        arity = "4",
        decl = "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.tryThisProvider",
        lean_src = "Lean/Meta/Tactic/TryThis.lean:39"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.tryThisProvider",
        io,
        boxed
    )]
    pub fn try_this_provider(
        params: lean_types::lean::data::lsp::code_actions::CodeActionParams,
        snap: lean_types::lean::server::snapshots::Snapshot,
        rc: &lean_types::lean::server::requests::RequestContext,
    ) -> Result<
        lean_obj::LArray<lean_types::lean::server::code_actions::basic::LazyCodeAction>,
        lean_types::lean::server::requests::RequestError,
    > {
        Ok(super::try_this_provider(params, snap, rc))
    }

    use super::*;

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.addHaveSuggestion", boxed)]
    pub fn add_have_suggestion(
        t: &mut TacticM<'_>,
        r#ref: Syntax,
        h_q: lean_types::Option<lean_types::init::prelude::Name>,
        t_q: lean_types::Option<Expr>,
        e: Expr,
        orig_span_q: lean_types::Option<Syntax>,
        check_state_q: lean_types::Option<TacticSavedState>,
    ) -> TacticResult<()> {
        super::add_have_suggestion(
            t,
            &r#ref,
            h_q.get(),
            t_q.get(),
            &e,
            orig_span_q,
            check_state_q.get(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.TryThis.addRewriteSuggestion",
        boxed,
        types(ret = "()")
    )]
    pub fn add_rewrite_suggestion(
        t: &mut TacticM<'_>,
        r#ref: Syntax,
        rules: lean_types::List<lean_types::Prod<Expr, lean_types::Boxed<bool>>>,
        type_q: lean_types::lean::data::l_option::LOption<Expr>,
        loc_q: lean_types::Option<Expr>,
        orig_span_q: lean_types::Option<Syntax>,
        check_state_q: lean_types::Option<TacticSavedState>,
    ) -> TacticResult<lean_obj::Obj> {
        crate::tactic_meta::init_ports();
        let rules: Vec<(Expr, bool)> = rules
            .iter()
            .map(|p| (p.fst().clone(), p.snd().get()))
            .collect();
        super::add_rewrite_suggestion(
            t,
            &r#ref,
            &rules,
            &type_q,
            loc_q.get(),
            orig_span_q,
            check_state_q.get(),
        )
        .map(|()| lean_obj::Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.mkValidatedTactic",
        boxed
    )]
    pub fn mk_validated_tactic(
        t: &mut TacticM<'_>,
        tac: TSyntax,
        msg: MessageData,
        initial_state: TacticSavedState,
        expected_type: lean_types::Option<Expr>,
    ) -> TacticResult<lean_types::Option<lean_types::Prod<TSyntax, MessageData>>> {
        crate::tactic_meta::init_ports();
        super::mk_validated_tactic(t, &tac, &msg, &initial_state, expected_type.get())
            .map(|r| lean_types::Option::from_option(r.map(|(a, b)| lean_types::Prod::new(a, b))))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.mkExactSuggestionSyntax",
        boxed
    )]
    pub fn mk_exact_suggestion_syntax(
        m: &mut MetaM<'_>,
        e: Expr,
        use_refine: bool,
    ) -> MetaResult<lean_types::Prod<TSyntax, MessageData>> {
        crate::tactic_meta::init_ports();
        super::mk_exact_suggestion_syntax(m, &e, use_refine)
            .map(|(a, b)| lean_types::Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.delabToRefinableSyntax", boxed)]
    pub fn delab_to_refinable_syntax(m: &mut MetaM<'_>, e: Expr) -> MetaResult<TSyntax> {
        crate::tactic_meta::init_ports();
        super::delab_to_refinable_syntax(m, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.addExactSuggestionCore",
        boxed
    )]
    pub fn add_exact_suggestion_core(
        t: &mut TacticM<'_>,
        add_subgoals_msg: bool,
        check_state: lean_types::Option<TacticSavedState>,
        e: Expr,
    ) -> TacticResult<Sum<Suggestion, MessageData>> {
        crate::tactic_meta::init_ports();
        super::add_exact_suggestion_core(t, add_subgoals_msg, check_state.get(), &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.delabToRefinableSuggestion", boxed)]
    pub fn delab_to_refinable_suggestion(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Suggestion> {
        crate::tactic_meta::init_ports();
        super::delab_to_refinable_suggestion(m, &e)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.addSuggestion", boxed, repr(x5 = u8), types(ret = "()"))]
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
        crate::tactic_meta::init_ports();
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
    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.addSuggestions", boxed, red_arg(x0, x1, x2, x3, x5, x6, x7, x8 borrowed, x9 borrowed, void), red_arg_boxed, repr(x6 = u8), types(ret = "()"))]
    pub fn add_suggestions(
        c: &mut CoreM<'_>,
        r#ref: Syntax,
        suggestions: LArray<Suggestion>,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        _style: &lean_types::Option<lean_types::lean::data::json::basic::Json>,
        code_action_prefix: lean_types::Option<LString>,
        diff_granularity: DiffGranularity,
        footer: MessageData,
    ) -> CoreResult<Obj> {
        crate::tactic_meta::init_ports();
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

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.evalTacticWithState",
        boxed,
        types(ret = "()")
    )]
    pub fn eval_tactic_with_state(
        t: &mut TacticM<'_>,
        initial_state: TacticSavedState,
        tac: TSyntax,
        expected_type: lean_types::Option<Expr>,
    ) -> TacticResult<Obj> {
        crate::tactic_meta::init_ports();
        super::eval_tactic_with_state(t, &initial_state, &tac, expected_type.get())
            .map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.isValidTactic", boxed)]
    pub fn is_valid_tactic(
        t: &mut TacticM<'_>,
        initial_state: TacticSavedState,
        tac: TSyntax,
        expected_type: lean_types::Option<Expr>,
    ) -> TacticResult<bool> {
        crate::tactic_meta::init_ports();
        super::is_valid_tactic(t, &initial_state, &tac, expected_type.get())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.TryThis.0.Lean.Meta.Tactic.TryThis.mkFailedToMakeTacticMsg"
    )]
    pub fn mk_failed_to_make_tactic_msg(
        target_kind: MessageData,
        invalid_tactic: MessageData,
    ) -> MessageData {
        crate::tactic_meta::init_ports();
        super::mk_failed_to_make_tactic_msg(target_kind, invalid_tactic)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.TryThis.addExactSuggestion",
        boxed,
        types(ret = "()")
    )]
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
        crate::tactic_meta::init_ports();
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
    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.TryThis.addExactSuggestions",
        boxed,
        types(ret = "()")
    )]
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
        crate::tactic_meta::init_ports();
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

    #[lean_obj::lean_export("Lean.Meta.Tactic.TryThis.addTermSuggestion", boxed, types(ret = "()"))]
    pub fn add_term_suggestion(
        m: &mut MetaM<'_>,
        r#ref: Syntax,
        e: Expr,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        code_action_prefix: lean_types::Option<LString>,
    ) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::add_term_suggestion(m, &r#ref, &e, orig_span, &header, code_action_prefix)
            .map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.TryThis.addTermSuggestions",
        boxed,
        types(ret = "()")
    )]
    pub fn add_term_suggestions(
        m: &mut MetaM<'_>,
        r#ref: Syntax,
        es: LArray<Expr>,
        orig_span: lean_types::Option<Syntax>,
        header: LString,
        code_action_prefix: lean_types::Option<LString>,
    ) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::add_term_suggestions(m, &r#ref, &es, orig_span, &header, code_action_prefix)
            .map(|()| Obj::boxed(0))
    }

    use lean_obj::Obj;
}
