//! `Lean.Elab.Tactic.Rewrite` (`Lean/Elab/Tactic/Rewrite.lean`): `rw`/`rewrite`'s elaboration of
//! one rule (`elabRewrite`, `finishElabRewrite`), its application at the target or a hypothesis,
//! and `evalRewriteSeq`.
//!
//! Not ported yet (the compiled originals run): `foldRWRulesSeq` and `withRWRulesSeq`, which save
//! tactic info per rule and try equation theorems, and the generated `elabRewriteConfig`.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::meta::term::TermOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{
    get_main_goal, get_main_target, replace_main_goal, throw_abort_tactic, with_main_context,
};
use crate::tactic::elab::tactic::elab_term::elab_term;
use crate::tactic::elab::tactic::location::{expand_opt_location, with_location};
use crate::tactic::meta::tactic::util::{get_type, throw_tactic_ex};
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Obj, Value};
use lean_types::List;
use lean_types::init::meta::defs::{
    ApplyNewGoals, Config as RewriteConfig, ConfigApi as RewriteConfigApi,
};
use lean_types::init::meta_types::{OccurrencesApi, TransparencyMode as LTransparencyMode};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::rewrite::{RewriteResult, RewriteResultApi};
use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
use lean_types::monad::{MetaFamily, MetaM, TacticM};
use lean_types::prelude::*;

static NAME_REWRITE: LeanStatic<Name> = LeanStatic::new();
static K_EXPLICIT: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REWRITE.set(names::simple("rewrite"));
    K_EXPLICIT.set(crate::tactic::elab::deriving::dotted(&[
        "Lean", "Parser", "Term", "explicit",
    ]));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `{ : Rewrite.Config }`.
pub fn default_rewrite_config() -> RewriteConfig {
    RewriteConfig::mk(
        LTransparencyMode::Reducible,
        true,
        lean_types::init::meta_types::Occurrences::all(),
        ApplyNewGoals::NonDependentFirst,
    )
}

/// `Term.withSynthesize k` (`postpone := .no`) at `TacticM`: `k` with an empty list of pending
/// metavariables, synthesized at the end; the outer pending list restored after it.
pub fn with_synthesize<R>(
    t: &mut TacticM<'_>,
    k: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let saved = t.inner_mut().pending_mvars();
    t.inner_mut().set_pending_mvars(List::nil());
    let r = k(t).and_then(|a| {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            t.inner_mut(),
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
            false,
        )?;
        Ok(a)
    });
    let now: Vec<MVarId> = t.inner_mut().pending_mvars().iter().cloned().collect();
    let mut all = now;
    all.extend(saved.iter().cloned());
    t.inner_mut().set_pending_mvars(List::from_vec(all));
    r
}

/// `withInstancesTypeCheckNote e x`: errors of `x` get a lazy note when `e` is not type-correct
/// at `implicit` transparency.
fn with_instances_type_check_note<R>(
    m: &mut MetaM<'_>,
    e: &Expr,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    // `Meta.mapError x (· ++ typeCheckNote)`: its `try .. catch` (`Core.tryCatch`).
    lean_obj::except::try_catch(m, x, |m, ex| Err(type_check_note(m, e, ex)?))
}

/// `withInstancesTypeCheckNote e x` in `TacticM`.
pub(crate) fn with_instances_type_check_note_tactic<R>(
    t: &mut lean_types::monad::TacticM<'_>,
    e: &Expr,
    x: impl FnOnce(&mut lean_types::monad::TacticM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    lean_obj::except::try_catch(t, x, |t, ex| {
        Err(type_check_note(t.inner_mut().inner_mut(), e, ex)?)
    })
}

/// The error `withInstancesTypeCheckNote e` makes of `ex`: an error message gets the lazy note.
fn type_check_note(m: &mut MetaM<'_>, e: &Expr, ex: Exception) -> MetaResult<Exception> {
    // `Meta.mapError` catches through `Core.tryCatch`, which rethrows runtime exceptions
    // (`maxRecDepth`, `maxHeartbeats`) untouched: `try` must still see them as runtime errors.
    if crate::env::core_m::is_runtime(ex.clone()) {
        return Ok(ex);
    }
    {
        {
            let ExceptionView::Error { r#ref, msg } = ex.view() else {
                return Ok(ex);
            };
            let lazy = Closure::from_monadic_fn_with::<MetaFamily>(
                vec![e.clone().into_obj()],
                0,
                |m, c, _| {
                    let e2 = Expr::cast_ref(&c[0]);
                    let r: MetaResult<MessageData> = lean_obj::except::try_catch(
                        m,
                        |m| {
                            crate::meta::check::exports::check(
                                m,
                                e2.clone(),
                                lean_types::init::meta_types::TransparencyMode::Implicit,
                            )?;
                            Ok(crate::lean_globals::lean::message::NIL.get().clone())
                        },
                        |_, ex: Exception| {
                            let full = calls::exception_to_message_data(&ex);
                            let note = m!(
                                "The target expression is not type-correct under the `implicit` transparency level, which may have triggered the failure. This is usually caused by unfolding of semireducible definitions in prior tactic steps. Use `set_option linter.tacticCheckInstances true` to investigate the source of the issue.\nFull error:",
                                crate::core::rt::message::indent_d(full)
                            );
                            Ok(crate::data::vocab::message::message_note(note))
                        },
                    );
                    r.map(|msg| msg.into_obj())
                        .map_err(|e: Exception| e.into_obj())
                },
            );
            let note = crate::meta::basic_misc::exports::message_data_of_lazy_m(
                lazy.into_obj(),
                LArray::from_vec(vec![e.clone()]),
            );
            // `mapErrorImp`: the composed message gets the current message context.
            use crate::core::rt::trace::TraceM;
            let msg2 = m.add_message_context(calls::message_append(msg.clone(), note))?;
            Ok(Exception::error(r#ref.clone(), msg2))
        }
    }
}

/// `elabRewrite mvarId e stx symm config`: the rule elaborated, `MVarId.rewrite` with it, and only
/// the metavariables created by this rewrite kept as new goals.
pub fn elab_rewrite(
    t: &mut TacticM<'_>,
    mvar_id: &MVarId,
    e: &Expr,
    stx: &Syntax,
    symm: bool,
    config: &RewriteConfig,
) -> TacticResult<RewriteResult> {
    // spec 027 FR21: the rule elaborated and `e` rewritten in one native question.
    if let Some(r) = native_elab_rewrite(t, mvar_id, e, stx, symm, config)? {
        return Ok(r);
    }
    elab_rewrite_meta(t, mvar_id, e, stx, symm, config)
}

/// `elabRewrite` by Meta: the rule elaborated by `elabTerm`, then `MVarId.rewrite`.
fn elab_rewrite_meta(
    t: &mut TacticM<'_>,
    mvar_id: &MVarId,
    e: &Expr,
    stx: &Syntax,
    symm: bool,
    config: &RewriteConfig,
) -> TacticResult<RewriteResult> {
    let saved = calls::mvar_counter(meta(t));
    let thm = elab_term(t, stx, None, true)?;
    if crate::data::util::sorry::has_synthetic_sorry(&thm) {
        return throw_abort_tactic();
    }
    if !calls::occurs_check(meta(t), mvar_id, &thm)? {
        let msg = m!(
            "Occurs check failed: Expression",
            indent_expr(&thm),
            "\ncontains the goal ",
            Expr::mvar(mvar_id.clone())
        );
        return calls::throw_error_at(meta(t), stx, msg);
    }
    let r = with_instances_type_check_note(meta(t), e, |m| {
        crate::tactic::meta::tactic::rewrite::rewrite(
            m,
            mvar_id,
            e.clone(),
            thm.clone(),
            symm,
            config,
        )
    })?;
    let mut kept = Vec::new();
    for g in r.mvar_ids().iter() {
        let d = calls::mctx_get_decl(meta(t), g);
        if d.index() >= &saved {
            kept.push(g.clone());
        }
    }
    Ok(r.with_mvar_ids(List::from_vec(kept)))
}

/// `elabRewrite mvarId e stx symm config` as one native question (spec 027 FR21): the rule
/// lowered for Stage 4c's elaborator, elaborated and rewritten with by the native engine; then
/// `elabTerm`'s effects committed (its macro scopes, term infos and metavariables' error
/// contexts, the instance arguments left pending registered as `elabApp` registers them) and
/// `MVarId.rewrite`'s end. `None`: Meta elaborates and rewrites.
fn native_elab_rewrite(
    t: &mut TacticM<'_>,
    mvar_id: &MVarId,
    e: &Expr,
    stx: &Syntax,
    symm: bool,
    config: &RewriteConfig,
) -> TacticResult<Option<RewriteResult>> {
    use crate::elab::arena_elab;
    use crate::elab::term::term_elab_m as tem;
    use crate::tactic::runtime::TacticCtxOps as _;
    use lean_types::lean::elab::term::term_elab_m::{SyntheticMVarKind, SyntheticMVarKindApi};
    use lean_types::lean::expr::ExprView;
    if meta(t).get_expr_mvar_assignment(mvar_id).is_some() {
        return Ok(None);
    }
    let saved = calls::mvar_counter(meta(t));
    let kind = syntax::kind(stx);
    // `elabTermAux` expands a macro at the rule's root (`(e)`, `show … from …`) with
    // `expandMacroImpl?`, under a fresh macro scope of its own, before it elaborates the
    // expansion; the lowering starts below that step, so such a rule is left to `elabTerm`.
    let env = meta(t).env();
    if !crate::env::keyed_decls_attribute::get_entries(
        crate::lean_globals::lean::elab::util::MACRO_ATTRIBUTE.get(),
        env,
        &kind,
    )
    .is_nil()
    {
        return Ok(None);
    }
    // `elabTermAux`'s `withFreshMacroScope`: the rule takes one macro scope, current while it is
    // lowered (its macros expand under it); a rule left to Meta gives it back.
    let scope = arena_elab::next_macro_scope(t.inner());
    let Some(lowered) = t.with_ref_tactic(stx, |t| {
        tem::with_fresh_macro_scope_r(t.inner_mut(), |m| arena_elab::lower_term(m, stx, &kind, 1))
    })?
    else {
        arena_elab::restore_macro_scope(t.inner_mut(), scope);
        return Ok(None);
    };
    let native = crate::meta::whnf_shadow::rewrite_rule(
        meta(t),
        lowered.fvar_objs(),
        |st, intern_name, fvars| lowered.build(st, intern_name, fvars),
        lowered.info_enabled(),
        arena_elab::is_app_kind(&kind),
        &Expr::mvar(mvar_id.clone()),
        e,
        symm,
        config,
        lowered.aux_full_names(),
    )?;
    let Some(rr) = native else {
        arena_elab::restore_macro_scope(t.inner_mut(), scope);
        return Ok(None);
    };
    lowered.commit(
        t.inner_mut(),
        rr.infos,
        rr.errs,
        rr.skipped_hole_scopes,
        &[],
    )?;
    let heq = rr.heq;
    // `synthesizeAppInstMVars`: an instance argument whose search is stuck is left to
    // `synthesizeSyntheticMVars`, at the rule's syntax.
    t.with_ref_tactic(stx, |t| -> TacticResult<()> {
        for p in &rr.pending {
            let ExprView::Mvar { mvar_id: p } = p.view() else {
                continue;
            };
            tem::register_synthetic_mvar_with_curr_ref(
                t.inner_mut(),
                p.clone(),
                SyntheticMVarKind::type_class(lean_types::Option::none()),
            )?;
            tem::register_mvar_error_implicit_arg_info(
                t.inner_mut(),
                p.clone(),
                stx.clone(),
                heq.clone(),
            )?;
        }
        Ok(())
    })?;
    if crate::data::util::sorry::has_synthetic_sorry(&heq) {
        return throw_abort_tactic();
    }
    let r = with_instances_type_check_note(meta(t), e, |m| {
        m.with_mvar_context(mvar_id, |m| {
            crate::tactic::meta::tactic::rewrite::finish_native(
                m,
                mvar_id,
                config,
                heq.clone(),
                rr.rewritten,
            )
        })
    })?;
    let mut kept = Vec::new();
    for g in r.mvar_ids().iter() {
        let d = calls::mctx_get_decl(meta(t), g);
        if d.index() >= &saved {
            kept.push(g.clone());
        }
    }
    Ok(Some(r.with_mvar_ids(List::from_vec(kept))))
}

/// `finishElabRewrite r`: the new goals left unassigned, the propositions among them made
/// synthetic opaque.
pub fn finish_elab_rewrite(m: &mut MetaM<'_>, r: RewriteResult) -> MetaResult<RewriteResult> {
    let mut gs = Vec::new();
    for g in r.mvar_ids().iter() {
        if m.get_expr_mvar_assignment(g).is_none() {
            gs.push(g.clone());
        }
    }
    for g in &gs {
        m.with_mvar_context(g, |m| {
            let ty = get_type(m, g)?;
            if calls::is_prop(m, ty)? {
                calls::set_mvar_kind(m, g, MetavarKind::SyntheticOpaque);
            }
            Ok(())
        })?;
    }
    Ok(r.with_mvar_ids(List::from_vec(gs)))
}

/// `rewriteTarget stx symm config`.
pub fn rewrite_target(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    symm: bool,
    config: &RewriteConfig,
) -> TacticResult<()> {
    let r = with_synthesize(t, |t| {
        with_main_context(t, |t| {
            let g = get_main_goal(t)?;
            let target = get_main_target(t)?;
            elab_rewrite(t, &g, &target, stx, symm, config)
        })
    })?;
    let r = finish_elab_rewrite(meta(t), r)?;
    let g = get_main_goal(t)?;
    let g2 = crate::tactic::meta::tactic::replace::replace_target_eq(
        meta(t),
        &g,
        r.e_new().clone(),
        r.eq_proof().clone(),
    )?;
    replace_main_goal(t, &List::cons(g2, r.mvar_ids().clone()))
}

/// `rewriteLocalDeclCore stx symm fvarId config`: the hypothesis rewritten; its replacement.
pub fn rewrite_local_decl_core(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    symm: bool,
    fvar_id: &FVarId,
    config: &RewriteConfig,
) -> TacticResult<FVarId> {
    with_main_context(t, |t| {
        let r = with_synthesize(t, |t| {
            with_main_context(t, |t| {
                let d = meta(t).get_fvar_decl(fvar_id)?;
                let ty = match d.view() {
                    LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => {
                        r#type.clone()
                    }
                    _ => unreachable!(),
                };
                let g = get_main_goal(t)?;
                elab_rewrite(t, &g, &ty, stx, symm, config)
            })
        })?;
        let r = finish_elab_rewrite(meta(t), r)?;
        let g = get_main_goal(t)?;
        let res = crate::tactic::meta::tactic::replace::replace_local_decl(
            meta(t),
            &g,
            fvar_id,
            r.e_new().clone(),
            r.eq_proof().clone(),
        )?;
        let (new_fvar, new_goal) = (res.fvar_id.clone(), res.mvar_id.clone());
        replace_main_goal(t, &List::cons(new_goal, r.mvar_ids().clone()))?;
        Ok(new_fvar)
    })
}

/// `rewriteLocalDecl stx symm fvarId config`.
pub fn rewrite_local_decl(
    t: &mut TacticM<'_>,
    stx: &Syntax,
    symm: bool,
    fvar_id: &FVarId,
    config: &RewriteConfig,
) -> TacticResult<()> {
    rewrite_local_decl_core(t, stx, symm, fvar_id, config).map(drop)
}

/// `foldRWRulesSeq token rwRulesSeqStx init x`: `x` folded over the rewrite rules, each under its
/// tactic info; a rule naming a global definition with equation theorems (and not a local) tries
/// each equation theorem in turn.
pub fn fold_rw_rules_seq<A: Clone>(
    t: &mut TacticM<'_>,
    token: &Syntax,
    rw_rules_seq_stx: &Syntax,
    init: A,
    x: &dyn Fn(&mut TacticM<'_>, A, bool, Syntax) -> TacticResult<A>,
) -> TacticResult<A> {
    use crate::tactic::elab::tactic::basic::{
        with_main_context, with_ref, with_tactic_info_context,
    };
    use crate::tactic::runtime::TacticOps;
    use lean_types::init::prelude::SyntaxView;
    let lbrak = syntax::arg(rw_rules_seq_stx, 0);
    let rules: Vec<Syntax> = syntax::args(&syntax::arg(rw_rules_seq_stx, 1))
        .iter()
        .cloned()
        .collect();
    with_tactic_info_context(
        t,
        &crate::tactic::syntax::mk_null_node(vec![token.clone(), lbrak]),
        |_| Ok(()),
    )?;
    let mut acc = init;
    let num_rules = rules.len().div_ceil(2);
    for i in 0..num_rules {
        let rule = rules[i * 2].clone();
        let sep = rules
            .get(i * 2 + 1)
            .cloned()
            .unwrap_or_else(Syntax::missing);
        let acc0 = acc.clone();
        let rule2 = rule.clone();
        let null = crate::tactic::syntax::mk_null_node(vec![rule.clone(), sep]);
        let acc2 = with_tactic_info_context(t, &null, move |t| {
            with_ref(t, &rule2.clone(), move |t| {
                let symm = !syntax::is_none(&syntax::arg(&rule2, 0));
                let term = syntax::arg(&rule2, 1);
                let process_id = |t: &mut TacticM<'_>, id: &Syntax| -> TacticResult<A> {
                    let local = with_main_context(t, |t| {
                        crate::elab::term::term_elab_m::is_local_ident_q(t.inner_mut(), id.clone())
                    })?;
                    if local.get().is_some() {
                        return x(t, acc0.clone(), symm, term.clone());
                    }
                    let decl_name = match t.try_catch_restore(
                        |t| {
                            crate::meta::reserved_name_action::realize_global_const_no_overload(
                                t.inner_mut().inner_mut().inner_mut(),
                                id.clone(),
                            )
                            .map(Some)
                        },
                        |_, _| Ok(None),
                    )? {
                        Some(n) => n,
                        None => return x(t, acc0.clone(), symm, term.clone()),
                    };
                    let eq_thms =
                        crate::meta::eqns::exports::get_eqns_for_q(meta(t), decl_name.clone())?;
                    let Some(eq_thms) = eq_thms.get().cloned() else {
                        return x(t, acc0.clone(), symm, term.clone());
                    };
                    let eq_thms: Vec<Name> = eq_thms.iter().cloned().collect();
                    let hint = if eq_thms.len() == 1 {
                        m!("")
                    } else {
                        let unfold = lean_types::init::prelude::Name::str(
                            decl_name.clone(),
                            crate::lean_globals::lean::meta::eqns::UNFOLD_THM_SUFFIX
                                .get()
                                .clone(),
                        );
                        crate::data::vocab::message::message_hint_prime(m!(
                            "Try rewriting with `",
                            unfold,
                            "`"
                        ))
                    };
                    let c = crate::meta::meta_basic::mk_const_with_fresh_mvar_levels(
                        meta(t),
                        &decl_name,
                    )?;
                    let lctx = meta(t).lctx().clone();
                    crate::elab::term::term_elab_m::add_term_info(
                        t.inner_mut(),
                        id.clone(),
                        c,
                        lean_types::Option::none(),
                        lean_types::Option::some(lctx),
                        crate::tactic::names::anonymous(),
                        false,
                        false,
                        true,
                    )?;
                    // `go eqThms.toList`: each equation theorem, backtracking to the next.
                    fn go<A: Clone>(
                        t: &mut TacticM<'_>,
                        x: &dyn Fn(&mut TacticM<'_>, A, bool, Syntax) -> TacticResult<A>,
                        acc: &A,
                        symm: bool,
                        id: &Syntax,
                        decl_name: &Name,
                        hint: &lean_types::lean::message::MessageData,
                        thms: &[Name],
                    ) -> TacticResult<A> {
                        match thms.split_first() {
                            None => crate::tactic::meta::tactic::util::throw_error(
                                meta(t),
                                m!(
                                    m!(
                                        "Failed to rewrite using equation theorems for `",
                                        crate::data::vocab::message_format::of_const_name_port(
                                            decl_name.clone(),
                                            false
                                        ),
                                        "`"
                                    ),
                                    hint.clone()
                                ),
                            ),
                            Some((thm, rest)) => {
                                let stx = Syntax::from_obj(
                                    slean_init::core_data::init::meta::defs::mk_c_ident_from(
                                        id,
                                        thm.clone(),
                                        false,
                                    )
                                    .into_obj(),
                                );
                                t.or_else(
                                    |t| x(t, acc.clone(), symm, stx),
                                    |t| go(t, x, acc, symm, id, decl_name, hint, rest),
                                )
                            }
                        }
                    }
                    go(t, x, &acc0, symm, id, &decl_name, &hint, &eq_thms)
                };
                match term.view() {
                    SyntaxView::Ident { .. } => process_id(t, &term),
                    _ if syntax::is_node_of(&term, K_EXPLICIT.get(), 2)
                        && matches!(syntax::arg(&term, 1).view(), SyntaxView::Ident { .. }) =>
                    {
                        process_id(t, &syntax::arg(&term, 1))
                    }
                    _ => x(t, acc0.clone(), symm, term.clone()),
                }
            })
        })?;
        acc = acc2;
    }
    Ok(acc)
}

/// `withRWRulesSeq token rwRulesSeqStx x`.
pub fn with_rw_rules_seq(
    t: &mut TacticM<'_>,
    token: &Syntax,
    rw_rules_seq_stx: &Syntax,
    x: &dyn Fn(&mut TacticM<'_>, bool, Syntax) -> TacticResult<()>,
) -> TacticResult<()> {
    fold_rw_rules_seq(t, token, rw_rules_seq_stx, (), &|t, (), symm, term| {
        x(t, symm, term)
    })
}

/// `evalRewriteSeq`: `rw [rules] at loc` / `rewrite [rules] at loc`, each rule through the
/// compiled `withRWRulesSeq`.
pub fn eval_rewrite_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let cfg = crate::tactic::elab::tactic::config_elabs::elab_rewrite_config(
        t,
        syntax::arg(stx, 1),
        default_rewrite_config(),
        true,
    )?;
    let loc = expand_opt_location(&syntax::arg(stx, 3));
    let x = move |t: &mut TacticM<'_>, symm: bool, term: Syntax| -> TacticResult<()> {
        let (c1, c2) = (cfg.clone(), cfg.clone());
        let (term1, term2) = (term.clone(), term);
        with_location(
            t,
            &loc,
            move |t, f| rewrite_local_decl(t, &term1, symm, &f, &c1),
            move |t| rewrite_target(t, &term2, symm, &c2),
            |t, g| {
                let msg = calls::string_to_message_data(
                    "Did not find an occurrence of the pattern in the current goal",
                );
                throw_tactic_ex(meta(t), NAME_REWRITE.get(), &g, Some(&msg))
            },
        )
    };
    with_rw_rules_seq(t, &syntax::arg(stx, 0), &syntax::arg(stx, 2), &x)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.rewriteTarget", boxed)]
    pub fn rewrite_target(
        t: &mut TacticM<'_>,
        stx: Syntax,
        symm: bool,
        config: RewriteConfig,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::rewrite_target(t, &stx, symm, &config)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.rewriteLocalDecl", boxed)]
    pub fn rewrite_local_decl(
        t: &mut TacticM<'_>,
        stx: Syntax,
        symm: bool,
        fvar_id: lean_types::lean::expr::FVarId,
        config: RewriteConfig,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::rewrite_local_decl(t, &stx, symm, &fvar_id, &config)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.foldRWRulesSeq", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn fold_rw_rules_seq(
        t: &mut TacticM<'_>,
        token: Syntax,
        rw_rules_seq_stx: &Syntax,
        init: Obj,
        x: Obj,
    ) -> TacticResult<Obj> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::fold_rw_rules_seq(t, &token, rw_rules_seq_stx, init, &|t, acc, symm, term| {
            x.call(t, vec![acc, Obj::boxed(symm as usize), term.into_obj()])
                .map_err(Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.withRWRulesSeq", boxed)]
    pub fn with_rw_rules_seq(
        t: &mut TacticM<'_>,
        token: Syntax,
        rw_rules_seq_stx: &Syntax,
        x: Obj,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        let x = Closure::from_obj(x);
        super::with_rw_rules_seq(t, &token, rw_rules_seq_stx, &|t, symm, term| {
            x.call(t, vec![Obj::boxed(symm as usize), term.into_obj()])
                .map(drop)
                .map_err(Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.elabRewrite", boxed)]
    pub fn elab_rewrite(
        t: &mut TacticM<'_>,
        mvar_id: MVarId,
        e: Expr,
        stx: Syntax,
        symm: bool,
        config: RewriteConfig,
    ) -> TacticResult<RewriteResult> {
        crate::tactic::init_ports();
        super::elab_rewrite(t, &mvar_id, &e, &stx, symm, &config)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.rewriteLocalDeclCore", boxed)]
    pub fn rewrite_local_decl_core(
        t: &mut TacticM<'_>,
        stx: Syntax,
        symm: bool,
        fvar_id: FVarId,
        config: RewriteConfig,
    ) -> TacticResult<FVarId> {
        crate::tactic::init_ports();
        super::rewrite_local_decl_core(t, &stx, symm, &fvar_id, &config)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.finishElabRewrite", boxed)]
    pub fn finish_elab_rewrite(m: &mut MetaM<'_>, r: RewriteResult) -> MetaResult<RewriteResult> {
        crate::tactic::init_ports();
        super::finish_elab_rewrite(m, r)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rewriteSeq",
        decl = "Lean.Elab.Tactic.evalRewriteSeq",
        lean_src = "Lean/Elab/Tactic/Rewrite.lean:71",
        range = "71:48-78:91",
        selection = "71:52-71:66"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalRewriteSeq", boxed)]
    pub fn eval_rewrite_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_rewrite_seq(t, stx)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_rewrite_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Rewrite_0__Lean_Elab_Tactic_instEvalExprConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Rewrite.0.Lean.Elab.Tactic.instEvalExprConfig", module = "Lean.Elab.Tactic.Rewrite")] pub c_l_private_lean_elab_tactic_rewrite_0_lean_elab_tactic_instevalexprconfig "_private.Lean.Elab.Tactic.Rewrite.0.Lean.Elab.Tactic.instEvalExprConfig" = {
        let v2071_x_1 = boxed(0);
        let v2077_x_1 = s("Config");
        let v2077_x_2 = s("Rewrite");
        let v2077_x_3 = s("Meta");
        let v2077_x_4 = s("Lean");
        let v2071_x_2 = f_l_lean_name_mkstr4(v2077_x_4.clone(), v2077_x_3.clone(), v2077_x_2.clone(), v2077_x_1.clone());
        let v2072_x_1 = f_l_lean_expr_const_override(v2071_x_2.clone(), v2071_x_1.clone());
        let v2073_x_1 = ctor(1, [v2072_x_1.clone()], 0).finish();
        let v2073_x_2 = obj(p_l_private_lean_elab_tactic_rewrite_0_lean_elab_tactic_instevalexprconfig_evalexpr_boxed_0());
        ctor(0, [v2073_x_2.clone(), v2073_x_1.clone()], 0).finish()
    } }
}
