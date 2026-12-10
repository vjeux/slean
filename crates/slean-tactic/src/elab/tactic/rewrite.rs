//! `Lean.Elab.Tactic.Rewrite` (`Lean/Elab/Tactic/Rewrite.lean`): `rw`/`rewrite`'s elaboration of
//! one rule (`elabRewrite`, `finishElabRewrite`), its application at the target or a hypothesis,
//! and `evalRewriteSeq`.
//!
//! Not ported yet (the compiled originals run): `foldRWRulesSeq` and `withRWRulesSeq`, which save
//! tactic info per rule and try equation theorems, and the generated `elabRewriteConfig`.

use crate::calls;
use crate::elab::tactic::basic::{
    get_main_goal, get_main_target, replace_main_goal, throw_abort_tactic, with_main_context,
};
use crate::elab::tactic::elab_term::elab_term;
use crate::elab::tactic::location::{expand_opt_location, with_location};
use crate::meta::tactic::util::{get_type, throw_tactic_ex};
use crate::names;
use crate::runtime::TacticResult;
use crate::syntax;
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
use lean_types::monad::{MetaFamily, MetaM, TacticFamily, TacticM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_meta::term::TermOps;

static NAME_REWRITE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_REWRITE.set(names::simple("rewrite"));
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
        lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars(
            t.inner_mut(),
            1,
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
    match x(m) {
        Ok(r) => Ok(r),
        Err(ex) => Err(type_check_note(m, e, ex)?),
    }
}

/// `withInstancesTypeCheckNote e x` in `TacticM`.
pub(crate) fn with_instances_type_check_note_tactic<R>(
    t: &mut lean_types::monad::TacticM<'_>,
    e: &Expr,
    x: impl FnOnce(&mut lean_types::monad::TacticM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    match x(t) {
        Ok(r) => Ok(r),
        Err(ex) => Err(type_check_note(t.inner_mut().inner_mut(), e, ex)?),
    }
}

/// The error `withInstancesTypeCheckNote e` makes of `ex`: an error message gets the lazy note.
fn type_check_note(m: &mut MetaM<'_>, e: &Expr, ex: Exception) -> MetaResult<Exception> {
    // `Meta.mapError` catches through `Core.tryCatch`, which rethrows runtime exceptions
    // (`maxRecDepth`, `maxHeartbeats`) untouched: `try` must still see them as runtime errors.
    if lean_calls::lean::core_m::is_runtime(ex.clone()) {
        return Ok(ex);
    }
    {
        {
            let ExceptionView::Error { r#ref, msg } = ex.view() else {
                return Ok(ex);
            };
            let e2 = e.clone();
            let lazy = Closure::from_monadic_fn::<MetaFamily>(0, move |m, _| {
                let r: MetaResult<MessageData> = lean_obj::except::try_catch(
                    m,
                    |m| {
                        lean_calls::lean::meta::check::meta_check(
                            m,
                            e2.clone(),
                            lean_types::init::meta_types::TransparencyMode::Implicit as u8,
                        )?;
                        Ok(lean_calls::lean::message::NIL.get().clone())
                    },
                    |_, ex: Exception| {
                        let full = calls::exception_to_message_data(&ex);
                        let note = m!(
                            "The target expression is not type-correct under the `implicit` transparency level, which may have triggered the failure. This is usually caused by unfolding of semireducible definitions in prior tactic steps. Use `set_option linter.tacticCheckInstances true` to investigate the source of the issue.\nFull error:",
                            slean_core::rt::message::indent_d(full)
                        );
                        Ok(lean_calls::lean::message::note(note))
                    },
                );
                r.map(|msg| msg.into_obj())
                    .map_err(|e: Exception| e.into_obj())
            });
            let note = lean_calls::lean::meta::basic::of_lazy_m(
                lazy.into_obj(),
                LArray::from_vec(vec![e.clone()]),
            );
            // `mapErrorImp`: the composed message gets the current message context.
            use slean_core::rt::trace::TraceM;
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
    let saved = calls::mvar_counter(meta(t));
    let thm = elab_term(t, stx, None, true)?;
    if lean_calls::lean::util::sorry::expr_has_synthetic_sorry(&thm) {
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
        crate::meta::tactic::rewrite::rewrite(m, mvar_id, e.clone(), thm.clone(), symm, config)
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
    let g2 = crate::meta::tactic::replace::replace_target_eq(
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
        let res = crate::meta::tactic::replace::replace_local_decl(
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

/// `evalRewriteSeq`: `rw [rules] at loc` / `rewrite [rules] at loc`, each rule through the
/// compiled `withRWRulesSeq`.
pub fn eval_rewrite_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let cfg = lean_calls::lean::elab::tactic::rewrite::elab_rewrite_config(
        t,
        syntax::arg(stx, 1),
        default_rewrite_config(),
        true,
    )?;
    let loc = expand_opt_location(&syntax::arg(stx, 3));
    let x = Closure::from_monadic_fn::<TacticFamily>(2, move |t, mut args| {
        let term = Syntax::from_obj(args.pop().expect("two arguments"));
        let symm = args.pop().expect("two arguments").unbox() == Some(1);
        let (c1, c2) = (cfg.clone(), cfg.clone());
        let (term1, term2) = (term.clone(), term);
        let r = with_location(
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
        );
        r.map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    lean_calls::lean::elab::tactic::rewrite::with_rw_rules_seq(
        t,
        syntax::arg(stx, 0),
        &syntax::arg(stx, 2),
        x.into_obj(),
    )
    .map(drop)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn finish_elab_rewrite(m: &mut MetaM<'_>, r: RewriteResult) -> MetaResult<RewriteResult> {
        crate::init_ports();
        super::finish_elab_rewrite(m, r)
    }

    pub fn eval_rewrite_seq(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::init_ports();
        super::eval_rewrite_seq(t, stx)
    }
}
