//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Rewrite.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `rw [rules]` in `sym =>` mode: each rule rewrites the main goal's target and
//! re-establishes the `sym` invariants, then a trivial target is closed.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::tactic_meta::grind_elab::basic::{get_main_goal, lift_sym_m, replace_main_goal};
use crate::tactic_meta::grind_elab::runtime::{Res, meta, with_mvar_context};
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::types::GoalApi;
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

name! {
    TRUE = "True",
    TRUE_INTRO = "True.intro",
    EQ = "Eq",
    IFF = "Iff",
    HEQ = "HEq",
    EQ_REFL = "Eq.refl",
    IFF_REFL = "Iff.refl",
    HEQ_REFL = "HEq.refl",
}

/// The arguments of `e` when it is `n a₁ … aₖ` (`match_expr`, annotations cleaned up).
fn match_app(e: &Expr, n: &lean_types::init::prelude::Name, k: usize) -> Option<Vec<Expr>> {
    let ec = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let (head, args) = spine(&ec);
    app_of(&head, &args, n, k).map(|a| a.iter().map(|x| (*x).clone()).collect())
}

/// `tryTrivialClose`: the main goal closed when its target is `True` or a reflexive
/// `Eq`/`Iff`/`HEq` (pointer equality: the target is maximally shared).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Rewrite.0.Lean.Elab.Tactic.Grind.tryTrivialClose",
    boxed
)]
pub fn try_trivial_close(t: &mut GrindTacticM<'_>) -> Res<()> {
    let goal = get_main_goal(t)?;
    let mvar_id = goal.mvar_id().clone();
    with_mvar_context(t, &mvar_id.clone(), move |t| {
        let target = meta(t).get_mvar_decl(&mvar_id)?.r#type().clone();
        if matches!(target.view(), ExprView::Const { decl_name, .. } if decl_name == TRUE.get()) {
            crate::tactic::calls::assign(
                meta(t),
                &mvar_id,
                Expr::r#const(TRUE_INTRO.get().clone(), List::nil()),
            );
            return replace_main_goal(t, List::nil());
        }
        // `match_expr` in `do`: the target instantiated when it is a metavariable application.
        let target = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(meta(t), target)?;
        let proof = if let Some(a) = match_app(&target, EQ.get(), 3) {
            if !a[1].ptr_eq(&a[2]) {
                return Ok(());
            }
            let u = crate::meta::infer_type::exports::get_level(meta(t), a[0].clone())?;
            Expr::app(
                Expr::app(
                    Expr::r#const(EQ_REFL.get().clone(), List::cons(u, List::nil())),
                    a[0].clone(),
                ),
                a[1].clone(),
            )
        } else if let Some(a) = match_app(&target, IFF.get(), 2) {
            if !a[0].ptr_eq(&a[1]) {
                return Ok(());
            }
            Expr::app(
                Expr::r#const(IFF_REFL.get().clone(), List::nil()),
                a[0].clone(),
            )
        } else if let Some(a) = match_app(&target, HEQ.get(), 4) {
            if !(a[0].ptr_eq(&a[2]) && a[1].ptr_eq(&a[3])) {
                return Ok(());
            }
            let u = crate::meta::infer_type::exports::get_level(meta(t), a[0].clone())?;
            Expr::app(
                Expr::app(
                    Expr::r#const(HEQ_REFL.get().clone(), List::cons(u, List::nil())),
                    a[0].clone(),
                ),
                a[1].clone(),
            )
        } else {
            return Ok(());
        };
        crate::tactic::calls::assign(meta(t), &mvar_id, proof);
        replace_main_goal(t, List::nil())
    })
}

name! {
    K_SYM_RW = "Lean.Parser.Tactic.Grind.symRw",
    K_RW_RULE_SEQ = "Lean.Parser.Tactic.rwRuleSeq",
    K_NULL = "null",
}

/// `Term.withSynthesize k` at `GrindTacticM` (`monadMap` of `withSynthesizeImp · .no` through the
/// grind layer): `k` with no pending metavariables, then the synthesis of the synthetic ones it
/// created; the pending metavariables saved before are appended back after (also on error).
fn with_synthesize<R>(
    t: &mut GrindTacticM<'_>,
    k: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::elab::synthetic_m_vars::PostponeBehavior;
    let saved =
        crate::tactic_meta::grind_elab::runtime::term(t).with_state(|s| s.pending_m_vars().clone());
    crate::tactic_meta::grind_elab::runtime::term(t)
        .state()
        .update(|s| s.with_pending_m_vars(List::nil()));
    let r = k(t).and_then(|a| {
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            crate::tactic_meta::grind_elab::runtime::term(t),
            PostponeBehavior::No,
            false,
        )
        .map(|_| a)
    });
    crate::tactic_meta::grind_elab::runtime::term(t)
        .state()
        .update(|s| {
            let mut v: Vec<lean_types::lean::expr::MVarId> =
                s.pending_m_vars().iter().cloned().collect();
            v.extend(saved.iter().cloned());
            s.with_pending_m_vars(List::from_vec(v))
        });
    r
}

/// `mvarId.isAssigned`: whether the metavariable context assigns `mvarId`.
pub(crate) fn is_assigned(t: &mut GrindTacticM<'_>, id: &lean_types::lean::expr::MVarId) -> bool {
    use lean_types::lean::metavar_context::MetavarContextApi;
    use slean_rt::containers::PersistentHashMapExt;
    let mctx = meta(t).with_state(|s| s.mctx().clone());
    mctx.e_assignment().contains(id)
}

/// `rwTarget symm term`: the main goal's target rewritten with the equation `term` elaborates to
/// (its statement with reducible constants unfolded, so the target's `sym` normal form matches),
/// the new target preprocessed back to `sym` normal form; premises that unification or type class
/// resolution left open become new goals after it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Rewrite.0.Lean.Elab.Tactic.Grind.rwTarget",
    boxed
)]
pub fn rw_target(t: &mut GrindTacticM<'_>, symm: bool, term_stx: Syntax) -> Res<()> {
    use lean_types::init::meta::defs::{ApplyNewGoals, Config, ConfigApi};
    use lean_types::init::meta_types::{Occurrences, OccurrencesApi, TransparencyMode};
    use lean_types::lean::meta::tactic::rewrite::RewriteResultApi;
    let goal = get_main_goal(t)?;
    let gid = goal.mvar_id().clone();
    with_mvar_context(t, &gid, |t| {
        let mvar_counter_saved = meta(t).with_state(|s| s.mctx().mvar_counter().clone());
        let r = with_synthesize(t, |t| {
            let heq = crate::elab::term::term_elab_m::elab_term(
                crate::tactic_meta::grind_elab::runtime::term(t),
                term_stx.clone(),
                lean_types::Option::none(),
                true,
                true,
            )?;
            if crate::data::util::sorry::has_synthetic_sorry(&heq) {
                return crate::tactic_meta::grind_elab::runtime::throw_abort_tactic();
            }
            if !crate::meta::expr_def_eq::occurs_check(meta(t), &gid, &heq) {
                return crate::tactic_meta::grind_elab::runtime::throw_error_at(
                    t,
                    &term_stx,
                    crate::m!(
                        "Occurs check failed: Expression",
                        crate::core::rt::message::indent_expr(&heq),
                        "\ncontains the goal ",
                        Expr::mvar(gid.clone())
                    ),
                );
            }
            let ty = crate::meta::infer_type::exports::infer_type_imp(meta(t), heq.clone())?;
            let heq_type = crate::grind::handles::instantiate_mvars(meta(t), ty);
            let heq_type2 = crate::sym::sym_m::entry_unfold_reducible(meta(t), heq_type.clone())?;
            let heq = if heq_type.ptr_eq(&heq_type2) {
                heq
            } else {
                crate::meta::app_builder::exports::mk_expected_type_hint(meta(t), heq, heq_type2)?
            };
            let target =
                crate::tactic::meta::tactic::util::exports::get_type(meta(t), gid.clone())?;
            let config = Config::mk(
                TransparencyMode::Reducible,
                true,
                Occurrences::all(),
                ApplyNewGoals::NonDependentFirst,
            );
            crate::tactic::meta::tactic::rewrite::exports::rewrite(
                meta(t),
                gid.clone(),
                target,
                heq,
                symm,
                config,
            )
        })?;
        let mctx = meta(t).with_state(|s| s.mctx().clone());
        let mut mvar_ids = Vec::new();
        for id in r.mvar_ids().iter() {
            let decl = crate::data::vocab::metavar_context::mctx_get_decl(&mctx, id.clone());
            if *decl.index() >= mvar_counter_saved {
                mvar_ids.push(id.clone());
            }
        }
        let e_new0 = r.e_new().clone();
        let e_new = lift_sym_m(t, move |s| crate::sym::util::preprocess_expr(s, e_new0))?;
        if e_new.has_expr_mvar() {
            return crate::tactic_meta::grind_elab::runtime::throw_error(
                t,
                crate::m!(
                    "`rw` failed, resulting target contains metavariables",
                    crate::core::rt::message::indent_expr(&e_new)
                ),
            );
        }
        let mvar_id = crate::tactic::meta::tactic::replace::exports::replace_target_eq(
            meta(t),
            gid.clone(),
            e_new,
            r.eq_proof().clone(),
        )?;
        let mut open = Vec::new();
        for id in mvar_ids {
            if !is_assigned(t, &id) {
                open.push(id);
            }
        }
        let mut goals = vec![goal.clone().with_mvar_id(mvar_id)];
        for id in open {
            let target = crate::tactic::meta::tactic::util::exports::get_type(meta(t), id.clone())?;
            let target0 = target.clone();
            let target2 = lift_sym_m(t, move |s| crate::sym::util::preprocess_expr(s, target0))?;
            if target.ptr_eq(&target2) {
                // Created by `forallMetaTelescopeReducing` as `.natural`: no assignment by later
                // unification.
                crate::meta::meta_basic::exports::mvar_id_set_kind(
                    meta(t),
                    id.clone(),
                    lean_types::lean::metavar_context::MetavarKind::from_repr(
                        METAVAR_KIND_SYNTHETIC_OPAQUE,
                    ),
                )?;
                goals.push(goal.clone().with_mvar_id(id));
            } else {
                let id2 = crate::tactic::meta::tactic::replace::exports::replace_target_def_eq(
                    meta(t),
                    id,
                    target2,
                )?;
                goals.push(goal.clone().with_mvar_id(id2));
            }
        }
        replace_main_goal(t, List::from_vec(goals))
    })
}

/// `MetavarKind.syntheticOpaque`.
const METAVAR_KIND_SYNTHETIC_OPAQUE: u8 = 2;

/// `evalSymRw`: `rw [rules]` in `sym =>` mode, each rule a `rwTarget` (as its own info node, at
/// its own position), then `tryTrivialClose`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symRw",
    decl = "_private.Lean.Elab.Tactic.Grind.Rewrite.0.Lean.Elab.Tactic.Grind.evalSymRw",
    lean_src = "Lean/Elab/Tactic/Grind/Rewrite.lean:88"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Rewrite.0.Lean.Elab.Tactic.Grind.evalSymRw",
    boxed
)]
pub fn eval_sym_rw(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    crate::tactic_meta::grind_elab::basic::ensure_sym(t)?;
    let s = crate::tactic::syntax::arg(&stx, 1);
    if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_SYM_RW.get())
        || !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&s, K_RW_RULE_SEQ.get())
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let tk = crate::tactic::syntax::arg(&stx, 0);
    let lbrak = crate::tactic::syntax::arg(&s, 0);
    let rules = crate::tactic::syntax::arg(&s, 1);
    let head = lean_types::init::prelude::Syntax::node(
        lean_types::init::prelude::SourceInfo::none(),
        K_NULL.get().clone(),
        lean_obj::LArray::from_vec(vec![tk, lbrak]),
    );
    crate::tactic_meta::grind_elab::basic::with_tactic_info_context(t, &head, |_| Ok(()))?;
    for rule in slean_init::core_data::init::meta::defs::syntax_get_sep_args(&rules).iter() {
        let rule = rule.clone();
        let rule2 = rule.clone();
        crate::tactic_meta::grind_elab::basic::with_tactic_info_context(t, &rule, move |t| {
            crate::tactic_meta::grind_elab::runtime::with_ref(t, &rule2.clone(), move |t| {
                let symm = !crate::tactic_meta::grind_elab::runtime::stx_is_none(
                    &crate::tactic::syntax::arg(&rule2, 0),
                );
                let term = crate::tactic::syntax::arg(&rule2, 1);
                rw_target(t, symm, term)
            })
        })?;
    }
    try_trivial_close(t)
}
