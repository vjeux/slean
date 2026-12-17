//! `Lean.Meta.Tactic.Rewrites` (`Lean/Meta/Tactic/Rewrites.lean`): the search behind `rw?`:
//! candidate rewrites from the hypotheses and the lazy discrimination tree, tried in order.
//!
//! Not ported (the compiled originals run): the discrimination tree (`addImport`,
//! `createModuleTreeRef`, `rwFindDecls`), `rewriteCandidates` and `solveByElim`.

use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::{LArray, LeanStatic, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::tactic::rewrite::{
    RewriteResult as MetaRewriteResult, RewriteResultApi as MetaRewriteResultApi,
};
use lean_types::lean::meta::tactic::rewrites::{
    RewriteResult, RewriteResultApi, RewriteResultConfig, RewriteResultConfigApi,
};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use std::collections::HashSet;

static NAME_CONGR_ARG: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_SYMM: LeanStatic<Name> = LeanStatic::new();
static TRACE_REWRITES: LeanStatic<Name> = LeanStatic::new();
static TRACE_REWRITES_LEMMAS: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CONGR_ARG.set(names::simple("congrArg"));
    NAME_EQ.set(names::simple("Eq"));
    NAME_IFF.set(names::simple("Iff"));
    NAME_EQ_SYMM.set(dotted(&["Eq", "symm"]));
    TRACE_REWRITES.set(dotted(&["Tactic", "rewrites"]));
    TRACE_REWRITES_LEMMAS.set(dotted(&["Tactic", "rewrites", "lemmas"]));
}

const FORWARD_WEIGHT: u64 = 2;
const BACKWARD_WEIGHT: u64 = 1;

fn is_app_of_arity(e: &Expr, n: &Name, arity: usize) -> bool {
    e.get_app_num_args() == arity
        && matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, n))
}

fn get_arg(e: &Expr, i: usize) -> Expr {
    e.get_app_args()
        .get(i)
        .cloned()
        .unwrap_or_else(calls::default_expr)
}

/// `rewriteResultLemma r`: the rewrite's lemma, read off its `congrArg` proof.
pub fn rewrite_result_lemma(r: &MetaRewriteResult) -> Option<Expr> {
    let p = r.eq_proof();
    if is_app_of_arity(p, NAME_CONGR_ARG.get(), 6) {
        Some(get_arg(p, 5))
    } else {
        None
    }
}

/// `localHypotheses except`: the equations and iffs among the local hypotheses, each forwards and
/// backwards, with their weights.
pub fn local_hypotheses(
    m: &mut MetaM<'_>,
    except: &[FVarId],
) -> MetaResult<Vec<(Expr, bool, u64)>> {
    let hyps = crate::tactic::elab::tactic::generalize::get_local_hyps(m);
    let mut result = Vec::new();
    for h in hyps {
        if except.iter().any(|x| *x == h) {
            continue;
        }
        let he = Expr::fvar(h);
        let ty = m.infer_type(he.clone())?;
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            m,
            ty,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let ty = r.snd().snd().clone();
        let ty = crate::meta::meta_basic::exports::whnf_r(m, ty)?;
        let fn_args = (ty.get_app_fn(), ty.get_app_num_args());
        let is_rel = match fn_args.0.view() {
            ExprView::Const { decl_name, .. } => {
                (calls::name_beq(decl_name, NAME_EQ.get()) && fn_args.1 == 3)
                    || (calls::name_beq(decl_name, NAME_IFF.get()) && fn_args.1 == 2)
            }
            _ => false,
        };
        if is_rel {
            result.push((he.clone(), false, FORWARD_WEIGHT));
            result.push((he, true, BACKWARD_WEIGHT));
        }
    }
    Ok(result)
}

/// `withMCtx mctx x`: `x` under `mctx`, the current context put back after.
fn with_mctx<T>(
    m: &mut MetaM<'_>,
    mctx: &MetavarContext,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let saved = m.mctx();
    m.set_mctx(mctx.clone());
    let r = x(m);
    m.set_mctx(saved);
    r
}

/// `withoutModifyingState x`.
fn without_modifying_state<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let s = m.save_state()?;
    let r = x(m);
    m.restore(&s)?;
    r
}

/// `dischargableWithRfl? mctx e`: whether `rfl` (at reducible transparency) proves `e`.
pub fn dischargable_with_rfl(
    m: &mut MetaM<'_>,
    mctx: &MetavarContext,
    e: &Expr,
) -> MetaResult<bool> {
    lean_obj::except::try_catch(
        m,
        |m| {
            without_modifying_state(m, |m| {
                with_mctx(m, mctx, |m| {
                    m.with_transparency(crate::meta::basic::TransparencyMode::Reducible, |m| {
                        let mv = calls::mk_fresh_expr_mvar(
                            m,
                            e.clone(),
                            lean_types::lean::metavar_context::MetavarKind::Natural,
                            names::anonymous(),
                        )?;
                        crate::tactic::meta::tactic::refl::refl(m, mv.mvar_id(), true)
                    })?;
                    Ok(true)
                })
            })
        },
        |_, _| Ok(false),
    )
}

/// `RewriteResult.ppResult r`.
fn pp_result(m: &mut MetaM<'_>, r: &RewriteResult) -> MetaResult<String> {
    let f = crate::meta::basic_misc::exports::pp_expr(m, r.result().e_new().clone())?;
    let s = slean_init::core_data::init::data::format::basic::pretty(
        f,
        &Nat::from_u64(120),
        Nat::from_u64(0),
        Nat::from_u64(0),
    );
    Ok(s.as_str().to_string())
}

pub use lean_types::lean::meta::tactic::rewrites::SideConditions;

/// `rwLemma ctx goal target side lem symm weight` (the compiled original, until the port's batch
/// is switched on; `lem` is the `Expr ⊕ Name` candidate).
#[allow(clippy::too_many_arguments)]
fn rw_lemma_compiled(
    m: &mut MetaM<'_>,
    ctx: &MetavarContext,
    goal: &MVarId,
    target: &Expr,
    side: SideConditions,
    lem: &Obj,
    symm: bool,
    weight: &Nat,
) -> MetaResult<Option<RewriteResult>> {
    Ok(crate::tactic::meta::tactic::rewrites::exports::rw_lemma(
        m,
        ctx.clone(),
        goal.clone(),
        target.clone(),
        lean_types::lean::meta::tactic::rewrites::SideConditions::from_repr(side as u8),
        lean_types::init::core::Sum::from_obj(lem.clone()),
        symm,
        weight.clone(),
    )?
    .get()
    .cloned())
}

/// `orElse x y` in `MetaM` (`<|>`): `y` from the state before `x` when `x` throws.
fn meta_or_else<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    y: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(m, x, |m, _| {
        m.restore(&s)?;
        y(m)
    })
}

/// `Rewrites.solveByElim goals depth`: `solve_by_elim` (with `symm`, without `exfalso`) on the side
/// goals, using the local hypotheses; `failure` unless every goal is closed.
pub fn solve_by_elim(m: &mut MetaM<'_>, goals: List<MVarId>, depth: u64) -> MetaResult<()> {
    use crate::tactic::meta::tactic::solve_by_elim as sbe;
    use lean_types::lean::meta::tactic::solve_by_elim::{
        ApplyRulesConfig, ApplyRulesConfigApi, SolveByElimConfig, SolveByElimConfigApi,
    };
    let arc = ApplyRulesConfig::mk(
        sbe::default_backtrack_config(depth),
        sbe::default_apply_config(),
        lean_types::init::meta_types::TransparencyMode::Default,
        true,
        false,
    );
    let cfg = SolveByElimConfig::mk(arc, true, true, true, false);
    let r = crate::tactic::meta::tactic::solve_by_elim::exports::mk_assumption_set(
        m,
        false,
        false,
        List::nil(),
        List::nil(),
        LArray::new(),
    )?;
    let (lemmas, ctx) = (r.fst().clone(), r.snd().clone());
    let rest = sbe::solve_by_elim(m, cfg, lemmas, ctx, goals)?;
    if !rest.is_nil() {
        return calls::failure(m);
    }
    Ok(())
}

/// `rwLemma ctx goal target side lem symm weight`: the rewrite by `lem` (a hypothesis, or a
/// constant at fresh universe levels), its side conditions discharged as `side` says.
#[allow(clippy::too_many_arguments)]
pub fn rw_lemma(
    m: &mut MetaM<'_>,
    ctx: &MetavarContext,
    goal: &MVarId,
    target: &Expr,
    side: SideConditions,
    lem: &Obj,
    symm: bool,
    weight: &Nat,
) -> MetaResult<Option<RewriteResult>> {
    use lean_types::init::core::{Sum, SumView};
    with_mctx(m, ctx, |m| {
        let lem = Sum::<Expr, Name>::from_obj(lem.clone());
        let expr = match lem.view() {
            SumView::Inl { val } => Some(val.clone()),
            SumView::Inr { val } => {
                let n = val.clone();
                meta_or_else(
                    m,
                    |m| calls::mk_const_with_fresh_mvar_levels(m, n).map(Some),
                    |_| Ok(None),
                )?
            }
        };
        let Some(expr) = expr else {
            return Ok(None);
        };
        let e0 = expr.clone();
        crate::core::rt::trace::trace(m, TRACE_REWRITES.get(), || {
            crate::m!("considering ", if symm { "← " } else { "" }, &e0)
        })?;
        let config = crate::tactic::elab::tactic::rewrite::default_rewrite_config();
        let (g, t, e1) = (goal.clone(), target.clone(), expr.clone());
        let Some(result) = meta_or_else(
            m,
            |m| {
                crate::tactic::meta::tactic::rewrite::rewrite(m, &g, t, e1, symm, &config).map(Some)
            },
            |_| Ok(None),
        )?
        else {
            return Ok(None);
        };
        if result.mvar_ids().is_nil() {
            let mctx = m.mctx();
            let rfl = dischargable_with_rfl(m, &mctx, result.e_new())?;
            return Ok(Some(RewriteResult::mk(
                expr,
                symm,
                weight.clone(),
                result,
                mctx,
                rfl,
            )));
        }
        // Side conditions, discharged with the local hypotheses.
        let side_goals = result.mvar_ids().clone();
        let discharge = match side {
            SideConditions::None => false,
            SideConditions::Assumption => meta_or_else(
                m,
                |m| {
                    for g in side_goals.iter() {
                        crate::tactic::meta::tactic::assumption::assumption(m, g)?;
                    }
                    Ok(true)
                },
                |_| Ok(false),
            )?,
            SideConditions::SolveByElim => meta_or_else(
                m,
                |m| solve_by_elim(m, side_goals.clone(), 6).map(|()| true),
                |_| Ok(false),
            )?,
        };
        if !discharge {
            return Ok(None);
        }
        // The expression rewritten by, reconstructed.
        let Some(expr) = rewrite_result_lemma(&result) else {
            return Ok(None);
        };
        let expr = m.instantiate_mvars(expr);
        let (expr, symm) = if is_app_of_arity(&expr, NAME_EQ_SYMM.get(), 4) {
            (get_arg(&expr, 3), true)
        } else {
            (expr, false)
        };
        let mctx = m.mctx();
        let rfl = dischargable_with_rfl(m, &mctx, result.e_new())?;
        Ok(Some(RewriteResult::mk(
            expr,
            symm,
            weight.clone(),
            result,
            mctx,
            rfl,
        )))
    })
}

/// `getSubexpressionMatches op e`: the matches of `op` on `e` and its subexpressions, those of
/// larger subexpressions (and more specific ones) first.
pub fn get_subexpression_matches<T: Clone>(
    m: &mut MetaM<'_>,
    op: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<Vec<T>>,
    e: &Expr,
) -> MetaResult<Vec<T>> {
    match e.view() {
        ExprView::Bvar { .. } => Ok(Vec::new()),
        ExprView::ForallE { .. } => m.forall_telescope(e.clone(), false, |m, args, body| {
            let mut acc = get_subexpression_matches(m, op, &body)?;
            acc.reverse();
            for arg in args {
                let t = m.infer_type(arg.clone())?;
                acc.extend(get_subexpression_matches(m, op, &t)?);
            }
            Ok(acc)
        }),
        ExprView::Lam { .. } | ExprView::LetE { .. } => crate::meta::imports::lambda_telescope_imp(
            m,
            e.clone(),
            true,
            true,
            true,
            false,
            None,
            false,
            |m, args, body| {
                let mut acc = get_subexpression_matches(m, op, &body)?;
                acc.reverse();
                for arg in args {
                    let t = m.infer_type(arg.clone())?;
                    acc.extend(get_subexpression_matches(m, op, &t)?);
                }
                Ok(acc)
            },
        ),
        _ => {
            let mut acc = op(m, e)?;
            acc.reverse();
            // `e.foldlM`: the immediate children, as `traverseChildren` visits them.
            let children: Vec<Expr> = match e.view() {
                ExprView::App { r#fn, arg } => vec![r#fn.clone(), arg.clone()],
                ExprView::Mdata { expr, .. } => vec![expr.clone()],
                ExprView::Proj { r#struct, .. } => vec![r#struct.clone()],
                _ => Vec::new(),
            };
            for c in &children {
                acc.extend(get_subexpression_matches(m, op, c)?);
            }
            Ok(acc)
        }
    }
}

/// A rewrite candidate: a hypothesis or a lemma name, its direction and its weight.
type Candidate = (Obj, bool, Nat);

/// `(n, s, w)` as `toMessageData` shows it: `(n, (s, w))`.
fn candidate_message(n: &Name, s: bool, w: &Nat) -> lean_types::lean::message::MessageData {
    use crate::core::rt::message::{of_format, of_name};
    let line = || of_format(lean_types::init::data::format::basic::Format::line());
    let inner = crate::data::vocab::message::message_paren(crate::m!(
        if s { "true" } else { "false" },
        ",",
        line(),
        calls::nat_to_usize(w)
    ));
    crate::data::vocab::message::message_paren(crate::m!(of_name(n), ",", line(), inner))
}

/// `rewriteCandidates hyps moduleRef target forbidden`: the hypotheses, then the lemmas whose
/// discrimination tree keys match a subexpression of `target`, best weights first, each name and
/// direction once.
pub fn rewrite_candidates(
    m: &mut MetaM<'_>,
    hyps: &LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>,
    module_ref: &lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<
        Prod<Name, lean_types::Boxed<lean_types::lean::meta::tactic::rewrites::RwDirection>>,
    >,
    target: &Expr,
    forbidden: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
) -> MetaResult<Vec<Candidate>> {
    use lean_types::BoxedApi;
    use slean_rt::containers::TreeSetExt;
    // Every lemma that could match some subexpression.
    let mut op = |m: &mut MetaM<'_>, e: &Expr| {
        let r = rw_find_decls(m, module_ref, e)?;
        Ok(r.iter()
            .map(|p| (p.fst().clone(), p.snd().fst().get(), p.snd().snd().clone()))
            .collect::<Vec<(Name, bool, Nat)>>())
    };
    let mut candidates = get_subexpression_matches(m, &mut op, target)?;
    // Sorted by weight (the discriminant key's length, doubled for the forward implication):
    // `insertionSort` with `rp > sp`.
    for i in 1..candidates.len() {
        let mut j = i;
        while j > 0 && candidates[j].2 > candidates[j - 1].2 {
            candidates.swap(j, j - 1);
            j -= 1;
        }
    }
    // Deduplicated, keeping the residual order of the discrimination tree.
    let mut forward: HashSet<Name> = HashSet::new();
    let mut backward: HashSet<Name> = HashSet::new();
    let mut deduped: Vec<(Name, bool, Nat)> = Vec::new();
    for (l, s, w) in candidates {
        if forbidden.contains(slean_rt::containers::name::quick_cmp, &l) {
            continue;
        }
        if s {
            if !backward.contains(&l) {
                deduped.push((l.clone(), s, w));
                backward.insert(l);
            }
        } else if !forward.contains(&l) {
            deduped.push((l.clone(), s, w));
            forward.insert(l);
        }
    }
    let d2 = deduped.clone();
    crate::core::rt::trace::trace(m, TRACE_REWRITES_LEMMAS.get(), || {
        crate::m!(
            "Candidate rewrite lemmas:\n",
            crate::core::rt::message::of_list(List::from_vec(
                d2.iter()
                    .map(|(n, s, w)| candidate_message(n, *s, w))
                    .collect()
            ))
        )
    })?;
    let mut out: Vec<Candidate> = hyps
        .iter()
        .map(|h| {
            (
                lean_types::init::core::Sum::<Expr, Name>::inl(h.fst().clone()).into_obj(),
                h.snd().fst().get(),
                h.snd().snd().clone(),
            )
        })
        .collect();
    out.extend(deduped.into_iter().map(|(l, s, w)| {
        (
            lean_types::init::core::Sum::<Expr, Name>::inr(l).into_obj(),
            s,
            w,
        )
    }));
    Ok(out)
}

/// `RewriteResult.newGoal r`.
pub fn new_goal(r: &RewriteResult) -> Option<Expr> {
    if r.rfl_q() {
        None
    } else {
        Some(r.result().e_new().clone())
    }
}

/// `RewriteResult.addSuggestion ref r checkState?`: in `r`'s metavariable context, the `rw [r]`
/// suggestion with the goal after it, its span the current reference, validated in `checkState?`
/// or else the state saved there.
pub fn add_suggestion(
    t: &mut lean_types::monad::TacticM<'_>,
    r#ref: lean_types::init::prelude::Syntax,
    r: &RewriteResult,
    check_state_q: lean_types::Option<lean_types::lean::elab::term::term_elab_m::TacticSavedState>,
) -> Result<(), Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::tactic::runtime::TacticOps as _;
    let m: &mut MetaM<'_> = t.inner_mut().inner_mut();
    let saved = m.mctx();
    m.set_mctx(r.mctx().clone());
    let res = (|| {
        let orig = t.inner_mut().inner_mut().inner().ref_();
        let s = t.save_state()?;
        let check = check_state_q.get().cloned().unwrap_or(s);
        let ty = match new_goal(r) {
            Some(e) => lean_types::lean::data::l_option::LOption::some(e),
            None => lean_types::lean::data::l_option::LOption::none(),
        };
        crate::tactic_meta::meta::tactic::try_this::exports::add_rewrite_suggestion(
            t,
            r#ref,
            List::cons(
                Prod::new(r.expr().clone(), lean_types::Boxed::new(r.symm())),
                List::nil(),
            ),
            ty,
            lean_types::Option::none(),
            lean_types::Option::some(orig),
            lean_types::Option::some(check),
        )
        .map(drop)
    })();
    t.inner_mut().inner_mut().set_mctx(saved);
    res
}

/// `takeListAux cfg seen acc xs`: the rewrites that apply, distinct by their printed result, until
/// `max` of them, heartbeats run low, or (with `stopAtRfl`) one closes the goal by `rfl`.
pub fn take_list_aux(
    m: &mut MetaM<'_>,
    cfg: &RewriteResultConfig,
    seen: &mut HashSet<String>,
    acc: Vec<RewriteResult>,
    xs: &[(Obj, bool, Nat)],
) -> MetaResult<Vec<RewriteResult>> {
    let mut acc = acc;
    let max = calls::nat_to_usize(cfg.max());
    for (lem, symm, weight) in xs {
        let remaining = crate::data::util::heartbeats::get_remaining_heartbeats(m.inner_mut())?;
        if calls::nat_to_usize(&remaining) < calls::nat_to_usize(cfg.min_heartbeats()) {
            return Ok(acc);
        }
        if acc.len() >= max {
            return Ok(acc);
        }
        let side = cfg.side();
        let res = without_modifying_state(m, |m| {
            with_mctx(m, cfg.mctx(), |m| {
                rw_lemma_compiled(
                    m,
                    cfg.mctx(),
                    cfg.goal(),
                    cfg.target(),
                    side,
                    lem,
                    *symm,
                    weight,
                )
            })
        })?;
        let Some(r) = res else { continue };
        let s = without_modifying_state(m, |m| with_mctx(m, r.mctx(), |m| pp_result(m, &r)))?;
        if seen.contains(&s) {
            continue;
        }
        let rfl = dischargable_with_rfl(m, r.mctx(), r.result().e_new())?;
        if cfg.stop_at_rfl() && rfl {
            return Ok(vec![r]);
        }
        seen.insert(s);
        acc.push(r);
    }
    Ok(acc)
}

fn candidates_of(
    cands: &LArray<
        Prod<lean_types::init::core::Sum<Expr, Name>, Prod<lean_types::Boxed<bool>, Nat>>,
    >,
) -> Vec<(Obj, bool, Nat)> {
    use lean_types::BoxedApi;
    cands
        .iter()
        .map(|c| {
            (
                c.fst().clone().into_obj(),
                c.snd().fst().get(),
                c.snd().snd().clone(),
            )
        })
        .collect()
}

/// `findRewrites hyps moduleRef goal target forbidden side stopAtRfl max leavePercentHeartbeats`.
#[allow(clippy::too_many_arguments)]
pub fn find_rewrites(
    m: &mut MetaM<'_>,
    hyps: LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>,
    module_ref: lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<
        Prod<Name, lean_types::Boxed<lean_types::lean::meta::tactic::rewrites::RwDirection>>,
    >,
    goal: &MVarId,
    target: &Expr,
    forbidden: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    side: SideConditions,
    stop_at_rfl: bool,
    max: &Nat,
    leave_percent: &Nat,
) -> MetaResult<Vec<RewriteResult>> {
    let mctx = m.mctx();
    let cands = crate::tactic::meta::tactic::rewrites::exports::rewrite_candidates(
        m,
        hyps,
        module_ref,
        target.clone(),
        forbidden,
    )?;
    let max_hb = calls::nat_to_usize(&crate::data::util::heartbeats::get_max_heartbeats(
        m.inner_mut(),
    )?);
    let min_heartbeats = if max_hb == 0 {
        Nat::from_u64(0)
    } else {
        let remaining = calls::nat_to_usize(
            &crate::data::util::heartbeats::get_remaining_heartbeats(m.inner_mut())?,
        );
        Nat::from_u64((calls::nat_to_usize(leave_percent) * remaining / 100) as u64)
    };
    let cfg = RewriteResultConfig::mk(
        stop_at_rfl,
        max.clone(),
        min_heartbeats,
        goal.clone(),
        target.clone(),
        side,
        mctx,
    );
    let mut seen = HashSet::new();
    take_list_aux(m, &cfg, &mut seen, Vec::new(), &candidates_of(&cands))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    #[lean_obj::lean_export("Lean.Meta.Rewrites.createModuleTreeRef", boxed)]
    pub fn create_module_tree_ref(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<super::RwEntry>>
    {
        crate::tactic::init_ports();
        super::create_module_tree_ref(m)
    }

    use super::*;

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Rewrites.rwLemma", boxed, repr(x3 = u8))]
    pub fn rw_lemma(
        m: &mut MetaM<'_>,
        ctx: MetavarContext,
        goal: MVarId,
        target: Expr,
        side: SideConditions,
        lem: lean_types::init::core::Sum<Expr, Name>,
        symm: bool,
        weight: Nat,
    ) -> MetaResult<lean_types::Option<RewriteResult>> {
        crate::tactic::init_ports();
        super::rw_lemma(
            m,
            &ctx,
            &goal,
            &target,
            side,
            &lem.into_obj(),
            symm,
            &weight,
        )
        .map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.solveByElim", boxed, types(ret = "()"))]
    pub fn solve_by_elim(m: &mut MetaM<'_>, goals: List<MVarId>, depth: Nat) -> MetaResult<Obj> {
        crate::tactic::init_ports();
        super::solve_by_elim(m, goals, calls::nat_to_usize(&depth) as u64).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.getSubexpressionMatches", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_subexpression_matches(
        m: &mut MetaM<'_>,
        op: Obj,
        e: Expr,
    ) -> MetaResult<LArray<Obj>> {
        crate::tactic::init_ports();
        use lean_obj::Value;
        let mut f = |m: &mut MetaM<'_>, e: &Expr| {
            let r = lean_obj::closure::Closure::from_obj(op.clone())
                .call(m, vec![e.clone().into_obj()])
                .map_err(Exception::from_obj)?;
            Ok(LArray::<Obj>::from_obj(r)
                .iter()
                .cloned()
                .collect::<Vec<Obj>>())
        };
        super::get_subexpression_matches(m, &mut f, &e).map(LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.rewriteCandidates", boxed)]
    pub fn rewrite_candidates(
        m: &mut MetaM<'_>,
        hyps: LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>,
        module_ref: lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<
            Prod<Name, lean_types::Boxed<lean_types::lean::meta::tactic::rewrites::RwDirection>>,
        >,
        target: Expr,
        forbidden: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    ) -> MetaResult<
        LArray<Prod<lean_types::init::core::Sum<Expr, Name>, Prod<lean_types::Boxed<bool>, Nat>>>,
    > {
        crate::tactic::init_ports();
        let r = super::rewrite_candidates(m, &hyps, &module_ref, &target, forbidden)?;
        Ok(LArray::from_vec(
            r.into_iter()
                .map(|(l, s, w)| {
                    Prod::new(
                        lean_types::init::core::Sum::from_obj(l),
                        Prod::new(lean_types::Boxed::new(s), w),
                    )
                })
                .collect(),
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.rewriteResultLemma", boxed)]
    pub fn rewrite_result_lemma(r: &MetaRewriteResult) -> lean_types::Option<Expr> {
        crate::tactic::init_ports();
        match super::rewrite_result_lemma(r) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.localHypotheses", boxed)]
    pub fn local_hypotheses(
        m: &mut MetaM<'_>,
        except: &List<FVarId>,
    ) -> MetaResult<LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>> {
        use lean_types::BoxedApi;
        crate::tactic::init_ports();
        let ex: Vec<FVarId> = except.iter().cloned().collect();
        Ok(LArray::from_vec(
            super::local_hypotheses(m, &ex)?
                .into_iter()
                .map(|(e, s, w)| {
                    Prod::new(e, Prod::new(lean_types::Boxed::new(s), Nat::from_u64(w)))
                })
                .collect(),
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.dischargableWithRfl?", boxed)]
    pub fn dischargable_with_rfl_q(
        m: &mut MetaM<'_>,
        mctx: MetavarContext,
        e: Expr,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::dischargable_with_rfl(m, &mctx, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.RewriteResult.addSuggestion", boxed)]
    pub fn add_suggestion(
        t: &mut lean_types::monad::TacticM<'_>,
        r#ref: lean_types::init::prelude::Syntax,
        r: RewriteResult,
        check_state_q: lean_types::Option<
            lean_types::lean::elab::term::term_elab_m::TacticSavedState,
        >,
    ) -> Result<(), Exception> {
        crate::tactic::init_ports();
        super::add_suggestion(t, r#ref, &r, check_state_q)
    }

    #[lean_obj::lean_export("Lean.Meta.Rewrites.RewriteResult.newGoal", boxed)]
    pub fn new_goal(r: &RewriteResult) -> lean_types::Option<Expr> {
        crate::tactic::init_ports();
        match super::new_goal(r) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.Rewrites.findRewrites", boxed, repr(x5 = u8))]
    pub fn find_rewrites(
        m: &mut MetaM<'_>,
        hyps: LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>,
        module_ref: lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<
            Prod<Name, lean_types::Boxed<lean_types::lean::meta::tactic::rewrites::RwDirection>>,
        >,
        goal: MVarId,
        target: Expr,
        forbidden: &lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        side: SideConditions,
        stop_at_rfl: bool,
        max: Nat,
        leave_percent: &Nat,
    ) -> MetaResult<List<RewriteResult>> {
        crate::tactic::init_ports();
        super::find_rewrites(
            m,
            hyps,
            module_ref,
            &goal,
            &target,
            forbidden,
            side,
            stop_at_rfl,
            &max,
            leave_percent,
        )
        .map(List::from_vec)
    }

    #[allow(dead_code)]
    fn _unused(e: Exception) -> MetaResult<()> {
        Err(e)
    }

    #[allow(dead_code)]
    fn _err(m: &mut MetaM<'_>) -> MetaResult<()> {
        throw_error(m, calls::string_to_message_data(""))
    }
}

/// `forwardWeight`: 2.
#[lean_obj::lean_export(
    "Lean.Meta.Rewrites.forwardWeight",
    module = "Lean.Meta.Tactic.Rewrites"
)]
pub fn forward_weight() -> lean_obj::Nat {
    lean_obj::Nat::small(2)
}

/// `backwardWeight`: 1.
#[lean_obj::lean_export(
    "Lean.Meta.Rewrites.backwardWeight",
    module = "Lean.Meta.Tactic.Rewrites"
)]
pub fn backward_weight() -> lean_obj::Nat {
    lean_obj::Nat::small(1)
}

/// `constantsPerImportTask` (private): 6500.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Rewrites.0.Lean.Meta.Rewrites.constantsPerImportTask",
    module = "Lean.Meta.Tactic.Rewrites"
)]
pub fn constants_per_import_task() -> lean_obj::Nat {
    lean_obj::Nat::small(6500)
}

// ---- The imported-declaration index (`addImport`, `createModuleTreeRef`, `rwFindDecls`).

use lean_obj::Value as _;

lean_obj::global! {
    /// `ext : IO.Ref (Option (LazyDiscrTree (Name × RwDirection)))` (private): the process-global
    /// tree of imported candidates.
    pub static RW_EXT: Obj = "l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_ext";
}

type RwEntry = Prod<Name, lean_types::Boxed<lean_types::lean::meta::tactic::rewrites::RwDirection>>;

/// `addImport name c` (private): an imported equation or iff's candidate entries, its left side
/// keyed forward and its right side backward; none for unsafe, completion-hidden, deprecated,
/// injectivity (`injEq`, `sizeOf_spec`, `…_inj`, `…_inj'`) or metaprogramming declarations.
fn add_import(
    m: &mut MetaM<'_>,
    name: &Name,
    c: lean_types::lean::environment::AsyncConstantInfo,
) -> MetaResult<LArray<Obj>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::meta::tactic::rewrites::RwDirection;
    if crate::env::environment::aci_is_unsafe(c.clone()) {
        return Ok(LArray::new());
    }
    let env = m.inner().env();
    if !crate::meta::completion_name::allow_completion(&env, name) {
        return Ok(LArray::new());
    }
    // Don't report deprecated lemmas.
    if crate::elab::linter::deprecated::is_deprecated(&env, name) {
        return Ok(LArray::new());
    }
    // Remove some injectivity lemmas which are not useful to rewrite by.
    if let lean_types::init::prelude::NameView::Str { str, .. } = name.view() {
        let n = str.as_str();
        if n == "injEq" || n == "sizeOf_spec" || n.ends_with("_inj") || n.ends_with("_inj'") {
            return Ok(LArray::new());
        }
    }
    // Don't report lemmas from metaprogramming namespaces.
    if crate::tactic::meta::tactic::library_search::name_is_metaprogramming(name) {
        return Ok(LArray::new());
    }
    // Only the signature is needed; this avoids blocking on async theorem bodies (lean4#13705).
    let ty = crate::env::environment::aci_to_constant_val(c)
        .r#type()
        .clone();
    let value = |d: RwDirection| RwEntry::new(name.clone(), lean_types::Boxed::new(d)).into_obj();
    m.with_new_mctx_depth(false, |m| {
        m.with_reducible(|m| {
            m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
                let f = crate::data::vocab::expr::get_app_fn(&ty);
                let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(ty.clone())
                    .iter()
                    .cloned()
                    .collect();
                let sides = match f.view() {
                    ExprView::Const { decl_name, .. } => {
                        if calls::name_beq(decl_name, &crate::core::rt::names::name(&["Eq"]))
                            && args.len() == 3
                        {
                            Some((args[1].clone(), args[2].clone()))
                        } else if calls::name_beq(
                            decl_name,
                            &crate::core::rt::names::name(&["Iff"]),
                        ) && args.len() == 2
                        {
                            Some((args[0].clone(), args[1].clone()))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                let Some((lhs, rhs)) = sides else {
                    return Ok(LArray::new());
                };
                let a = crate::meta::lazy_discr_tree::init_entry_from_expr(
                    m,
                    &lhs,
                    value(RwDirection::Forward),
                )?;
                let b = crate::meta::lazy_discr_tree::init_entry_from_expr(
                    m,
                    &rhs,
                    value(RwDirection::Backward),
                )?;
                Ok(LArray::from_vec(vec![a.into_obj(), b.into_obj()]))
            })
        })
    })
}

fn add_import_closure() -> Obj {
    use lean_types::monad::MetaFamily;
    lean_obj::closure::Closure::from_monadic_fn::<MetaFamily>(2, |m, mut args| {
        let c = lean_types::lean::environment::AsyncConstantInfo::from_obj(
            args.pop().expect("two arguments"),
        );
        let name = Name::from_obj(args.pop().expect("two arguments"));
        add_import(m, &name, c)
            .map(|a| a.into_obj())
            .map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `droppedKeys`: `[[.star], [.const `Eq 3, .star, .star, .star]]`, the same keys as LibrarySearch's
/// (its compiled closed term, value for value).
pub(crate) fn dropped_keys() -> List<List<lean_types::lean::meta::lazy_discr_tree::Key>> {
    // v4.37's constants module does not close over it (spec 036 FR4): built, as before v4.36.

    List::from_obj(crate::tactic::meta::tactic::library_search::lean_consts::c_l_lean_meta_librarysearch_droppedkeys())
}

/// `droppedKeys` built value by value.
#[allow(dead_code)]
fn dropped_keys_built() -> List<List<lean_types::lean::meta::lazy_discr_tree::Key>> {
    use lean_types::ListApi as _;
    use lean_types::lean::meta::lazy_discr_tree::{Key, KeyApi as _};
    let star = || Key::star();
    let eq = Key::r#const(
        crate::core::rt::names::name(&["Eq"]),
        lean_obj::Nat::small(3),
    );
    List::from_vec(vec![
        List::from_vec(vec![star()]),
        List::from_vec(vec![eq, star(), star(), star()]),
    ])
}

/// `createModuleTreeRef`: the current module's declarations indexed by `addImport`.
pub fn create_module_tree_ref(
    m: &mut MetaM<'_>,
) -> MetaResult<lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<RwEntry>> {
    let r = crate::meta::lazy_discr_tree::create_module_tree_ref(
        m,
        &add_import_closure(),
        &dropped_keys(),
        &lean_types::Option::none(),
    )?;
    Ok(lean_obj::Value::from_obj(r.into_obj()))
}

/// `rwFindDecls moduleRef e`: the lemmas whose keys match `e`, from the module's tree and the
/// process-global imported tree (6500 constants per task), each with its direction's priority
/// (`incPrio`: forward lemmas count double).
pub fn rw_find_decls(
    m: &mut MetaM<'_>,
    module_ref: &lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<RwEntry>,
    e: &Expr,
) -> MetaResult<LArray<Prod<Name, Prod<lean_types::Boxed<bool>, Nat>>>> {
    use lean_types::lean::meta::tactic::rewrites::RwDirection;
    let inc_prio = |q: usize, entry: &Obj| -> Obj {
        let entry = RwEntry::cast_ref(entry);
        let (symm, prio) = match entry.snd().get() {
            RwDirection::Forward => (false, 2 * q),
            RwDirection::Backward => (true, q),
        };
        Prod::new(
            entry.fst().clone(),
            Prod::new(lean_types::Boxed::new(symm), Nat::from_u64(prio as u64)),
        )
        .into_obj()
    };
    let module_ref: lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<Obj> =
        lean_obj::Value::from_obj(module_ref.clone().into_obj());
    // Indexed as library search's tree is (spec 027 FR6): the imported tree is mapped from a
    // saved index when one was saved for this import and this search (its entry function,
    // dropped keys and task size, named by this role).
    let r = crate::meta::exact_index::with_role("Lean.Meta.Rewrites.rwFindDecls", || {
        crate::meta::lazy_discr_tree::find_matches_ext(
            m,
            &module_ref,
            RW_EXT.get(),
            &add_import_closure(),
            &dropped_keys(),
            // `constantsPerImportTask`
            &Nat::small(6500),
            &lean_types::Option::none(),
            &inc_prio,
            e,
        )
    })?;
    Ok(LArray::from_obj(r.into_obj()))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Rewrites.droppedKeys", module = "Lean.Meta.Tactic.Rewrites")] pub c_l_lean_meta_rewrites_droppedkeys "Lean.Meta.Rewrites.droppedKeys" = {
        let v1058_x_1 = boxed(0);
        let v1055_x_1 = c_l_lean_meta_rewrites_droppedkeys_closed_0();
        let v1055_x_2 = boxed(3);
        let v1056_x_1 = ctor(1, [v1055_x_2.clone(), v1055_x_1.clone()], 0).finish();
        let v1056_x_2 = boxed(3);
        let v1057_x_1 = ctor(1, [v1056_x_2.clone(), v1056_x_1.clone()], 0).finish();
        let v1054_x_1 = nat(3);
        let v1053_x_1 = s("Eq");
        let v1054_x_2 = f_l_lean_name_mkstr1(v1053_x_1.clone());
        let v1057_x_2 = ctor(0, [v1054_x_2.clone(), v1054_x_1.clone()], 0).finish();
        let v1058_x_2 = ctor(1, [v1057_x_2.clone(), v1057_x_1.clone()], 0).finish();
        let v1059_x_1 = ctor(1, [v1058_x_2.clone(), v1058_x_1.clone()], 0).finish();
        let v1059_x_2 = c_l_lean_meta_rewrites_droppedkeys_closed_0();
        ctor(1, [v1059_x_2.clone(), v1059_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_rewrites_droppedkeys_closed_0 "Lean.Meta.Rewrites.droppedKeys._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = boxed(3);
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
}
