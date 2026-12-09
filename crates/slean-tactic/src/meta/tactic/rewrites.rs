//! `Lean.Meta.Tactic.Rewrites` (`Lean/Meta/Tactic/Rewrites.lean`): the search behind `rw?`:
//! candidate rewrites from the hypotheses and the lazy discrimination tree, tried in order.
//!
//! Not ported (the compiled originals run): the discrimination tree (`addImport`,
//! `createModuleTreeRef`, `rwFindDecls`), `rewriteCandidates`, `solveByElim` and
//! `RewriteResult.addSuggestion`.

use crate::calls;
use crate::meta::tactic::util::throw_error;
use crate::names;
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
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use std::collections::HashSet;

static NAME_CONGR_ARG: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_IFF: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_SYMM: LeanStatic<Name> = LeanStatic::new();
static TRACE_REWRITES: LeanStatic<Name> = LeanStatic::new();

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
    let hyps = crate::elab::tactic::generalize::get_local_hyps(m);
    let mut result = Vec::new();
    for h in hyps {
        if except.iter().any(|x| *x == h) {
            continue;
        }
        let he = Expr::fvar(h);
        let ty = m.infer_type(he.clone())?;
        let r = lean_calls::lean::meta::basic::forall_meta_telescope_reducing(
            m,
            ty,
            lean_types::Option::none(),
            0,
        )?;
        let ty = r.snd().snd().clone();
        let ty = lean_calls::lean::meta::basic::whnf_r(m, ty)?;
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
                    m.with_transparency(slean_meta::basic::TransparencyMode::Reducible, |m| {
                        let mv = calls::mk_fresh_expr_mvar(
                            m,
                            e.clone(),
                            lean_types::lean::metavar_context::MetavarKind::Natural,
                            names::anonymous(),
                        )?;
                        crate::meta::tactic::refl::refl(m, mv.mvar_id(), true)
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
    let f = lean_calls::lean::meta::basic::pp_expr(m, r.result().e_new().clone())?;
    let s = lean_calls::init::data::format::basic::pretty(
        f,
        &Nat::from_u64(120),
        Nat::from_u64(0),
        Nat::from_u64(0),
    );
    Ok(s.as_str().to_string())
}

pub use lean_types::lean::meta::tactic::rewrites::SideConditions;

/// `rwLemma ctx goal target side lem symm weight` (the compiled original; `lem` is the
/// `Expr ⊕ Name` candidate).
#[allow(clippy::too_many_arguments)]
fn rw_lemma(
    m: &mut MetaM<'_>,
    ctx: &MetavarContext,
    goal: &MVarId,
    target: &Expr,
    side: SideConditions,
    lem: &Obj,
    symm: bool,
    weight: &Nat,
) -> MetaResult<Option<RewriteResult>> {
    Ok(lean_calls::lean::meta::tactic::rewrites::rw_lemma(
        m,
        ctx.clone(),
        goal.clone(),
        target.clone(),
        side as u8,
        lean_types::init::core::Sum::from_obj(lem.clone()),
        symm,
        weight.clone(),
    )?
    .get()
    .cloned())
}

/// `RewriteResult.newGoal r`.
pub fn new_goal(r: &RewriteResult) -> Option<Expr> {
    if r.rfl_q() {
        None
    } else {
        Some(r.result().e_new().clone())
    }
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
        let remaining =
            lean_calls::lean::util::heartbeats::get_remaining_heartbeats(m.inner_mut())?;
        if calls::nat_to_usize(&remaining) < calls::nat_to_usize(cfg.min_heartbeats()) {
            return Ok(acc);
        }
        if acc.len() >= max {
            return Ok(acc);
        }
        let side = cfg.side();
        let res = without_modifying_state(m, |m| {
            with_mctx(m, cfg.mctx(), |m| {
                rw_lemma(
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
    use lean_calls::lean::util::heartbeats as hb;
    let mctx = m.mctx();
    let cands = lean_calls::lean::meta::tactic::rewrites::rewrite_candidates(
        m,
        hyps,
        module_ref,
        target.clone(),
        forbidden,
    )?;
    let max_hb = calls::nat_to_usize(&hb::get_max_heartbeats(m.inner_mut())?);
    let min_heartbeats = if max_hb == 0 {
        Nat::from_u64(0)
    } else {
        let remaining = calls::nat_to_usize(&hb::get_remaining_heartbeats(m.inner_mut())?);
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
    use super::*;

    pub fn rewrite_result_lemma(r: &MetaRewriteResult) -> lean_types::Option<Expr> {
        crate::init_ports();
        match super::rewrite_result_lemma(r) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }

    pub fn local_hypotheses(
        m: &mut MetaM<'_>,
        except: &List<FVarId>,
    ) -> MetaResult<LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>> {
        use lean_types::BoxedApi;
        crate::init_ports();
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

    pub fn dischargable_with_rfl_q(
        m: &mut MetaM<'_>,
        mctx: MetavarContext,
        e: Expr,
    ) -> MetaResult<bool> {
        crate::init_ports();
        super::dischargable_with_rfl(m, &mctx, &e)
    }

    pub fn new_goal(r: &RewriteResult) -> lean_types::Option<Expr> {
        crate::init_ports();
        match super::new_goal(r) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }

    #[allow(clippy::too_many_arguments)]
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
        crate::init_ports();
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
