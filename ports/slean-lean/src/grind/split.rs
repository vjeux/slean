//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/Split.lean` (Copyright Microsoft
//! Corporation, Apache 2.0), part one: the readiness of case-split candidates (`checkSplitStatus`
//! and its per-shape checks), the choice of the next split (`selectNextSplit?`), and the major
//! premise of the `cases` it performs. The anchor listing (`getSplitCandidateAnchors`, generic
//! over a filter), the tactic-script syntax and the `Action` split machinery stay Lean's.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::core::rt::message::indent_expr;
use crate::grind::anchor::{anchor_ref_matches, split_info_get_anchor};
use crate::grind::goal_types::{entry_is_eq_false as is_eq_false, entry_is_eq_true as is_eq_true};
use crate::grind::handles::{Res, config, grind, meta, report_issue, trace_goal};
use crate::grind::meta_calls::infer_type;
use crate::grind::util::{is_dite, is_ite};
use crate::m;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{Nat, Value};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
use lean_types::lean::meta::tactic::grind::split::{SplitCandidate, SplitStatus, SplitStatusView};
use lean_types::lean::meta::tactic::grind::types::{SplitInfo, SplitInfoView};
use lean_types::monad::{GoalM, GrindM};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::HashMapExt;

name! {
    OR = "Or",
    AND = "And",
    EQ = "Eq",
    NOT = "Not",
    EM = "Lean.Grind.em",
    OR_OF_AND_EQ_FALSE = "Lean.Grind.or_of_and_eq_false",
    OF_EQ_EQ_TRUE = "Lean.Grind.of_eq_eq_true",
    OF_EQ_EQ_FALSE = "Lean.Grind.of_eq_eq_false",
    CLS_DEBUG_SPLIT = "grind.debug.split",
    CLS_SPLIT = "grind.split",
}

fn ready(n: usize) -> SplitStatus {
    SplitStatus::ready(Nat::small(n), false, false)
}

/// `checkEMStatus c` (private): whether `grind` must case-split on `c ∨ ¬c` (see `mkGrindEM`); the
/// split is resolved once `c` is known to be `True` or `False`.
fn check_em_status(g: &mut GoalM<'_>, c: &Expr) -> Res<SplitStatus> {
    if crate::grind::goal_types::entry_is_eq_true(g, c.clone())?
        || crate::grind::goal_types::entry_is_eq_false(g, c.clone())?
    {
        Ok(SplitStatus::resolved())
    } else {
        Ok(ready(2))
    }
}

/// `checkDisjunctStatus e a b` (private): `e = a ∨ b` is ready when true with neither side true.
fn check_disjunct_status(g: &mut GoalM<'_>, e: &Expr, a: &Expr, b: &Expr) -> Res<SplitStatus> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        if crate::grind::goal_types::entry_is_eq_true(g, a.clone())? || is_eq_true(g, b.clone())? {
            Ok(SplitStatus::resolved())
        } else {
            Ok(ready(2))
        }
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        Ok(SplitStatus::resolved())
    } else {
        Ok(SplitStatus::not_ready())
    }
}

/// `checkConjunctStatus e a b` (private): `e = a ∧ b` is ready when false with neither side false.
fn check_conjunct_status(g: &mut GoalM<'_>, e: &Expr, a: &Expr, b: &Expr) -> Res<SplitStatus> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        Ok(SplitStatus::resolved())
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        if crate::grind::goal_types::entry_is_eq_false(g, a.clone())? || is_eq_false(g, b.clone())?
        {
            Ok(SplitStatus::resolved())
        } else {
            Ok(ready(2))
        }
    } else {
        Ok(SplitStatus::not_ready())
    }
}

/// `checkIffStatus e a b` (private): `e = (a = b)` between propositions.
fn check_iff_status(g: &mut GoalM<'_>, e: &Expr, a: &Expr, b: &Expr) -> Res<SplitStatus> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        let same = (crate::grind::goal_types::entry_is_eq_true(g, a.clone())?
            && crate::grind::goal_types::entry_is_eq_true(g, b.clone())?)
            || (crate::grind::goal_types::entry_is_eq_false(g, a.clone())?
                && is_eq_false(g, b.clone())?);
        Ok(if same {
            SplitStatus::resolved()
        } else {
            ready(2)
        })
    } else if crate::grind::goal_types::entry_is_eq_false(g, e.clone())? {
        let differ = (crate::grind::goal_types::entry_is_eq_true(g, a.clone())?
            && crate::grind::goal_types::entry_is_eq_false(g, b.clone())?)
            || (crate::grind::goal_types::entry_is_eq_false(g, a.clone())?
                && crate::grind::goal_types::entry_is_eq_true(g, b.clone())?);
        Ok(if differ {
            SplitStatus::resolved()
        } else {
            ready(2)
        })
    } else {
        Ok(SplitStatus::not_ready())
    }
}

/// `isCongrToPrevSplit c` (private): `c` congruent to a split already performed.
fn is_congr_to_prev_split(g: &mut GoalM<'_>, c: &Expr) -> Res<bool> {
    if !matches!(c.view(), ExprView::App { .. }) {
        return Ok(false);
    }
    let goal = crate::grind::handles::get_goal(g);
    let resolved =
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::<ExprPtr>::cast_ref(
            goal.to_goal_state().split().resolved(),
        )
        .clone();
    let found = slean_rt::containers::PersistentHashSetExt::fold(&resolved, false, |flag, k| {
        flag || {
            let c2 = k.expr().clone();
            matches!(c2.view(), ExprView::App { .. })
                && crate::grind::goal_types::entry_goal_is_congruent(&goal, c.clone(), c2)
        }
    });
    Ok(found)
}

/// `checkDefaultSplitStatus e` (private).
fn check_default_split_status(g: &mut GoalM<'_>, e: &Expr) -> Res<SplitStatus> {
    let (head, args) = spine(e);
    if let Some([a, b]) = app_of(&head, &args, OR.get(), 2) {
        let (a, b) = (a.clone(), b.clone());
        return check_disjunct_status(g, e, &a, &b);
    }
    if let Some([a, b]) = app_of(&head, &args, AND.get(), 2) {
        let (a, b) = (a.clone(), b.clone());
        return check_conjunct_status(g, e, &a, &b);
    }
    if let Some([_, a, b]) = app_of(&head, &args, EQ.get(), 3) {
        let (a, b) = (a.clone(), b.clone());
        return if crate::grind::core::is_morally_iff(&e) {
            check_iff_status(g, e, &a, &b)
        } else {
            Ok(ready(2))
        };
    }
    if let Some([a]) = app_of(&head, &args, NOT.get(), 1) {
        let a = a.clone();
        return check_em_status(g, &a);
    }
    if is_ite(e) || is_dite(e) {
        let c = nth_arg(e, 1);
        return check_em_status(g, &c);
    }
    if crate::grind::split_info::is_resolved_case_split(g, e)? {
        let e2 = e.clone();
        trace_goal(g, CLS_DEBUG_SPLIT.get(), |_| {
            Ok(m!("split resolved: ", e2.clone()))
        })?;
        return Ok(SplitStatus::resolved());
    }
    if is_congr_to_prev_split(g, e)? {
        return Ok(SplitStatus::resolved());
    }
    let env = crate::core::rt::core_m::CoreOps::env(crate::grind::handles::core(g));
    if let Some(info) =
        crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(env, e).get()
    {
        return Ok(SplitStatus::ready(
            crate::meta_match::match_::matcher_info::exports::num_alts(info),
            false,
            false,
        ));
    }
    let f = app_fn(e);
    if let ExprView::Const { decl_name, .. } = f.view()
        && let Some(info) =
            crate::meta::basic_misc::exports::is_inductive_predicate_q(meta(g), decl_name.clone())?
                .get()
                .cloned()
        && crate::grind::goal_types::entry_is_eq_true(g, e.clone())?
    {
        return Ok(SplitStatus::ready(
            Nat::small(info.ctors().iter().count()),
            info.is_rec(),
            false,
        ));
    }
    if let ExprView::Fvar { .. } = e.view() {
        let t = infer_type(meta(g), e.clone())?;
        let ty = crate::meta::meta_basic::exports::whnf_d(meta(g), t)?;
        let report = |g: &mut GoalM<'_>| -> Res<SplitStatus> {
            report_issue(
                g,
                m!(
                    "cannot perform case-split on ",
                    e.clone(),
                    ", unexpected type",
                    indent_expr(&ty)
                ),
            )?;
            Ok(SplitStatus::resolved())
        };
        let ExprView::Const { decl_name, .. } = app_fn(&ty).view() else {
            return report(g);
        };
        let cinfo = crate::core::rt::monad_env::get_const_info(meta(g), decl_name.clone())?;
        let ConstantInfoView::InductInfo { val } = cinfo.view() else {
            return report(g);
        };
        return Ok(SplitStatus::ready(
            Nat::small(val.ctors().iter().count()),
            val.is_rec(),
            false,
        ));
    }
    Ok(SplitStatus::not_ready())
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

fn app_num_args(e: &Expr) -> usize {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    n
}

/// `e.getArg! i`.
fn nth_arg(e: &Expr, i: usize) -> Expr {
    let n = app_num_args(e);
    let mut f = e;
    let mut k = n;
    while let ExprView::App { r#fn, arg } = f.view() {
        k -= 1;
        if k == i {
            return arg.clone();
        }
        f = r#fn;
    }
    e.clone()
}

/// `checkSplitInfoArgStatus a b eq`: an argument split between `a` and `b`.
#[lean_obj::lean_export("Lean.Meta.Grind.checkSplitInfoArgStatus", boxed)]
pub fn check_split_info_arg_status(
    g: &mut GoalM<'_>,
    a: Expr,
    b: Expr,
    eq: Expr,
) -> Res<SplitStatus> {
    if crate::grind::goal_types::entry_is_eq_true(g, eq.clone())?
        || crate::grind::goal_types::entry_is_eq_false(g, eq.clone())?
    {
        return Ok(SplitStatus::resolved());
    }
    let goal = crate::grind::handles::get_goal(g);
    let key = Prod::new(a.clone(), b.clone());
    let is: Vec<Nat> = goal
        .to_goal_state()
        .split()
        .arg_pos_map()
        .get(&key)
        .map(|l| l.iter().cloned().collect())
        .unwrap_or_default();
    let mut j = app_num_args(&a);
    let (mut it_a, mut it_b) = (a.clone(), b.clone());
    loop {
        let (Some((fa, arg_a)), Some((fb, arg_b))) = (app_parts(&it_a), app_parts(&it_b)) else {
            return Ok(ready(2));
        };
        j = j.saturating_sub(1);
        if !is.iter().any(|x| *x == Nat::small(j))
            && !crate::grind::goal_types::is_eqv(g, &arg_a, &arg_b)?
        {
            let (a2, b2, eq2) = (a.clone(), b.clone(), eq.clone());
            trace_goal(g, CLS_SPLIT.get(), |g| {
                let generation = crate::grind::goal_types::get_generation(g, &eq2)?;
                Ok(m!(
                    "may be irrelevant\na: ",
                    a2.clone(),
                    "\nb: ",
                    b2.clone(),
                    "\neq: ",
                    eq2.clone(),
                    "\narg_a: ",
                    arg_a.clone(),
                    "\narg_b: ",
                    arg_b.clone(),
                    ", gen: ",
                    crate::core::rt::message::of_text(&generation.to_string())
                ))
            })?;
            return Ok(SplitStatus::ready(Nat::small(2), false, true));
        }
        it_a = fa;
        it_b = fb;
    }
}

fn app_parts(e: &Expr) -> Option<(Expr, Expr)> {
    match e.view() {
        ExprView::App { r#fn, arg } => Some((r#fn.clone(), arg.clone())),
        _ => None,
    }
}

/// `checkForallStatus imp h` (private): the implication `imp` is ready when true with neither
/// side decided.
fn check_forall_status(g: &mut GoalM<'_>, imp: &Expr) -> Res<SplitStatus> {
    if crate::grind::goal_types::entry_is_eq_true(g, imp.clone())? {
        let ExprView::ForallE {
            binder_type: p,
            body: q,
            ..
        } = imp.view()
        else {
            return Ok(SplitStatus::not_ready());
        };
        let (p, q) = (p.clone(), q.clone());
        if crate::grind::goal_types::entry_is_eq_true(g, p.clone())?
            || crate::grind::goal_types::entry_is_eq_false(g, p)?
        {
            return Ok(SplitStatus::resolved());
        }
        if q.loose_bvar_range() == 0
            && (crate::grind::goal_types::entry_is_eq_true(g, q.clone())?
                || crate::grind::goal_types::entry_is_eq_false(g, q)?)
        {
            return Ok(SplitStatus::resolved());
        }
        Ok(ready(2))
    } else if crate::grind::goal_types::entry_is_eq_false(g, imp.clone())? {
        Ok(SplitStatus::resolved())
    } else {
        Ok(SplitStatus::not_ready())
    }
}

/// `checkSplitStatus s`.
pub fn check_split_status(g: &mut GoalM<'_>, s: &SplitInfo) -> Res<SplitStatus> {
    match s.view() {
        SplitInfoView::Default { e, .. } => check_default_split_status(g, e),
        SplitInfoView::Imp { e, .. } => check_forall_status(g, e),
        SplitInfoView::Arg { a, b, eq, .. } => {
            check_split_info_arg_status(g, a.clone(), b.clone(), eq.clone())
        }
    }
}

/// `checkAnchorRefs c` (private).
fn check_anchor_refs(g: &mut GrindM<'_>, c: &SplitInfo) -> Res<bool> {
    let Some(refs) = crate::grind::grind_m::get_anchor_refs(g)?.get().cloned() else {
        return Ok(true);
    };
    let anchor = split_info_get_anchor(g, c)?;
    Ok(refs.iter().any(|r| anchor_ref_matches(r, anchor)))
}

/// `selectNextSplit?` (private): the best ready candidate (unpostponed, one case and
/// non-recursive, smaller generation, fewer cases), the candidates not ready kept for later.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.selectNextSplit?",
    boxed
)]
pub fn select_next_split_q(g: &mut GoalM<'_>) -> Res<SplitCandidate> {
    if crate::grind::goal_types::is_inconsistent(g)?
        || crate::grind::goal_limits::check_max_case_split(g)?
    {
        return Ok(SplitCandidate::none());
    }
    let cands: Vec<SplitInfo> = crate::grind::handles::get_goal(g)
        .to_goal_state()
        .split()
        .candidates()
        .iter()
        .cloned()
        .collect();
    let mut best: Option<(SplitInfo, Nat, bool, bool)> = None;
    let mut kept: Vec<SplitInfo> = Vec::new();
    for c in cands {
        if !check_anchor_refs(grind(g), &c)? {
            continue;
        }
        let ce = crate::grind::split_info::split_info_get_expr(&c);
        trace_goal(g, CLS_DEBUG_SPLIT.get(), |_| {
            Ok(m!("checking: ", ce.clone()))
        })?;
        let status = check_split_status(g, &c)?;
        match status.view() {
            SplitStatusView::NotReady => kept.push(c),
            SplitStatusView::Resolved => {}
            SplitStatusView::Ready {
                num_cases,
                is_rec,
                try_postpone,
            } => {
                let (num_cases, is_rec, try_postpone) = (num_cases.clone(), is_rec, try_postpone);
                if crate::grind::grind_m::cheap_cases_only(grind(g))? && num_cases > Nat::small(1) {
                    kept.push(c);
                    continue;
                }
                match best.take() {
                    None => best = Some((c, num_cases, is_rec, try_postpone)),
                    Some((c2, n2, r2, p2)) => {
                        let better = if p2 && !try_postpone {
                            true
                        } else if try_postpone && !p2 {
                            false
                        } else if num_cases == Nat::small(1) && !is_rec && n2 > Nat::small(1) {
                            true
                        } else if crate::grind::goal_types::split_info_get_generation(g, &c)?
                            < crate::grind::goal_types::split_info_get_generation(g, &c2)?
                        {
                            true
                        } else {
                            num_cases < n2
                        };
                        if better {
                            kept.push(c2);
                            best = Some((c, num_cases, is_rec, try_postpone));
                        } else {
                            kept.push(c);
                            best = Some((c2, n2, r2, p2));
                        }
                    }
                }
            }
        }
    }
    // `go` builds `cs'` by consing, then stores `cs'.reverse`: the kept candidates in order.
    let kept_list = List::from_vec(kept);
    let found = best.is_some();
    crate::grind::goal_types::modify_goal_state(g, move |gsm| {
        gsm.modify_struct(
            crate::grind::goal_types::gs_field::SPLIT,
            |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.split(),
            |sp| sp.with_candidates(kept_list),
        );
        if found {
            gsm.modify_struct(
                crate::grind::goal_types::gs_field::EMATCH,
                |s: &lean_types::lean::meta::tactic::grind::types::GoalState| s.ematch(),
                |em| em.with_num(Nat::small(0)),
            );
        }
    });
    Ok(match best {
        None => SplitCandidate::none(),
        Some((c, n, r, p)) => SplitCandidate::some(c, n, r, p),
    })
}

/// `mkGrindEM c` (private).
fn mk_grind_em(c: Expr) -> Expr {
    Expr::app(Expr::r#const(EM.get().clone(), List::nil()), c)
}

/// `mkCasesMajor c` (private): the major premise of the `cases` on `c`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.mkCasesMajor",
    boxed
)]
pub fn mk_cases_major(g: &mut GoalM<'_>, c: Expr) -> Res<Expr> {
    let (head, args) = spine(&c);
    if let Some([a, b]) = app_of(&head, &args, AND.get(), 2) {
        let (a, b) = (a.clone(), b.clone());
        let h = crate::grind::goal_types::mk_eq_false_proof(g, c.clone())?;
        return Ok([a, b, h].into_iter().fold(
            Expr::r#const(OR_OF_AND_EQ_FALSE.get().clone(), List::nil()),
            Expr::app,
        ));
    }
    if let Some([_, a, b]) = app_of(&head, &args, EQ.get(), 3) {
        let (a, b) = (a.clone(), b.clone());
        if crate::grind::core::is_morally_iff(&c) {
            if crate::grind::goal_types::entry_is_eq_true(g, c.clone())? {
                let h = crate::grind::goal_types::mk_eq_true_proof(g, c.clone())?;
                return Ok([a, b, h].into_iter().fold(
                    Expr::r#const(OF_EQ_EQ_TRUE.get().clone(), List::nil()),
                    Expr::app,
                ));
            }
            let h = crate::grind::goal_types::mk_eq_false_proof(g, c.clone())?;
            return Ok([a, b, h].into_iter().fold(
                Expr::r#const(OF_EQ_EQ_FALSE.get().clone(), List::nil()),
                Expr::app,
            ));
        }
        return Ok(mk_grind_em(c));
    }
    if let Some([e]) = app_of(&head, &args, NOT.get(), 1) {
        return Ok(mk_grind_em(e.clone()));
    }
    if is_ite(&c) || is_dite(&c) {
        return Ok(mk_grind_em(nth_arg(&c, 1)));
    }
    if crate::grind::goal_types::entry_is_eq_true(g, c.clone())? {
        let h = crate::grind::goal_types::mk_eq_true_proof(g, c.clone())?;
        return Ok(crate::meta::app_builder::exports::mk_of_eq_true_core_e(
            c, h,
        ));
    }
    Ok(c)
}

/// `casesWithTrace mvarId major` (private): `cases`, recording the inductive type when tracing.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Split.0.Lean.Meta.Grind.casesWithTrace", boxed, red_arg(x0, x1, x4 borrowed, x5 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn cases_with_trace(g: &mut GoalM<'_>, mvar_id: MVarId, major: Expr) -> Res<List<MVarId>> {
    if config(g).trace() {
        let t = infer_type(meta(g), major.clone())?;
        let t = crate::meta::meta_basic::exports::whnf_d(meta(g), t)?;
        if let ExprView::Const { decl_name, .. } = app_fn(&t).view() {
            crate::grind::types_ematch::save_cases(grind(g), decl_name.clone())?;
        }
    }
    crate::grind::cases::cases(meta(g), mvar_id, major)
}

/// `checkSplitStatus`'s C entry signature (`s` owned).
#[lean_obj::lean_export("Lean.Meta.Grind.checkSplitStatus", boxed)]
pub fn entry_check_split_status(g: &mut GoalM<'_>, s: SplitInfo) -> Res<SplitStatus> {
    check_split_status(g, &s)
}
