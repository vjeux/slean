//! `Lean.Meta.Tactic.SplitIf` (`Lean/Meta/Tactic/SplitIf.lean`): finding the `if-then-else` or
//! `match` to split (`findSplit?`), and splitting an `if` in the target or a hypothesis.
//!
//! Not ported (the compiled originals run): the simp contexts, simprocs and discharger the
//! `split` simplification uses (`getSimpContext`, `getSimpContext'`, `discharge?`,
//! `reduceIte'`, `reduceDIte'`, `getSimprocs`, `mkDischarge?`).

use crate::calls;
use crate::meta::tactic::cases::by_cases_dec;
use crate::names;
use lean_obj::{LArray, LeanStatic};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::message::MessageDataApi;
use lean_types::lean::meta::basic::{FunInfoApi, ParamInfoApi};
use lean_types::lean::meta::r#match::matcher_info::{MatcherInfo, MatcherInfoApi};
use lean_types::lean::meta::tactic::cases::{ByCasesSubgoal, ByCasesSubgoalApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_core::rt::trace::trace;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use std::collections::HashSet;

static NAME_ITE: LeanStatic<Name> = LeanStatic::new();
static NAME_DITE: LeanStatic<Name> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();
static NAME_BACKWARD_SPLIT: LeanStatic<Name> = LeanStatic::new();
static TRACE_SPLIT_DEBUG: LeanStatic<Name> = LeanStatic::new();
static TRACE_SPLIT_IF: LeanStatic<Name> = LeanStatic::new();
static TRACE_SPLIT_FAILURE: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_ITE.set(names::simple("ite"));
    NAME_DITE.set(names::simple("dite"));
    NAME_H.set(names::simple("h"));
    NAME_BACKWARD_SPLIT.set(dotted(&["backward", "split"]));
    TRACE_SPLIT_DEBUG.set(dotted(&["split", "debug"]));
    TRACE_SPLIT_IF.set(dotted(&["Meta", "Tactic", "splitIf"]));
    TRACE_SPLIT_FAILURE.set(dotted(&["split", "failure"]));
}

/// `SplitKind` (`ite`, `match`, `both`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SplitKind {
    Ite = 0,
    Match = 1,
    Both = 2,
}

impl SplitKind {
    pub fn from_u8(k: u8) -> SplitKind {
        match k {
            0 => SplitKind::Ite,
            1 => SplitKind::Match,
            _ => SplitKind::Both,
        }
    }

    /// `kind.considerIte`.
    pub fn consider_ite(self) -> bool {
        matches!(self, SplitKind::Ite | SplitKind::Both)
    }

    /// `kind.considerMatch`.
    pub fn consider_match(self) -> bool {
        matches!(self, SplitKind::Match | SplitKind::Both)
    }
}

/// `FindSplitImpl.Context`.
struct FindCtx<'s> {
    exception_set: &'s [Expr],
    kind: SplitKind,
}

fn is_app_of(e: &Expr, n: &Name) -> bool {
    matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, n))
}

/// `e.getArg! i n`: `e.getRevArg! (n - i - 1)`.
fn get_arg_bang(e: &Expr, i: usize, n: usize) -> Expr {
    let args = e.get_app_args();
    let rev = n.wrapping_sub(i).wrapping_sub(1);
    if rev < args.len() {
        args[args.len() - 1 - rev].clone()
    } else {
        calls::default_expr()
    }
}

/// `e.getBoundedAppFn k`: `e` without its last `k` arguments.
fn get_bounded_app_fn(e: &Expr, k: usize) -> Expr {
    let mut e = e.clone();
    for _ in 0..k {
        e = match e.view() {
            ExprView::App { r#fn, .. } => r#fn.clone(),
            _ => return e,
        };
    }
    e
}

fn nat(n: &lean_obj::Nat) -> usize {
    calls::nat_to_usize(n)
}

/// `isCandidate? env ctx e`.
fn is_candidate(m: &MetaM<'_>, ctx: &FindCtx<'_>, e: &Expr) -> Option<Expr> {
    let ret = |e: Expr| {
        if ctx.exception_set.iter().any(|x| calls::expr_eqv(x, &e)) {
            None
        } else {
            Some(e)
        }
    };
    if ctx.kind.consider_ite() && (is_app_of(e, NAME_ITE.get()) || is_app_of(e, NAME_DITE.get())) {
        let num_args = e.get_app_num_args();
        if num_args >= 5 && get_arg_bang(e, 1, 5).loose_bvar_range() == 0 {
            return ret(get_bounded_app_fn(e, num_args - 5));
        }
    }
    if ctx.kind.consider_match() {
        let info: Option<MatcherInfo> =
            lean_calls::lean::meta::r#match::matcher_info::is_matcher_app_core_q(
                m.env().clone(),
                e,
            )
            .get()
            .cloned();
        if let Some(info) = info {
            let args = e.get_app_args();
            let first =
                nat(&lean_calls::lean::meta::r#match::matcher_info::get_first_discr_pos(&info));
            for i in first..first + nat(info.num_discrs()) {
                if args
                    .get(i)
                    .cloned()
                    .unwrap_or_else(calls::default_expr)
                    .loose_bvar_range()
                    > 0
                {
                    return None;
                }
            }
            let arity = nat(&lean_calls::lean::meta::r#match::matcher_info::arity(&info));
            return ret(get_bounded_app_fn(e, args.len().saturating_sub(arity)));
        }
    }
    None
}

/// `FindSplitImpl.visit e` (`OptionT FindM`): `None` is the `OptionT` failure.
fn visit(
    m: &mut MetaM<'_>,
    ctx: &FindCtx<'_>,
    visited: &mut HashSet<usize>,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    // `checkVisited`, by pointer.
    if !visited.insert(lean_obj::Value::as_obj(e).addr()) {
        return Ok(None);
    }
    if let Some(c) = is_candidate(m, ctx, e) {
        return Ok(Some(c));
    }
    if e.loose_bvar_range() == 0 && lean_calls::lean::meta::infer_type::is_proof(m, e.clone())? {
        return Ok(None);
    }
    match e.view() {
        ExprView::Lam { body, .. } => visit(m, ctx, visited, body),
        ExprView::Proj { r#struct, .. } => visit(m, ctx, visited, r#struct),
        ExprView::Mdata { expr, .. } => visit(m, ctx, visited, expr),
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            if let Some(r) = visit(m, ctx, visited, binder_type)? {
                return Ok(Some(r));
            }
            visit(m, ctx, visited, body)
        }
        ExprView::LetE { value, body, .. } => {
            if let Some(r) = visit(m, ctx, visited, value)? {
                return Ok(Some(r));
            }
            visit(m, ctx, visited, body)
        }
        ExprView::App { .. } => visit_app(m, ctx, visited, e),
        _ => Ok(None),
    }
}

/// `FindSplitImpl.visit.visitApp? e`.
fn visit_app(
    m: &mut MetaM<'_>,
    ctx: &FindCtx<'_>,
    visited: &mut HashSet<usize>,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    let f = e.get_app_fn().clone();
    let args = e.get_app_args();
    let param_info: Vec<(bool, bool)> = if f.loose_bvar_range() > 0 {
        Vec::new()
    } else {
        let info = lean_calls::lean::meta::fun_info::get_fun_info(
            m,
            f.clone(),
            lean_types::Option::none(),
        )?;
        info.param_info()
            .iter()
            .map(|p| {
                (
                    p.is_prop(),
                    p.binder_info() == lean_types::lean::expr::BinderInfo::Default,
                )
            })
            .collect()
    };
    for (i, arg) in args.iter().enumerate() {
        if let Some(&(is_prop, explicit)) = param_info.get(i) {
            if !is_prop && explicit {
                if let Some(found) = visit(m, ctx, visited, arg)? {
                    return Ok(Some(found));
                }
            }
        } else if let Some(found) = visit(m, ctx, visited, arg)? {
            return Ok(Some(found));
        }
    }
    visit(m, ctx, visited, &f)
}

fn is_ite(e: &Expr) -> bool {
    e.get_app_num_args() == 5 && is_app_of(e, NAME_ITE.get())
}

fn is_dite(e: &Expr) -> bool {
    e.get_app_num_args() == 5 && is_app_of(e, NAME_DITE.get())
}

/// `findSplit? e kind exceptionSet`: the `if-then-else` or `match` to split.
pub fn find_split(
    m: &mut MetaM<'_>,
    e: Expr,
    kind: SplitKind,
    exception_set: &[Expr],
) -> MetaResult<Option<Expr>> {
    let e = m.instantiate_mvars(e);
    find_split_go(m, &e, kind, exception_set)
}

/// `findSplit?.go e`.
fn find_split_go(
    m: &mut MetaM<'_>,
    e: &Expr,
    kind: SplitKind,
    exception_set: &[Expr],
) -> MetaResult<Option<Expr>> {
    let ctx = FindCtx {
        exception_set,
        kind,
    };
    let mut visited = HashSet::new();
    let Some(target) = visit(m, &ctx, &mut visited, e)? else {
        return Ok(None);
    };
    trace(m, TRACE_SPLIT_DEBUG.get(), || {
        m!("candidate:", indent_expr(&target))
    })?;
    if is_ite(&target) || is_dite(&target) {
        let cond = get_arg_bang(&target, 1, 5);
        Ok(Some(
            find_split_go(m, &cond, kind, exception_set)?.unwrap_or(target),
        ))
    } else {
        Ok(Some(target))
    }
}

/// `findIfToSplit? e`: the condition and the decidability instance of the `if` to split.
fn find_if_to_split(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Option<(Expr, Expr)>> {
    Ok(find_split(m, e, SplitKind::Ite, &[])?
        .map(|ite| (get_arg_bang(&ite, 1, 5), get_arg_bang(&ite, 2, 5))))
}

/// `SplitIf.splitIfAt? mvarId e hName?`.
pub fn split_if_at(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: Expr,
    h_name: Option<Name>,
) -> MetaResult<Option<(ByCasesSubgoal, ByCasesSubgoal)>> {
    m.with_mvar_context(mvar_id, |m| {
        let e = m.instantiate_mvars(e);
        if let Some((cond, dec_inst)) = find_if_to_split(m, e.clone())? {
            let h_name = match h_name {
                None => lean_calls::lean::core_m::mk_fresh_user_name(
                    m.inner_mut(),
                    NAME_H.get().clone(),
                )?,
                Some(h) => h,
            };
            trace(m, TRACE_SPLIT_IF.get(), || {
                m!("splitting on ", dec_inst.clone())
            })?;
            Ok(Some(by_cases_dec(m, mvar_id, cond, dec_inst, &h_name)?))
        } else {
            trace(m, TRACE_SPLIT_IF.get(), || {
                m!("could not find if to split:", indent_expr(&e))
            })?;
            Ok(None)
        }
    })
}

/// `getNumIndices mvarId`: the size of the goal's local context.
fn get_num_indices(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<lean_obj::Nat> {
    lean_calls::lean::meta::tactic::split_if::get_num_indices(m, mvar_id.clone())
}

fn use_new_semantics(m: &MetaM<'_>, use_new: bool) -> bool {
    use slean_core::rt::core_m::CoreOps;
    use_new
        || !slean_core::rt::options::get_bool(m.inner().options(), NAME_BACKWARD_SPLIT.get(), true)
}

fn default_stats() -> lean_types::lean::meta::tactic::simp::types::Stats {
    lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone()
}

/// `simpIfTarget mvarId useDecide useNewSemantics`.
pub fn simp_if_target(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    use_decide: bool,
    use_new: bool,
) -> MetaResult<MVarId> {
    use lean_calls::lean::meta::tactic::split_if as si;
    let r = if use_new_semantics(m, use_new) {
        let ctx = si::get_simp_context_prime(m)?;
        let num_indices = get_num_indices(m, mvar_id)?;
        let s = si::get_simprocs(m, num_indices, use_decide)?;
        lean_calls::lean::meta::tactic::simp::main::simp_target(
            m,
            mvar_id.clone(),
            ctx,
            s,
            lean_types::Option::none(),
            false,
            default_stats(),
        )?
    } else {
        let ctx = si::get_simp_context(m)?;
        let d = m.with_mvar_context(mvar_id, |m| si::mk_discharge_q(m, use_decide))?;
        lean_calls::lean::meta::tactic::simp::main::simp_target(
            m,
            mvar_id.clone(),
            ctx,
            LArray::new(),
            lean_types::Option::some(d),
            false,
            default_stats(),
        )?
    };
    Ok(r.fst()
        .get()
        .cloned()
        .expect("simpTarget with mayCloseGoal := false keeps the goal"))
}

/// `simpIfLocalDecl mvarId fvarId useNewSemantics`.
pub fn simp_if_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    use_new: bool,
) -> MetaResult<MVarId> {
    use lean_calls::lean::meta::tactic::split_if as si;
    let r = if use_new_semantics(m, use_new) {
        let ctx = si::get_simp_context_prime(m)?;
        let num_indices = get_num_indices(m, mvar_id)?;
        let s = si::get_simprocs(m, num_indices, false)?;
        lean_calls::lean::meta::tactic::simp::main::simp_local_decl(
            m,
            mvar_id.clone(),
            fvar_id.clone(),
            ctx,
            s,
            lean_types::Option::none(),
            false,
            default_stats(),
        )?
    } else {
        let ctx = si::get_simp_context(m)?;
        let d = m.with_mvar_context(mvar_id, |m| si::mk_discharge_q(m, false))?;
        lean_calls::lean::meta::tactic::simp::main::simp_local_decl(
            m,
            mvar_id.clone(),
            fvar_id.clone(),
            ctx,
            LArray::new(),
            lean_types::Option::some(d),
            false,
            default_stats(),
        )?
    };
    Ok(r.fst()
        .get()
        .map(|p| p.snd().clone())
        .expect("simpLocalDecl with mayCloseGoal := false keeps the goal"))
}

/// `commitWhenSome? x`: the state rolled back when `x` returns `none` or throws.
fn commit_when_some<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Option<T>>,
) -> MetaResult<Option<T>> {
    let s = m.save_state()?;
    match x(m) {
        Ok(Some(a)) => Ok(Some(a)),
        Ok(None) => {
            m.restore(&s)?;
            Ok(None)
        }
        Err(e) => {
            m.restore(&s)?;
            Err(e)
        }
    }
}

/// `splitIfTarget? mvarId hName? useNewSemantics`.
pub fn split_if_target(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    h_name: Option<Name>,
    use_new: bool,
) -> MetaResult<Option<(ByCasesSubgoal, ByCasesSubgoal)>> {
    commit_when_some(m, |m| {
        let ty = crate::meta::tactic::util::get_type(m, mvar_id)?;
        let Some((s1, s2)) = split_if_at(m, mvar_id, ty, h_name)? else {
            return Ok(None);
        };
        let g1 = simp_if_target(m, s1.mvar_id(), false, use_new)?;
        let g2 = simp_if_target(m, s2.mvar_id(), false, use_new)?;
        if s1.mvar_id() == &g1 && s2.mvar_id() == &g2 {
            trace(m, TRACE_SPLIT_FAILURE.get(), || {
                m!(
                    "`split` tactic failed to simplify target using new hypotheses Goals:\n",
                    lean_types::lean::message::MessageData::of_goal(g1.clone()),
                    "\n",
                    lean_types::lean::message::MessageData::of_goal(g2.clone())
                )
            })?;
            Ok(None)
        } else {
            Ok(Some((s1.with_mvar_id(g1), s2.with_mvar_id(g2))))
        }
    })
}

/// `splitIfLocalDecl? mvarId fvarId hName?`.
pub fn split_if_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    h_name: Option<Name>,
) -> MetaResult<Option<(MVarId, MVarId)>> {
    commit_when_some(m, |m| {
        m.with_mvar_context(mvar_id, |m| {
            let ty = m.infer_type(Expr::fvar(fvar_id.clone()))?;
            let Some((s1, s2)) = split_if_at(m, mvar_id, ty, h_name)? else {
                return Ok(None);
            };
            let g1 = simp_if_local_decl(m, s1.mvar_id(), fvar_id, false)?;
            let g2 = simp_if_local_decl(m, s2.mvar_id(), fvar_id, false)?;
            if s1.mvar_id() == &g1 && s2.mvar_id() == &g2 {
                trace(m, TRACE_SPLIT_FAILURE.get(), || {
                    m!(
                        "`split` tactic failed to simplify target using new hypotheses Goals:\n",
                        lean_types::lean::message::MessageData::of_goal(g1.clone()),
                        "\n",
                        lean_types::lean::message::MessageData::of_goal(g2.clone())
                    )
                })?;
                Ok(None)
            } else {
                Ok(Some((g1, g2)))
            }
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::Value;

    pub fn find_split_q(
        m: &mut MetaM<'_>,
        e: Expr,
        kind: lean_types::lean::meta::tactic::split_if::SplitKind,
        exception_set: lean_types::lean_std::data::hash_set::basic::HashSet<Expr>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::init_ports();
        use lean_containers::HashSetExt;
        let mut ex = Vec::new();
        exception_set.fold((), |(), x: &Expr| ex.push(x.clone()));
        Ok(
            match super::find_split(m, e, SplitKind::from_u8(kind as u8), &ex)? {
                Some(x) => lean_types::Option::some(x),
                None => lean_types::Option::none(),
            },
        )
    }

    pub fn split_if_at_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        h_name: lean_types::Option<Name>,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<ByCasesSubgoal, ByCasesSubgoal>>> {
        crate::init_ports();
        Ok(
            match super::split_if_at(m, &mvar_id, e, h_name.get().cloned())? {
                Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
                None => lean_types::Option::none(),
            },
        )
    }

    pub fn simp_if_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        use_decide: bool,
        use_new: bool,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::simp_if_target(m, &mvar_id, use_decide, use_new)
    }

    pub fn simp_if_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        use_new: bool,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::simp_if_local_decl(m, &mvar_id, &fvar_id, use_new)
    }

    pub fn split_if_target_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h_name: lean_types::Option<Name>,
        use_new: bool,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<ByCasesSubgoal, ByCasesSubgoal>>> {
        crate::init_ports();
        Ok(
            match super::split_if_target(m, &mvar_id, h_name.get().cloned(), use_new)? {
                Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
                None => lean_types::Option::none(),
            },
        )
    }

    pub fn split_if_local_decl_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        h_name: lean_types::Option<Name>,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<MVarId, MVarId>>> {
        crate::init_ports();
        Ok(
            match super::split_if_local_decl(m, &mvar_id, &fvar_id, h_name.get().cloned())? {
                Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
                None => lean_types::Option::none(),
            },
        )
    }

    #[allow(dead_code)]
    fn _value_in_scope(e: &Expr) -> &lean_obj::Obj {
        e.as_obj()
    }
}
