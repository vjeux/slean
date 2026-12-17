//! `Lean.Meta.Tactic.SplitIf` (`Lean/Meta/Tactic/SplitIf.lean`): finding the `if-then-else` or
//! `match` to split (`findSplit?`), and splitting an `if` in the target or a hypothesis.
//!
//! `getSimpContext`, `discharge?` and `mkDischarge?` are the tactic-meta track's (the module moved
//! from tactics). Not ported yet (the compiled originals run): `getSimpContext'`, the simprocs
//! `reduceIte'`/`reduceDIte'` and `getSimprocs`.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::cases::by_cases_dec;
use crate::tactic::names;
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
    init_discharge_names();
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
fn is_candidate(
    env: &lean_types::lean::environment::LeanEnvironment,
    ctx: &FindCtx<'_>,
    e: &Expr,
) -> Option<Expr> {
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
            crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(env.clone(), e)
                .get()
                .cloned();
        if let Some(info) = info {
            let args = e.get_app_args();
            let first =
                nat(&crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(&info));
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
            let arity = nat(&crate::meta_match::match_::matcher_info::exports::arity(
                &info,
            ));
            return ret(get_bounded_app_fn(e, args.len().saturating_sub(arity)));
        }
    }
    None
}

/// `FindM`'s visited set (`PtrSet Expr`): a Rust set of addresses, or the Lean `PtrSet` the
/// exported `visit`/`checkVisited` thread.
pub(crate) trait Visited {
    /// `checkVisited e`: `false` (the `OptionT` failure) when `e` was seen, else recorded.
    fn check_visited(&mut self, e: &Expr) -> bool;
}

impl Visited for HashSet<usize> {
    fn check_visited(&mut self, e: &Expr) -> bool {
        self.insert(lean_obj::Value::as_obj(e).addr())
    }
}

/// A Lean `PtrSet Expr` (by pointer, as `ptrAddrUnsafe` hashes it).
pub(crate) struct LeanPtrSet(pub lean_obj::Obj);

impl Visited for LeanPtrSet {
    fn check_visited(&mut self, e: &Expr) -> bool {
        if crate::data::util::ptr_set::ptr_set_contains(&self.0, e.clone().into_obj()) {
            return false;
        }
        let s = std::mem::replace(&mut self.0, lean_obj::Obj::boxed(0));
        self.0 = crate::data::util::ptr_set::ptr_set_insert(s, e.clone().into_obj());
        true
    }
}

/// `FindSplitImpl.visit e` (`OptionT FindM`): `None` is the `OptionT` failure.
fn visit<V: Visited>(
    m: &mut MetaM<'_>,
    ctx: &FindCtx<'_>,
    visited: &mut V,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    if !visited.check_visited(e) {
        return Ok(None);
    }
    if let Some(c) = is_candidate(&m.env().clone(), ctx, e) {
        return Ok(Some(c));
    }
    if e.loose_bvar_range() == 0 && crate::meta::infer_type::exports::is_proof(m, e.clone())? {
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
fn visit_app<V: Visited>(
    m: &mut MetaM<'_>,
    ctx: &FindCtx<'_>,
    visited: &mut V,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    let f = e.get_app_fn().clone();
    let args = e.get_app_args();
    let param_info: Vec<(bool, bool)> = if f.loose_bvar_range() > 0 {
        Vec::new()
    } else {
        let info = crate::meta::fun_info::exports::get_fun_info_ported(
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

/// `findSplit?.find? e`: the first candidate `FindSplitImpl.visit` finds (from a fresh visited set).
fn find_split_find(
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
    Ok(Some(target))
}

/// `findSplit?.go e`.
fn find_split_go(
    m: &mut MetaM<'_>,
    e: &Expr,
    kind: SplitKind,
    exception_set: &[Expr],
) -> MetaResult<Option<Expr>> {
    let Some(target) = find_split_find(m, e, kind, exception_set)? else {
        return Ok(None);
    };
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
                None => {
                    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), NAME_H.get().clone())?
                }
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

/// `SplitIf.getBinderName e`: a lambda's binder name, else a fresh user name `h`.
fn get_binder_name(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Name> {
    match e.view() {
        ExprView::Lam { binder_name, .. } => Ok(binder_name.clone()),
        _ => crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), NAME_H.get().clone()),
    }
}

/// `getSimpContext'`: no rewriting rules (simprocs reduce the `if`s), every congruence theorem,
/// `{ Simp.neutralConfig with dsimp := false, letToHave := true }`.
fn get_simp_context_prime(
    m: &mut MetaM<'_>,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let config = slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
        .get()
        .clone()
        .with_dsimp(false)
        .with_let_to_have(true);
    // `simpTheorems := {}`: the empty `SimpTheoremsArray`.
    crate::simp::types::exports::mk_context(
        m,
        config,
        LArray::new(),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

/// `getNumIndices mvarId`: the size of the goal's local context.
fn get_num_indices(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<lean_obj::Nat> {
    m.with_mvar_context(mvar_id, |m| {
        Ok(crate::data::vocab::local_context::num_indices(
            m.lctx().clone(),
        ))
    })
}

fn use_new_semantics(m: &MetaM<'_>, use_new: bool) -> bool {
    use crate::core::rt::core_m::CoreOps;
    use_new
        || !crate::core::rt::options::get_bool(m.inner().options(), NAME_BACKWARD_SPLIT.get(), true)
}

pub(crate) fn default_stats() -> lean_types::lean::meta::tactic::simp::types::Stats {
    crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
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
    let r = if use_new_semantics(m, use_new) {
        let ctx = get_simp_context_prime(m)?;
        let num_indices = get_num_indices(m, mvar_id)?;
        let s = get_simprocs(&num_indices, use_decide);
        crate::simp::main::exports::simp_target(
            m,
            mvar_id.clone(),
            ctx,
            s,
            lean_types::Option::none(),
            false,
            default_stats(),
        )?
    } else {
        let ctx = crate::tactic::meta::tactic::split_if::exports::get_simp_context(m)?;
        let d = m.with_mvar_context(mvar_id, |m| {
            crate::tactic::meta::tactic::split_if::exports::mk_discharge_q(m, use_decide)
        })?;
        crate::simp::main::exports::simp_target(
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
    let r = if use_new_semantics(m, use_new) {
        let ctx = get_simp_context_prime(m)?;
        let num_indices = get_num_indices(m, mvar_id)?;
        let s = get_simprocs(&num_indices, false);
        crate::simp::main::exports::simp_local_decl(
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
        let ctx = crate::tactic::meta::tactic::split_if::exports::get_simp_context(m)?;
        let d = m.with_mvar_context(mvar_id, |m| {
            crate::tactic::meta::tactic::split_if::exports::mk_discharge_q(m, false)
        })?;
        crate::simp::main::exports::simp_local_decl(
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
        let ty = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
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
// ---------------------------------------------------------------------------------------------
// The simp contexts and discharger (tactic-meta track, from tactics).

static N_ITE_EQ_LEFT: LeanStatic<Name> = LeanStatic::new();
static N_ITE_EQ_RIGHT: LeanStatic<Name> = LeanStatic::new();
static N_DITE_EQ_LEFT: LeanStatic<Name> = LeanStatic::new();
static N_DITE_EQ_RIGHT: LeanStatic<Name> = LeanStatic::new();
static N_TRUE_BOOL: LeanStatic<Name> = LeanStatic::new();
static N_OF_DECIDE_EQ_TRUE: LeanStatic<Name> = LeanStatic::new();
static N_NOT_NOT_INTRO: LeanStatic<Name> = LeanStatic::new();

fn init_discharge_names() {
    N_ITE_EQ_LEFT.set(names::simple("ite_eq_left"));
    N_ITE_EQ_RIGHT.set(names::simple("ite_eq_right"));
    N_DITE_EQ_LEFT.set(names::simple("dite_eq_left"));
    N_DITE_EQ_RIGHT.set(names::simple("dite_eq_right"));
    N_TRUE_BOOL.set(dotted(&["Bool", "true"]));
    N_OF_DECIDE_EQ_TRUE.set(names::simple("of_decide_eq_true"));
    N_NOT_NOT_INTRO.set(names::simple("not_not_intro"));
}

/// `getSimpContext`: the `ite`/`dite` reduction theorems, all congruence theorems,
/// `Simp.neutralConfig` without `dsimp` and with `letToHave`.
pub fn get_simp_context(
    m: &mut MetaM<'_>,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    // The theorem names are v4.34's or v4.33's (`if_else_ge_4_34!` in `init_discharge_names`).
    use lean_types::init::meta_types::SimpConfigApi as _;
    let mut s =
        crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_INHABITED_SIMP_THEOREMS_DEFAULT
            .get()
            .clone();
    for n in [
        &N_ITE_EQ_LEFT,
        &N_ITE_EQ_RIGHT,
        &N_DITE_EQ_LEFT,
        &N_DITE_EQ_RIGHT,
    ] {
        s = crate::simp::simp_theorems::exports::add_const(
            m,
            s,
            n.get().clone(),
            true,
            false,
            lean_obj::Nat::small(1000),
        )?;
    }
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    let config = slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
        .get()
        .clone()
        .with_dsimp(false)
        .with_let_to_have(true);
    crate::simp::types::exports::mk_context(
        m,
        config,
        LArray::from_vec(vec![s]),
        congr,
        crate::lean_globals::lean::data::options::EMPTY
            .get()
            .clone(),
    )
}

/// `discharge? numIndices useDecide prop`: `prop` closed by `decide` (with `useDecide`, when it
/// has no free or meta variables), else by the last hypothesis older than `numIndices` (not an
/// auxiliary declaration) proving it or its double negation's argument.
pub fn discharge(
    m: &mut MetaM<'_>,
    num_indices: &lean_obj::Nat,
    use_decide: bool,
    prop: Expr,
) -> MetaResult<Option<Expr>> {
    use crate::meta::basic::LocalDeclExt as _;
    use lean_types::lean::expr::ExprApi as _;
    let prop = m.instantiate_mvars(prop);
    crate::core::rt::trace::trace(m, TRACE_SPLIT_IF.get(), || {
        let not_not = match crate::data::util::recognizers::not_not_q(&prop).get() {
            Some(a) => crate::data::vocab::message_format::of_expr_port(a.clone()),
            None => crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(
                    "<not-available>",
                )),
            ),
        };
        m!(
            "discharge? ",
            crate::data::vocab::message_format::of_expr_port(prop.clone()),
            ", ",
            not_not
        )
    })?;
    if use_decide {
        let p = m.instantiate_mvars(prop.clone());
        if !p.has_fvar() && !(p.has_expr_mvar() || p.has_level_mvar()) {
            let d = crate::meta::app_builder::exports::mk_decide(m, p.clone())?;
            let r = m.with_transparency(
                lean_types::init::meta_types::TransparencyMode::Default,
                |m| m.whnf(d.clone()),
            )?;
            if crate::data::vocab::expr::is_const_of(&r, N_TRUE_BOOL.get()) {
                let tru = Expr::r#const(N_TRUE_BOOL.get().clone(), lean_types::List::nil());
                let rfl = crate::meta::app_builder::exports::mk_eq_refl(m, tru)?;
                let f = Expr::r#const(N_OF_DECIDE_EQ_TRUE.get().clone(), lean_types::List::nil());
                let arg = crate::data::vocab::expr::app_arg_bang(&d);
                return Ok(Some(crate::data::vocab::expr::mk_app3(f, p, arg, rfl)));
            }
        }
    }
    for decl in calls::lctx_decls(m.lctx()).iter().rev() {
        if crate::data::vocab::local_context::index(decl) >= *num_indices
            || crate::data::vocab::local_context::is_aux_decl(decl)
        {
            continue;
        }
        let ty = decl.type_().clone();
        if m.is_def_eq(prop.clone(), ty.clone())? {
            return Ok(Some(Expr::fvar(decl.fvar_id().clone())));
        }
        if let Some(arg) = crate::data::util::recognizers::not_not_q(&prop)
            .get()
            .cloned()
        {
            if m.is_def_eq(arg.clone(), ty)? {
                let f = Expr::r#const(N_NOT_NOT_INTRO.get().clone(), lean_types::List::nil());
                return Ok(Some(crate::data::vocab::expr::mk_app2(
                    f,
                    arg,
                    Expr::fvar(decl.fvar_id().clone()),
                )));
            }
        }
    }
    Ok(None)
}

/// `mkDischarge? useDecide`: `discharge?` over the hypotheses there now (`numIndices` of the
/// current local context), as a `Simp.Discharge` closure.
pub fn mk_discharge_q(m: &mut MetaM<'_>, use_decide: bool) -> MetaResult<lean_obj::Obj> {
    use lean_obj::Value as _;
    let num_indices = crate::data::vocab::local_context::num_indices(m.lctx().clone());
    let num_indices = lean_obj::Shared::new(num_indices);
    Ok(
        lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaSimpFamily>(
            1,
            move |s, mut args| {
                let prop = Expr::from_obj(args.pop().expect("one argument"));
                let r = discharge(
                    s.inner_mut().inner_mut(),
                    num_indices.get(),
                    use_decide,
                    prop,
                )
                .map_err(|e| e.into_obj())?;
                Ok(match r {
                    Some(e) => lean_types::Option::some(e),
                    None => lean_types::Option::none(),
                }
                .into_obj())
            },
        )
        .into_obj(),
    )
}

pub mod exports {
    /// `getSimprocs numIndices useDecide` (private, at `MetaM`).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.getSimprocs",
        boxed,
        red_arg(x0, x1, void),
        red_arg_boxed
    )]
    pub fn get_simprocs(
        _m: &mut lean_types::monad::MetaM<'_>,
        num_indices: lean_obj::Nat,
        use_decide: bool,
    ) -> Result<
        lean_obj::LArray<lean_types::lean::meta::tactic::simp::types::Simprocs>,
        lean_types::lean::exception::Exception,
    > {
        Ok(super::get_simprocs(&num_indices, use_decide))
    }

    use super::*;

    fn exception_vec(s: &lean_types::lean_std::data::hash_set::basic::HashSet<Expr>) -> Vec<Expr> {
        use slean_rt::containers::HashSetExt;
        let mut ex = Vec::new();
        s.fold((), |(), x: &Expr| ex.push(x.clone()));
        ex
    }

    fn opt(e: Option<Expr>) -> lean_types::Option<Expr> {
        match e {
            Some(x) => lean_types::Option::some(x),
            None => lean_types::Option::none(),
        }
    }

    type StRef<T> = lean_types::init::system::st::Ref<lean_obj::Obj, T>;

    /// `x` at the `MetaM` whose contexts and state references a compiled caller passed raw (the
    /// trailing arguments of `FindM`, whose monad the glue does not name).
    fn with_meta_refs<R>(
        meta_ctx: &lean_types::lean::meta::basic::Context,
        meta_st: &StRef<lean_types::lean::meta::basic::State>,
        core_ctx: &lean_types::lean::core_m::Context,
        core_st: &StRef<lean_types::lean::core_m::State>,
        x: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R {
        use lean_obj::monad::{Io, Layer, LeanRef, MonadHandle as _};
        let core_ref = LeanRef::new(core_st.as_obj().clone()).expect("Core's state reference");
        let meta_ref = LeanRef::new(meta_st.as_obj().clone()).expect("Meta's state reference");
        Layer::with_state_ref(core_ctx, &core_ref, Io::new(), |c| {
            Layer::with_state_ref(meta_ctx, &meta_ref, c.reborrow(), x)
        })
    }

    /// `FindSplitImpl.visit e` (`OptionT FindM Expr`): the candidate (or `none`) with the visited
    /// `PtrSet` after the search.
    #[lean_obj::lean_export("Lean.Meta.FindSplitImpl.visit", io, boxed)]
    pub fn visit(
        e: Expr,
        ctx: &lean_types::lean::meta::tactic::split_if::Context,
        visited: lean_obj::Obj,
        meta_ctx: &lean_types::lean::meta::basic::Context,
        meta_st: &StRef<lean_types::lean::meta::basic::State>,
        core_ctx: &lean_types::lean::core_m::Context,
        core_st: &StRef<lean_types::lean::core_m::State>,
    ) -> MetaResult<lean_types::Prod<lean_types::Option<Expr>, lean_obj::Obj>> {
        use lean_types::lean::meta::tactic::split_if::ContextApi as _;
        crate::tactic::init_ports();
        let ex = exception_vec(ctx.exception_set());
        let fctx = super::FindCtx {
            exception_set: &ex,
            kind: SplitKind::from_u8(ctx.kind() as u8),
        };
        let mut v = super::LeanPtrSet(visited);
        let r = with_meta_refs(meta_ctx, meta_st, core_ctx, core_st, |m| {
            super::visit(m, &fctx, &mut v, &e)
        })?;
        Ok(lean_types::Prod::new(opt(r), v.0))
    }

    /// `FindSplitImpl.checkVisited e` (`OptionT FindM Unit`): `none` when `e` was visited, else
    /// `some ()` with `e` added.
    #[lean_obj::lean_export(
        "Lean.Meta.FindSplitImpl.checkVisited",
        io,
        boxed,
        red_arg(x0, x2, void),
        red_arg_boxed
    )]
    pub fn check_visited(
        e: Expr,
        _ctx: &lean_types::lean::meta::tactic::split_if::Context,
        visited: lean_obj::Obj,
        _meta_ctx: &lean_types::lean::meta::basic::Context,
        _meta_st: &StRef<lean_types::lean::meta::basic::State>,
        _core_ctx: &lean_types::lean::core_m::Context,
        _core_st: &StRef<lean_types::lean::core_m::State>,
    ) -> MetaResult<lean_types::Prod<lean_types::Option<lean_obj::Obj>, lean_obj::Obj>> {
        use super::Visited as _;
        let mut v = super::LeanPtrSet(visited);
        let r = if v.check_visited(&e) {
            lean_types::Option::<lean_obj::Obj>::some(lean_obj::Obj::boxed(0))
        } else {
            lean_types::Option::<lean_obj::Obj>::none()
        };
        Ok(lean_types::Prod::new(r, v.0))
    }

    /// `FindSplitImpl.isCandidate? env ctx e` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.FindSplitImpl.isCandidate?",
        boxed
    )]
    pub fn is_candidate_q(
        env: lean_types::lean::environment::LeanEnvironment,
        ctx: &lean_types::lean::meta::tactic::split_if::Context,
        e: Expr,
    ) -> lean_types::Option<Expr> {
        use lean_types::lean::meta::tactic::split_if::ContextApi as _;
        crate::tactic::init_ports();
        let ex = exception_vec(ctx.exception_set());
        let fctx = super::FindCtx {
            exception_set: &ex,
            kind: SplitKind::from_u8(ctx.kind() as u8),
        };
        opt(super::is_candidate(&env, &fctx, &e))
    }

    /// `findSplit?.find? kind exceptionSet e` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.findSplit?.find?", boxed, repr(x0 = u8))]
    pub fn find_split_find_q(
        m: &mut MetaM<'_>,
        kind: lean_types::lean::meta::tactic::split_if::SplitKind,
        exception_set: lean_types::lean_std::data::hash_set::basic::HashSet<Expr>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        let ex = exception_vec(&exception_set);
        Ok(opt(super::find_split_find(
            m,
            &e,
            SplitKind::from_u8(kind as u8),
            &ex,
        )?))
    }

    /// `findSplit?.go kind exceptionSet e` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.findSplit?.go", boxed, repr(x0 = u8))]
    pub fn find_split_go(
        m: &mut MetaM<'_>,
        kind: lean_types::lean::meta::tactic::split_if::SplitKind,
        exception_set: lean_types::lean_std::data::hash_set::basic::HashSet<Expr>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        let ex = exception_vec(&exception_set);
        Ok(opt(super::find_split_go(
            m,
            &e,
            SplitKind::from_u8(kind as u8),
            &ex,
        )?))
    }

    /// `findIfToSplit? e` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.findIfToSplit?", boxed)]
    pub fn find_if_to_split_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
        crate::tactic::init_ports();
        Ok(match super::find_if_to_split(m, e)? {
            Some((c, d)) => lean_types::Option::some(lean_types::Prod::new(c, d)),
            None => lean_types::Option::none(),
        })
    }

    /// `SplitIf.getBinderName e` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.getBinderName", boxed, red_arg(x0 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn get_binder_name(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Name> {
        crate::tactic::init_ports();
        super::get_binder_name(m, e)
    }

    /// `getSimpContext'` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.getSimpContext'", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn get_simp_context_prime(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
        crate::tactic::init_ports();
        super::get_simp_context_prime(m)
    }

    /// `getNumIndices mvarId` (private; tactic-meta).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.getNumIndices", boxed)]
    pub fn get_num_indices(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<lean_obj::Nat> {
        super::get_num_indices(m, &mvar_id)
    }

    /// `backward.split : Option Bool` (`defValue := true`).
    #[lean_obj::lean_export("Lean.Meta.backward.split", module = "Lean.Meta.Tactic.SplitIf")]
    pub fn backward_split() -> lean_types::lean::data::options::Option<lean_types::Boxed<bool>> {
        use lean_types::lean::data::options::OptionApi as _;
        lean_types::lean::data::options::Option::mk(
            super::dotted(&["backward", "split"]),
            lean_types::Boxed::new(true),
        )
    }
    use lean_obj::Value;

    #[lean_obj::lean_export("Lean.Meta.SplitKind.considerIte", boxed, repr(x0 = u8))]
    pub fn split_kind_consider_ite(k: lean_types::lean::meta::tactic::split_if::SplitKind) -> bool {
        SplitKind::from_u8(k as u8).consider_ite()
    }

    #[lean_obj::lean_export("Lean.Meta.SplitKind.considerMatch", boxed, repr(x0 = u8))]
    pub fn split_kind_consider_match(
        k: lean_types::lean::meta::tactic::split_if::SplitKind,
    ) -> bool {
        SplitKind::from_u8(k as u8).consider_match()
    }

    #[lean_obj::lean_export("Lean.Meta.SplitIf.getSimpContext", boxed)]
    pub fn get_simp_context(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
        crate::tactic::init_ports();
        super::get_simp_context(m)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.reduceIte'",
        boxed
    )]
    pub fn reduce_ite_prime(
        s: &mut lean_types::monad::MetaSimpM<'_>,
        num_indices: &lean_obj::Nat,
        use_decide: bool,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
        crate::tactic::init_ports();
        super::reduce_ite_prime(s, num_indices, use_decide, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.reduceDIte'",
        boxed
    )]
    pub fn reduce_d_ite_prime(
        s: &mut lean_types::monad::MetaSimpM<'_>,
        num_indices: &lean_obj::Nat,
        use_decide: bool,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
        crate::tactic::init_ports();
        super::reduce_d_ite_prime(s, num_indices, use_decide, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.discharge?",
        boxed
    )]
    pub fn discharge_q(
        s: &mut lean_types::monad::MetaSimpM<'_>,
        num_indices: &lean_obj::Nat,
        use_decide: bool,
        prop: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        super::discharge(s.inner_mut().inner_mut(), num_indices, use_decide, prop).map(
            |r| match r {
                Some(e) => lean_types::Option::some(e),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.SplitIf.mkDischarge?", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn mk_discharge_q(m: &mut MetaM<'_>, use_decide: bool) -> MetaResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        super::mk_discharge_q(m, use_decide)
    }

    #[lean_obj::lean_export("Lean.Meta.findSplit?", boxed, repr(x1 = u8))]
    pub fn find_split_q(
        m: &mut MetaM<'_>,
        e: Expr,
        kind: lean_types::lean::meta::tactic::split_if::SplitKind,
        exception_set: lean_types::lean_std::data::hash_set::basic::HashSet<Expr>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        use slean_rt::containers::HashSetExt;
        let mut ex = Vec::new();
        exception_set.fold((), |(), x: &Expr| ex.push(x.clone()));
        Ok(
            match super::find_split(m, e, SplitKind::from_u8(kind as u8), &ex)? {
                Some(x) => lean_types::Option::some(x),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.SplitIf.splitIfAt?", boxed)]
    pub fn split_if_at_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        h_name: lean_types::Option<Name>,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<ByCasesSubgoal, ByCasesSubgoal>>> {
        crate::tactic::init_ports();
        Ok(
            match super::split_if_at(m, &mvar_id, e, h_name.get().cloned())? {
                Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.simpIfTarget", boxed)]
    pub fn simp_if_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        use_decide: bool,
        use_new: bool,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::simp_if_target(m, &mvar_id, use_decide, use_new)
    }

    #[lean_obj::lean_export("Lean.Meta.simpIfLocalDecl", boxed)]
    pub fn simp_if_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        use_new: bool,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::simp_if_local_decl(m, &mvar_id, &fvar_id, use_new)
    }

    #[lean_obj::lean_export("Lean.Meta.splitIfTarget?", boxed)]
    pub fn split_if_target_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h_name: lean_types::Option<Name>,
        use_new: bool,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<ByCasesSubgoal, ByCasesSubgoal>>> {
        crate::tactic::init_ports();
        Ok(
            match super::split_if_target(m, &mvar_id, h_name.get().cloned(), use_new)? {
                Some((a, b)) => lean_types::Option::some(lean_types::Prod::new(a, b)),
                None => lean_types::Option::none(),
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.splitIfLocalDecl?", boxed)]
    pub fn split_if_local_decl_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        h_name: lean_types::Option<Name>,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<MVarId, MVarId>>> {
        crate::tactic::init_ports();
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

/// `let_expr f@c a₁ … aₙ ← e`: `e` (through `instantiateMVarsIfMVarApp`) an application of the
/// constant `c` to `n` arguments: the constant's levels and the arguments.
fn let_expr_const(
    m: &mut MetaM<'_>,
    e: &Expr,
    c: &str,
    n: usize,
) -> Option<(lean_types::List<lean_types::lean::level::Level>, Vec<Expr>)> {
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(m, e);
    let f = crate::data::vocab::expr::get_app_fn(&e);
    let lean_types::lean::expr::ExprView::Const { decl_name, us } = f.view() else {
        return None;
    };
    if !calls::name_beq(decl_name, &crate::core::rt::names::name(&[c])) {
        return None;
    }
    let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
        .iter()
        .cloned()
        .collect();
    (args.len() == n).then(|| (us.clone(), args))
}

fn cnst(n: &[&str], us: &lean_types::List<lean_types::lean::level::Level>) -> Expr {
    Expr::r#const(crate::core::rt::names::name(n), us.clone())
}

fn app_n(f: Expr, args: &[&Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, (*a).clone()))
}

fn mk_not(c: &Expr) -> Expr {
    Expr::app(cnst(&["Not"], &lean_types::List::nil()), c.clone())
}

fn simp_done(expr: Expr, proof: Option<Expr>) -> lean_types::lean::meta::tactic::simp::types::Step {
    use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi as _, Step};
    Step::done(SimpResult::mk(
        expr,
        lean_types::Option::from_option(proof),
        true,
    ))
}

/// `reduceIte' numIndices useDecideBool` (private simproc): an `ite` whose condition (or its
/// negation) `discharge?` proves reduces to its branch; otherwise the condition simplified, its
/// `Decidable` instance synthesized again (`ite_cond_congr`), or the term left done.
pub fn reduce_ite_prime(
    sm: &mut lean_types::monad::MetaSimpM<'_>,
    num_indices: &lean_obj::Nat,
    use_decide: bool,
    e: Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
    use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, Step};
    let m = sm.inner_mut().inner_mut();
    let Some((us, a)) = let_expr_const(m, &e, "ite", 5) else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    let (alpha, c, i, tb, eb) = (&a[0], &a[1], &a[2], &a[3], &a[4]);
    if let Some(h) = discharge(m, num_indices, use_decide, c.clone())? {
        let h = app_n(cnst(&["ite_eq_left"], &us), &[c, i, &h, alpha, tb, eb]);
        return Ok(simp_done(tb.clone(), Some(h)));
    }
    if let Some(h) = discharge(m, num_indices, use_decide, mk_not(c))? {
        let h = app_n(cnst(&["ite_eq_right"], &us), &[c, i, &h, alpha, tb, eb]);
        return Ok(simp_done(eb.clone(), Some(h)));
    }
    // `split` may have selected an `if-then-else` nested in `c`.
    let r = crate::simp::types::simp(sm, c.clone())?;
    let m = sm.inner_mut().inner_mut();
    if calls::expr_eqv(r.expr(), c) {
        return Ok(simp_done(e, None));
    }
    let c2 = r.expr().clone();
    let dec = Expr::app(cnst(&["Decidable"], &lean_types::List::nil()), c2.clone());
    let crate::meta::basic::LOption::Some(i2) =
        crate::meta::synth_instance::try_synth_instance(m, dec, None)?
    else {
        return Ok(simp_done(e, None));
    };
    let proof = crate::simp::types::result_get_proof(m, &r)?;
    let h = app_n(
        cnst(&["ite_cond_congr"], &us),
        &[alpha, c, &c2, i, &i2, tb, eb, &proof],
    );
    let e2 = app_n(cnst(&["ite"], &us), &[alpha, &c2, &i2, tb, eb]);
    Ok(simp_done(e2, Some(h)))
}

/// `reduceDIte' numIndices useDecideBool` (private simproc): `reduceIte'` for `dite`, the branch
/// applied to the proof; with a simplified condition, both branches rewrapped over it
/// (`Eq.mpr_prop`/`Eq.mpr_not`, `dite_cond_congr`).
pub fn reduce_d_ite_prime(
    sm: &mut lean_types::monad::MetaSimpM<'_>,
    num_indices: &lean_obj::Nat,
    use_decide: bool,
    e: Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
    use lean_types::lean::meta::tactic::simp::types::{ResultApi as _, Step};
    let m = sm.inner_mut().inner_mut();
    let Some((us, a)) = let_expr_const(m, &e, "dite", 5) else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    let (alpha, c, i, tb, eb) = (&a[0], &a[1], &a[2], &a[3], &a[4]);
    if let Some(h) = discharge(m, num_indices, use_decide, c.clone())? {
        let e2 = crate::data::vocab::expr2::head_beta(Expr::app(tb.clone(), h.clone()));
        let h = app_n(cnst(&["dite_eq_left"], &us), &[c, i, &h, alpha, tb, eb]);
        return Ok(simp_done(e2, Some(h)));
    }
    if let Some(h) = discharge(m, num_indices, use_decide, mk_not(c))? {
        let e2 = crate::data::vocab::expr2::head_beta(Expr::app(eb.clone(), h.clone()));
        let h = app_n(cnst(&["dite_eq_right"], &us), &[c, i, &h, alpha, tb, eb]);
        return Ok(simp_done(e2, Some(h)));
    }
    // `split` may have selected an `if-then-else` nested in `c`.
    let r = crate::simp::types::simp(sm, c.clone())?;
    let m = sm.inner_mut().inner_mut();
    if calls::expr_eqv(r.expr(), c) {
        return Ok(simp_done(e, None));
    }
    let c2 = r.expr().clone();
    let h = crate::simp::types::result_get_proof(m, &r)?;
    let dec = Expr::app(cnst(&["Decidable"], &lean_types::List::nil()), c2.clone());
    let crate::meta::basic::LOption::Some(i2) =
        crate::meta::synth_instance::try_synth_instance(m, dec, None)?
    else {
        return Ok(simp_done(e, None));
    };
    let none = lean_types::List::nil();
    let bvar0 = Expr::bvar(lean_obj::Nat::small(0));
    let tb2 = crate::data::vocab::expr2::head_beta(Expr::app(
        tb.clone(),
        app_n(cnst(&["Eq", "mpr_prop"], &none), &[c, &c2, &h, &bvar0]),
    ));
    let tb2 = Expr::lam(
        get_binder_name(m, tb)?,
        c2.clone(),
        tb2,
        lean_types::lean::expr::BinderInfo::Default,
    );
    let eb2 = crate::data::vocab::expr2::head_beta(Expr::app(
        eb.clone(),
        app_n(cnst(&["Eq", "mpr_not"], &none), &[c, &c2, &h, &bvar0]),
    ));
    let eb2 = Expr::lam(
        get_binder_name(m, eb)?,
        mk_not(&c2),
        eb2,
        lean_types::lean::expr::BinderInfo::Default,
    );
    let e2 = app_n(cnst(&["dite"], &us), &[alpha, &c2, &i2, &tb2, &eb2]);
    let h = app_n(
        cnst(&["dite_cond_congr"], &us),
        &[alpha, c, &c2, i, &i2, tb, eb, &h],
    );
    Ok(simp_done(e2, Some(h)))
}

mod simproc_paps {
    lean_obj::import! {
        /// `reduceIte' numIndices useDecide : Simproc` (compiled; boxed `useDecide`).
        pub pap fn reduce_ite_prime(num_indices: lean_obj::Nat, use_decide: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___boxed" / 11;
        /// `reduceDIte' numIndices useDecide : Simproc`.
        pub pap fn reduce_d_ite_prime(num_indices: lean_obj::Nat, use_decide: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___boxed" / 11;
    }
}

/// `getSimprocs numIndices useDecide` (private): one simproc set with `reduceIte'` and
/// `reduceDIte'` as pre-procedures on `ite`/`dite` applications.
pub fn get_simprocs(
    num_indices: &lean_obj::Nat,
    use_decide: bool,
) -> LArray<lean_types::lean::meta::tactic::simp::types::Simprocs> {
    use lean_obj::Value as _;
    use lean_types::init::core::{Sum, SumApi as _};
    use lean_types::lean::meta::discr_tree::types::{Key, KeyApi as _};
    let keys = |head: &str| {
        let mut v = vec![Key::r#const(
            Name::str(Name::anonymous(), lean_obj::LString::new(head)),
            lean_obj::Nat::small(5),
        )];
        v.extend((0..5).map(|_| Key::star()));
        LArray::from_vec(v)
    };
    // `_private.Lean.Meta.Tactic.SplitIf.0.Lean.Meta.SplitIf.<base>`
    let private = |base: &str| {
        let m = crate::core::rt::names::name(&["_private", "Lean", "Meta", "Tactic", "SplitIf"]);
        ["Lean", "Meta", "SplitIf", base]
            .iter()
            .fold(Name::num(m, lean_obj::Nat::small(0)), |p, s| {
                Name::str(p, lean_obj::LString::new(s))
            })
    };
    let flag = lean_obj::Obj::boxed(use_decide as usize);
    let s = crate::simp::simproc::simprocs_empty();
    let ite = simproc_paps::reduce_ite_prime(num_indices.clone(), flag.clone());
    let s = crate::simp::simproc::simprocs_add_core(
        s,
        keys("ite"),
        private("reduceIte'"),
        false,
        Sum::inl(ite.into_obj()),
    );
    let dite = simproc_paps::reduce_d_ite_prime(num_indices.clone(), flag);
    let s = crate::simp::simproc::simprocs_add_core(
        s,
        keys("dite"),
        private("reduceDIte'"),
        false,
        Sum::inl(dite.into_obj()),
    );
    LArray::from_vec(vec![s])
}
