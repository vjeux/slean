//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Util.lean` (Copyright Microsoft
//! Corporation, Apache 2.0), part one: the goal transformations grind's preprocessing applies,
//! the `MatchCond`/`ite`/binary-operator recognizers, `eraseIrrelevantMData`,
//! `replacePreMatchCond` and the `reducePreMatchCond` dsimproc, and (tactic-meta track)
//! `instantiateGoalMVars` and `abstractMVars`, and `addPreMatchCondSimproc`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::grind::handles::Res;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::sym_m::entry_unfold_reducible as sym_unfold_reducible;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::PersistentArrayExt;

name! {
    GRIND = "grind",
    GRIND_BY_CONTRA = "grind.by_contra",
    GRIND_CLEAR_AUX_DECLS = "grind.clear_aux_decls",
    FALSE = "False",
    BY_CONTRADICTION = "Classical.byContradiction",
    MATCH_COND = "Lean.Grind.MatchCond",
    PRE_MATCH_COND = "Lean.Grind.PreMatchCond",
    ITE = "ite",
    DITE = "dite",
}

fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

fn new_mvar_id(e: &Expr) -> MVarId {
    let ExprView::Mvar { mvar_id } = e.view() else {
        unreachable!("a fresh metavariable");
    };
    mvar_id.clone()
}

fn assign(m: &mut MetaM<'_>, id: &MVarId, val: Expr) {
    let id = id.clone();
    m.modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, id, val));
}

/// `mvarId.ensureNoMVar`: the tactic error "goal contains metavariables" when the target has some.
#[lean_obj::lean_export("Lean.MVarId.ensureNoMVar", boxed)]
pub fn mvar_id_ensure_no_mvar(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<()> {
    let ty = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
    let ty = m.instantiate_mvars(ty);
    if ty.has_expr_mvar() {
        crate::meta::tactic_util::exports::throw_tactic_ex(
            m,
            GRIND.get().clone(),
            mvar_id,
            LOption::some(m!("goal contains metavariables")),
        )?;
    }
    Ok(())
}

/// `mvarId.transformTarget f` with a Rust `f`.
fn transform_target_with(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    f: impl FnOnce(&mut MetaM<'_>, Expr) -> Res<Expr>,
) -> Res<MVarId> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            GRIND.get().clone(),
        )?;
        let tag = crate::meta::tactic_util::exports::get_tag(m, mvar_id.clone())?;
        let ty = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
        let ty_new = f(m, ty)?;
        let mvar_new =
            crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(m, ty_new, tag)?;
        assign(m, &mvar_id, mvar_new.clone());
        Ok(new_mvar_id(&mvar_new))
    })
}

/// `mvarId.transformTarget f`.
#[lean_obj::lean_export("Lean.MVarId.transformTarget", boxed)]
pub fn mvar_id_transform_target(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    f: lean_obj::Obj,
) -> Res<MVarId> {
    transform_target_with(m, mvar_id, |m, ty| {
        Closure::cast_ref(&f)
            .call(m, vec![ty.into_obj()])
            .map(Expr::from_obj)
            .map_err(Exception::from_obj)
    })
}

/// `mvarId.unfoldReducible`.
#[lean_obj::lean_export("Lean.MVarId.unfoldReducible", boxed)]
pub fn mvar_id_unfold_reducible(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    transform_target_with(m, mvar_id, sym_unfold_reducible)
}

/// `mvarId.betaReduce`.
#[lean_obj::lean_export("Lean.MVarId.betaReduce", boxed)]
pub fn mvar_id_beta_reduce(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    transform_target_with(m, mvar_id, |m, ty| {
        crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)
    })
}

/// `mvarId.byContra?`: the goal `¬target → False` by `Classical.byContradiction`, unless the
/// target is `False`.
#[lean_obj::lean_export("Lean.MVarId.byContra?", boxed)]
pub fn mvar_id_by_contra_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<LOption<MVarId>> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            GRIND_BY_CONTRA.get().clone(),
        )?;
        let target = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
        if crate::data::vocab::expr2::is_false(target.clone()) {
            return Ok(LOption::none());
        }
        let target_new = crate::env::core_m_ops::mk_arrow(
            m.inner_mut(),
            crate::data::vocab::expr3::mk_not(target.clone()),
            konst(FALSE.get()),
        )?;
        let tag = crate::meta::tactic_util::exports::get_tag(m, mvar_id.clone())?;
        let mvar_new = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
            m, target_new, tag,
        )?;
        let val = Expr::app(
            Expr::app(konst(BY_CONTRADICTION.get()), target),
            mvar_new.clone(),
        );
        assign(m, &mvar_id, val);
        Ok(LOption::some(new_mvar_id(&mvar_new)))
    })
}

/// `mvarId.clearImplDetails`: the implementation-detail hypotheses cleared (an auxiliary
/// declaration the goal still mentions is an error).
#[lean_obj::lean_export("Lean.MVarId.clearImplDetails", boxed)]
pub fn mvar_id_clear_impl_details(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        crate::meta::tactic_util::exports::check_not_assigned(m, mvar_id.clone(), GRIND_CLEAR_AUX_DECLS.get().clone())?;
        let lctx = m.lctx().clone();
        let mut to_clear: Vec<FVarId> = Vec::new();
        let decls = lctx.decls().clone();
        decls.foldl((), |(), d| {
            if let Some(d) = d.get()
                && crate::data::vocab::local_context::is_implementation_detail(d)
            {
                to_clear.push(crate::data::vocab::local_context::fvar_id(d));
            }
        });
        if to_clear.is_empty() {
            return Ok(mvar_id);
        }
        // `toClear := fvarId :: toClear` builds the list in reverse order.
        to_clear.reverse();
        let mut mvar_id = mvar_id;
        for fvar_id in to_clear {
            match crate::meta::meta_tactic::clear::exports::clear(m, mvar_id.clone(), fvar_id.clone()) {
                Ok(id) => mvar_id = id,
                // `try … catch` (`Core.tryCatch`) rethrows interrupts and runtime exceptions.
                Err(ex) if crate::env::exception::is_interrupt(&ex) || crate::env::core_m::is_runtime(ex.clone()) => return Err(ex),
                Err(_) => {
                    let decl = m.get_fvar_decl(&fvar_id)?;
                    if crate::data::vocab::local_context::is_aux_decl(&decl) {
                        let user_name = crate::data::vocab::local_context::user_name(&decl);
                        let msg = m!(
                            "the goal mentions the declaration `",
                            user_name.clone(),
                            "`, which is being defined. To avoid circular reasoning, try rewriting the goal to eliminate `",
                            user_name,
                            "` before using `grind`."
                        );
                        crate::meta::tactic_util::exports::throw_tactic_ex(m, GRIND.get().clone(), mvar_id.clone(), LOption::some(msg))?;
                    }
                }
            }
        }
        Ok(mvar_id)
    })
}

/// `foldProjs e` (`Sym.foldProjs`).
#[lean_obj::lean_export("Lean.Meta.Grind.foldProjs", boxed)]
pub fn fold_projs(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    crate::sym::sym_m::entry_fold_projs(m, e)
}

/// `e.isAppOfArity n k`.
fn is_app_of_arity(e: &Expr, n: &Name, k: usize) -> bool {
    let mut args = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        args += 1;
        f = r#fn;
    }
    args == k && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `e.isAppOf n && e.getAppNumArgs >= k`.
fn is_app_of_at_least(e: &Expr, n: &Name, k: usize) -> bool {
    let mut args = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        args += 1;
        f = r#fn;
    }
    args >= k && matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `markAsMatchCond e`.
#[lean_obj::lean_export("Lean.Meta.Grind.markAsMatchCond")]
pub fn mark_as_match_cond(e: Expr) -> Expr {
    Expr::app(konst(MATCH_COND.get()), e)
}

/// `isMatchCond e`.
#[lean_obj::lean_export("Lean.Meta.Grind.isMatchCond", boxed)]
pub fn is_match_cond(e: &Expr) -> bool {
    is_app_of_arity(e, MATCH_COND.get(), 1)
}

/// `markAsPreMatchCond e`.
#[lean_obj::lean_export("Lean.Meta.Grind.markAsPreMatchCond")]
pub fn mark_as_pre_match_cond(e: Expr) -> Expr {
    Expr::app(konst(PRE_MATCH_COND.get()), e)
}

/// `isPreMatchCond e`.
#[lean_obj::lean_export("Lean.Meta.Grind.isPreMatchCond", boxed)]
pub fn is_pre_match_cond(e: &Expr) -> bool {
    is_app_of_arity(e, PRE_MATCH_COND.get(), 1)
}

/// `isIte e`.
#[lean_obj::lean_export("Lean.Meta.Grind.isIte", boxed)]
pub fn is_ite(e: &Expr) -> bool {
    is_app_of_at_least(e, ITE.get(), 5)
}

/// `isDIte e`.
#[lean_obj::lean_export("Lean.Meta.Grind.isDIte", boxed)]
pub fn is_dite(e: &Expr) -> bool {
    is_app_of_at_least(e, DITE.get(), 5)
}

/// `getBinOp e`: `f` of `f a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.getBinOp", boxed)]
pub fn get_bin_op(e: &Expr) -> LOption<Expr> {
    let ExprView::App { r#fn: f, .. } = e.view() else {
        return LOption::none();
    };
    let ExprView::App { r#fn: op, .. } = f.view() else {
        return LOption::none();
    };
    LOption::some(op.clone())
}

#[allow(dead_code)]
fn _uses(_: Nat) {}

/// `(e.find? p).isSome`: whether a subterm of `e` satisfies `p`, shared subterms visited once.
pub(crate) fn find_any(e: &Expr, p: impl Fn(&Expr) -> bool) -> bool {
    use lean_types::lean::expr::ExprView;
    let mut visited = slean_leanobj::fx::FxHashSet::default();
    let mut stack = vec![e.clone()];
    while let Some(x) = stack.pop() {
        if !visited.insert(x.obj().addr()) {
            continue;
        }
        if p(&x) {
            return true;
        }
        match x.view() {
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::App { r#fn, arg } => {
                stack.push(r#fn.clone());
                stack.push(arg.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(binder_type.clone());
                stack.push(body.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(r#type.clone());
                stack.push(value.clone());
                stack.push(body.clone());
            }
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

/// `eraseIrrelevantMData e`: the `mdata` nodes erased outside `let` and `λ` (whose bodies keep
/// theirs), by `Core.transform`.
pub fn erase_irrelevant_mdata(m: &mut lean_types::monad::CoreM<'_>, e: Expr) -> Res<Expr> {
    use crate::meta::transform::{Step, core_transform};
    use lean_types::lean::expr::ExprView;
    if !find_any(&e, |x| {
        matches!(x.view(), lean_types::lean::expr::ExprView::Mdata { .. })
    }) {
        return Ok(e);
    }
    let mut pre = |_: &mut lean_types::monad::CoreM<'_>, e: &Expr| -> Res<Step> {
        Ok(match e.view() {
            ExprView::LetE { .. } | ExprView::Lam { .. } => Step::Done(e.clone()),
            ExprView::Mdata { expr, .. } => Step::Visit(expr.clone()),
            _ => Step::Continue(Some(e.clone())),
        })
    };
    let mut post =
        |_: &mut lean_types::monad::CoreM<'_>, e: &Expr| -> Res<Step> { Ok(Step::Done(e.clone())) };
    core_transform(m, &e, &mut pre, &mut post)
}

/// `eraseIrrelevantMData`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.eraseIrrelevantMData", boxed)]
pub fn entry_erase_irrelevant_mdata(m: &mut lean_types::monad::CoreM<'_>, e: Expr) -> Res<Expr> {
    erase_irrelevant_mdata(m, e)
}

/// `mvarId.eraseIrrelevantMData`: the goal's target with its irrelevant `mdata` erased (`have`
/// wraps the goal type in `noImplicitLambda` metadata, which would hide an implication or a
/// universal quantifier from `introNext`).
#[lean_obj::lean_export("Lean.MVarId.eraseIrrelevantMData", boxed)]
pub fn mvar_id_erase_irrelevant_mdata(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    transform_target_with(m, mvar_id, |m, ty| {
        erase_irrelevant_mdata(m.inner_mut(), ty)
    })
}

/// `reducePreMatchCond` (the dsimproc on `Grind.PreMatchCond _`): the term is left as is.
pub fn reduce_pre_match_cond(
    m: &mut lean_types::monad::MetaSimpM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::transform::TransformStep> {
    use lean_types::lean::meta::transform::{TransformStep, TransformStepApi};
    let meta = m.inner_mut().inner_mut();
    let d = crate::meta::offset::instantiate_mvars_if_mvar_app(meta, &e);
    if crate::meta::expr_match::safe::app_args(&d, PRE_MATCH_COND.get(), 1).is_none() {
        return Ok(TransformStep::r#continue(lean_types::Option::none()));
    }
    Ok(TransformStep::done(e))
}

/// `replacePreMatchCond e`: every `Grind.PreMatchCond p` turned into `Grind.MatchCond p` (by
/// `Core.transform`), with the hint that the result is equal.
pub fn replace_pre_match_cond(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::tactic::simp::types::Result> {
    use crate::meta::transform::{Step, core_transform};
    use lean_types::lean::meta::tactic::simp::types::{Result as SResult, ResultApi};
    if !find_any(&e, is_pre_match_cond) {
        return Ok(SResult::mk(e, lean_types::Option::none(), true));
    }
    let mut pre = |_: &mut lean_types::monad::CoreM<'_>, x: &Expr| -> Res<Step> {
        Ok(
            match crate::meta::expr_match::safe::app_args(x, PRE_MATCH_COND.get(), 1) {
                Some(a) => Step::Continue(Some(mark_as_match_cond(a[0].clone()))),
                None => Step::Continue(Some(x.clone())),
            },
        )
    };
    let mut post =
        |_: &mut lean_types::monad::CoreM<'_>, x: &Expr| -> Res<Step> { Ok(Step::Done(x.clone())) };
    let e2 = core_transform(m.inner_mut(), &e, &mut pre, &mut post)?;
    let refl = crate::grind::meta_calls::mk_eq_refl(m, e2.clone())?;
    let eq = crate::grind::meta_calls::mk_eq(m, e, e2.clone())?;
    let h = crate::grind::meta_calls::mk_expected_prop_hint(refl, eq);
    Ok(SResult::mk(e2, lean_types::Option::some(h), true))
}

/// `reducePreMatchCond`'s C entry signature.
#[lean_obj::builtin_dsimproc(
    decl = "Lean.Meta.Grind.reducePreMatchCond",
    lean_src = "Lean/Meta/Tactic/Grind/Util.lean:163",
    keys = "c:Lean.Grind.PreMatchCond:1 *",
    sets = ""
)]
#[lean_obj::lean_export("Lean.Meta.Grind.reducePreMatchCond", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
pub fn entry_reduce_pre_match_cond(
    m: &mut lean_types::monad::MetaSimpM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::transform::TransformStep> {
    reduce_pre_match_cond(m, e)
}

/// `replacePreMatchCond`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.replacePreMatchCond", boxed)]
pub fn entry_replace_pre_match_cond(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::tactic::simp::types::Result> {
    replace_pre_match_cond(m, e)
}

/// `addPreMatchCondSimproc s`: `reducePreMatchCond` added as a pre simproc.
#[lean_obj::lean_export("Lean.Meta.Grind.addPreMatchCondSimproc", boxed)]
pub fn add_pre_match_cond_simproc(
    m: &mut lean_types::monad::CoreM<'_>,
    s: lean_types::lean::meta::tactic::simp::types::Simprocs,
) -> Res<lean_types::lean::meta::tactic::simp::types::Simprocs> {
    let n = ["Lean", "Meta", "Grind", "reducePreMatchCond"]
        .iter()
        .fold(lean_types::init::prelude::Name::anonymous(), |p, s| {
            lean_types::init::prelude::Name::str(p, lean_obj::LString::new(s))
        });
    crate::simp::simproc::simprocs_add(m, s, n, false)
}

/// `mvarId.instantiateGoalMVars` (tactic-meta track): the goal with the metavariables of its
/// target and hypotheses instantiated, as a fresh synthetic-opaque goal.
#[lean_obj::lean_export("Lean.MVarId.instantiateGoalMVars", boxed)]
pub fn mvar_id_instantiate_goal_mvars(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    crate::meta::tactic_util::exports::check_not_assigned(m, mvar_id.clone(), GRIND.get().clone())?;
    let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m, mvar_id.clone())?;
    let lctx = instantiate_lctx_mvars(m, decl.lctx())?;
    let ty = m.instantiate_mvars(decl.r#type().clone());
    let mvar_new = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        m,
        lctx,
        decl.local_instances().clone(),
        ty,
        lean_types::lean::metavar_context::MetavarKind::from_repr(2), // `.syntheticOpaque`
        decl.user_name().clone(),
        Nat::small(0),
    )?;
    assign(m, &mvar_id, mvar_new.clone());
    Ok(new_mvar_id(&mvar_new))
}

/// `mvarId.abstractMVars` (tactic-meta track): the goal with the metavariables of its target
/// abstracted as universally quantified variables.
#[lean_obj::lean_export("Lean.MVarId.abstractMVars", boxed)]
pub fn mvar_id_abstract_mvars(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    crate::meta::tactic_util::exports::check_not_assigned(m, mvar_id.clone(), GRIND.get().clone())?;
    let ty = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
    let ty = m.instantiate_mvars(ty);
    if !ty.has_expr_mvar() {
        return Ok(mvar_id);
    }
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let r = crate::meta::abstract_mvars::exports::abstract_mvars(m, ty, false)?;
        let ty_new = crate::meta::imports::lambda_telescope_imp(
            m,
            r.expr().clone(),
            true,
            false,
            true,
            false,
            None,
            false,
            |m, xs, body| {
                crate::meta::binding::exports::mk_forall_fvars(
                    m,
                    &lean_obj::LArray::from_vec(xs.to_vec()),
                    body,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1), // `.implicit`
                )
            },
        )?;
        let tag = crate::meta::tactic_util::exports::get_tag(m, mvar_id.clone())?;
        let mvar_new =
            crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(m, ty_new, tag)?;
        let val = r
            .mvars()
            .iter()
            .fold(mvar_new.clone(), |f, a| Expr::app(f, a.clone()));
        assign(m, &mvar_id, val);
        Ok(new_mvar_id(&mvar_new))
    })
}

/// `instantiateLCtxMVars lctx` (`Lean/MetavarContext.lean`) at `MetaM`: the local context rebuilt
/// declaration by declaration with its types and values instantiated (an auxiliary declaration
/// keeps its full name; one without is Lean's panic).
pub fn instantiate_lctx_mvars(
    m: &mut MetaM<'_>,
    lctx: &lean_types::lean::local_context::LocalContext,
) -> Res<lean_types::lean::local_context::LocalContext> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::local_context::{LocalContextApi, LocalDeclKind, LocalDeclView};
    use slean_rt::containers::tree_map::TreeMapExt;
    let aux = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        lean_types::lean::expr::FVarId,
        Name,
    >::from_obj(lctx.aux_decl_to_full_name().clone());
    let fvar_cmp = |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
        slean_rt::containers::name::quick_cmp(a.name(), b.name())
    };
    let mut out = crate::lean_globals::lean::local_context::INST_INHABITED_LOCAL_CONTEXT_DEFAULT
        .get()
        .clone();
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
    for d in decls.iter().filter_map(|d| d.get().cloned()) {
        match d.view() {
            LocalDeclView::Cdecl {
                fvar_id,
                user_name,
                r#type,
                bi,
                kind,
                ..
            } => {
                let ty = m.instantiate_mvars(r#type.clone());
                if kind as u8 == LocalDeclKind::AuxDecl as u8 {
                    let Some(full_name) = aux.get(fvar_cmp, fvar_id).cloned() else {
                        let user =
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                user_name.clone(),
                                true,
                            );
                        return crate::grind::handles::panic_m(&format!(
                            "PANIC at Lean.instantiateLCtxMVars Lean.MetavarContext:674:12: Invalid auxiliary declaration found in local context: {} does not have an associated full name.",
                            user.as_str()
                        ));
                    };
                    out = crate::data::vocab::local_context::mk_aux_decl(
                        out,
                        fvar_id.clone(),
                        user_name.clone(),
                        ty,
                        full_name,
                    );
                } else {
                    out = crate::data::vocab::local_context::mk_local_decl(
                        out,
                        fvar_id.clone(),
                        user_name.clone(),
                        ty,
                        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
                        lean_types::lean::local_context::LocalDeclKind::from_repr(kind as u8),
                    );
                }
            }
            LocalDeclView::Ldecl {
                fvar_id,
                user_name,
                r#type,
                value,
                nondep,
                kind,
                ..
            } => {
                let ty = m.instantiate_mvars(r#type.clone());
                let v = m.instantiate_mvars(value.clone());
                out = crate::data::vocab::local_context::mk_let_decl(
                    out,
                    fvar_id.clone(),
                    user_name.clone(),
                    ty,
                    v,
                    nondep,
                    lean_types::lean::local_context::LocalDeclKind::from_repr(kind as u8),
                );
            }
            _ => unreachable!(),
        }
    }
    Ok(out)
}
