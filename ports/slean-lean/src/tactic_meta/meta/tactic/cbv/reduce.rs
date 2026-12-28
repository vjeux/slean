//! `reduceRecMatcher?` on Lean's own objects, step by step as `src/Lean/Meta/WHNF.lean` (Lean v4.36.0) has it, for `cbv` alone (spec 027
//! FR47).
//!
//! `cbv` goes on with this answer without putting it into `Sym`'s table of shared terms first, and what it remembers of a term it finds by
//! the term's address. So which object a part of the answer is decides whether it closes a goal: the goal's own, or that of a definition
//! that was unfolded, though the two terms are equal. The engine has one term for both and can't tell. Everything else that `Sym` and `cbv`
//! ask of `Meta` goes through the table, so nobody else needs this, and `Meta`'s other reductions are the engine's ([`crate::meta::whnf`]).
//!
//! Types and `isDefEq` are asked of `Meta` as Lean's code asks them, but that doesn't move `Core`'s entry for a constant's last levels; and
//! below default transparency a closed term's kept `whnf` can be the engine's. Under `SLEAN_DEBUG=recheck` the engine is asked beside it.

use crate::core::rt::core_m::CoreOps as _;
use crate::core::rt::monad_env::{get_const_info, get_const_info_ctor, throw_unknown_constant};
use crate::core::rt::trace::trace;
use crate::core::rt::views::*;
use crate::data::vocab::declaration::{ci_name, get_first_index_idx, get_major_idx, level_params};
use crate::data::vocab::expr2::{beta_rev, head_beta};
use crate::data::vocab::expr3::annotation_q;
use crate::env::environment::{contains_name, find_non_thm};
use crate::m;
use crate::meta::basic::{MetaM, MetaOps as _, TransparencyMode as T, expr_array};
use crate::meta::basic_state::{record_unfold, record_unfold_axiom};
use crate::meta::form::MetaObjects;
use crate::meta::get_unfoldable_const::can_unfold_name_env;
use crate::meta::heads::kind_in_view;
use crate::meta::imports::{self as lean, MetaResult};
use crate::meta::{arena, dec_level, whnf as shared};
use crate::meta_match::match_::matcher_info;
use crate::sym::elab::pre_definition::structural::eqns::get_structural_rec_arg_pos_imp_q;
use lean_obj::closure::Closure;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, QuotKind, QuotVal, RecursorRuleApi as _, RecursorVal,
};
use lean_types::lean::environment::ConstantKind;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::LiteralView;
use lean_types::lean::meta::basic::ProjReductionKind;
use slean_base::number::Natural;
use slean_leanobj::form::Kept;
use slean_meta_arena::form::MetaForm as _;
use slean_meta_arena::matcher::Matched;
use slean_meta_arena::offset::{self, Computed};

names! {
    NAT_ZERO = "Nat.zero";
    SUNFOLD_MATCH = "sunfoldMatch";
    SUNFOLD_MATCH_ALT = "sunfoldMatchAlt";
    C_REDUCE_BIN_OP = "Meta.isDefEq.whnf.reduceBinOp";
    DITE = "dite";
    ACC_REC = "Acc.rec";
    WF_REC = "WellFounded.rec";
    C_WHNF = "Meta.whnf";
}

crate::const_exprs! {
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
}

/// `reduceRecMatcher? e`
pub(super) fn reduce_rec_matcher_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let before = arena::Before::of(m);
    let e = crate::meta::infer_type::consume_mdata(e);
    let r = match e.view() {
        ExprView::App { .. } => app_step(m, e, false)?,
        _ => None,
    };
    if let Some(before) = before {
        arena::recheck_rec_matcher(m, e, r.as_ref(), before);
    }
    Ok(r)
}

fn find(m: &MetaM<'_>, n: &Name) -> Option<ConstantInfo> {
    m.with_env_ref(|env| find_non_thm(env, n, false))
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn rev_args(e: &Expr) -> LArray<Expr> {
    let mut args = e.get_app_args();
    args.reverse();
    LArray::from_vec(args)
}

/// Whether it's a transparency at which `reduceMatcher?` unfolds more than usual to find a constructor.
fn below_default(m: &MetaM<'_>) -> bool {
    matches!(m.transparency(), T::Reducible | T::Instances | T::Implicit)
}

/// `instantiateValueLevelParams c us`: `Core`'s object for the last levels, whoever asked for them.
fn value_at(m: &mut MetaM<'_>, c: &ConstantInfo, us: &List<Level>) -> MetaResult<Expr> {
    crate::env::core_m_ops::instantiate_value_level_params(m.inner_mut(), c, us.clone(), false)
}

/// `deltaBetaDefinition c us e.getAppRevArgs preserveMData`; `None` for `failK`.
fn delta_beta(
    m: &mut MetaM<'_>,
    c: &ConstantInfo,
    us: &List<Level>,
    e: &Expr,
    preserve_mdata: bool,
) -> MetaResult<Option<Expr>> {
    if level_params(c).len() != us.len() {
        return Ok(None);
    }
    let value = value_at(m, c, us)?;
    Ok(Some(beta_rev(&value, &rev_args(e), false, preserve_mdata)))
}

/// One step of an application by the constant at its head: `reduceRecMatcher?`'s, or `whnfCore`'s (`core`), which leaves a matcher that's
/// stuck alone and notes an axiom.
fn app_step(m: &mut MetaM<'_>, e: &Expr, core: bool) -> MetaResult<Option<Expr>> {
    match reduce_matcher_q(m, e)? {
        Matched::Reduced(r) => return Ok(Some(r)),
        Matched::Stuck(_) | Matched::Partial if core => return Ok(None),
        _ => {}
    }
    let ExprView::Const { decl_name: c, us } = e.get_app_fn().view() else {
        return Ok(None);
    };
    let Some(info) = find(m, c) else {
        return Ok(None);
    };
    let r = match info.view() {
        ConstantInfoView::RecInfo { val } => reduce_rec(m, val, us, &e.get_app_args())?,
        ConstantInfoView::QuotInfo { val } => reduce_quot_rec(m, val, &e.get_app_args())?,
        ConstantInfoView::DefnInfo { .. } if shared::is_aux_def(m, c) => {
            let r = delta_beta(m, &info, us, e, false)?;
            if core && r.is_none() {
                record_unfold(m, c.clone());
            }
            r
        }
        ConstantInfoView::AxiomInfo { .. } if core => {
            record_unfold_axiom(m, c.clone());
            None
        }
        _ => None,
    };
    if r.is_some() {
        record_unfold(m, c.clone());
    }
    Ok(r)
}

// ---------------------------------------------------------------------------------------------
// Matchers.

/// `unfoldNestedDIte e`
fn unfold_nested_dite(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    use crate::meta::transform::{Step, core_done, core_transform};
    let is_dite = |x: &Expr| crate::data::vocab::expr::is_app_of(x, DITE.get());
    if slean_leanobj::for_each::find(&e, is_dite).is_none() {
        return Ok(e);
    }
    let pre = &mut |m: &mut lean_types::monad::CoreM<'_>, x: &Expr| match x.view() {
        ExprView::Const { decl_name, us } if decl_name == DITE.get() => {
            let info = get_const_info(m, decl_name.clone())?;
            let value = crate::env::core_m_ops::instantiate_value_level_params;
            Ok(Step::Done(value(m, &info, us.clone(), false)?))
        }
        _ => Ok(Step::Continue(None)),
    };
    core_transform(m.inner_mut(), &e, pre, &mut core_done)
}

/// `whnfMatcher e`
fn whnf_matcher(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    use lean_types::lean::meta::basic::ContextApi as _;
    if !below_default(m) {
        return whnf(m, e);
    }
    let cfg = lean::config_with_key_with_can_unfold_at_matcher_pred(m.context().keyed_config());
    let ctx = crate::core::rt::core_m::copy_of(m.context())
        .with_custom_can_unfold_predicate_q(lean_types::Option::none())
        .with_keyed_config(cfg);
    m.with_meta_ctx(&ctx, |m| whnf(m, e))
}

/// `reduceMatcher? e`
fn reduce_matcher_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Matched<Expr>> {
    let e = crate::meta::infer_type::consume_mdata(e);
    let ExprView::Const { decl_name: c, us } = e.get_app_fn().view() else {
        return Ok(Matched::Not);
    };
    let Some(info) = m.with_env_ref(|env| lean::get_matcher_info_q(env, c)) else {
        return Ok(Matched::Not);
    };
    let args = e.get_app_args();
    if matcher_info::arity(&info) > args.len() {
        return Ok(Matched::Partial);
    }
    let first_alt = matcher_info::get_first_alt_pos(&info).min(args.len());
    let num_alts = matcher_info::num_alts(&info);
    let const_info = get_const_info(m, c.clone())?;
    let mut f = value_at(m, &const_info, us)?;
    if below_default(m) {
        f = unfold_nested_dite(m, f)?;
    }
    let aux_app = mk_app_n(f, &args[..first_alt]);
    let ty = m.infer_type(aux_app.clone())?;
    m.forall_telescope_reducing_aux(ty, Some(num_alts), false, false, |m, hs, _| {
        let aux_app = whnf_matcher(m, mk_app_n(aux_app, hs))?;
        let Some(i) = hs.iter().position(|h| h == aux_app.get_app_fn()) else {
            return Ok(Matched::Stuck(aux_app));
        };
        let r = mk_app_n(args[first_alt + i].clone(), &aux_app.get_app_args());
        let r = mk_app_n(r, &args[first_alt + num_alts..]);
        Ok(Matched::Reduced(head_beta(&r)))
    })
}

// ---------------------------------------------------------------------------------------------
// Recursors.

/// `getFirstCtor d`
fn first_ctor(m: &MetaM<'_>, d: &Name) -> Option<Name> {
    match find(m, d)?.view() {
        ConstantInfoView::InductInfo { val } => val.ctors().iter().next().cloned(),
        _ => None,
    }
}

/// `instantiateMVars (← whnf (← inferType e))`
fn whnf_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    let ty = m.infer_type(e.clone())?;
    let ty = whnf(m, ty)?;
    Ok(m.instantiate_mvars(ty))
}

/// `toCtorWhenK recVal major`
fn to_ctor_when_k(
    m: &mut MetaM<'_>,
    rv: &RecursorVal,
    induct: &Name,
    major: Expr,
) -> MetaResult<Expr> {
    let ty = whnf_type(m, &major)?;
    let ExprView::Const { decl_name: d, us } = ty.get_app_fn().view() else {
        return Ok(major);
    };
    let args = ty.get_app_args();
    let np = rv.num_params().cut().min(args.len());
    if d != induct || ty.has_expr_mvar() && args[np..].iter().any(|a| a.has_expr_mvar()) {
        return Ok(major);
    }
    let Some(ctor) = first_ctor(m, d) else {
        return Ok(major);
    };
    let ctor = mk_app_n(Expr::r#const(ctor, us.clone()), &args[..np]);
    let new_ty = m.infer_type(ctor.clone())?;
    let same = lean::with_at_least_transparency(m, T::Default, |m| {
        m.with_new_mctx_depth(false, |m| m.is_def_eq(ty.clone(), new_ty))
    })?;
    Ok(if same { ctor } else { major })
}

/// `toCtorWhenStructure inductName major`
fn to_ctor_when_structure(m: &mut MetaM<'_>, induct: &Name, major: Expr) -> MetaResult<Expr> {
    if !crate::meta::meta_basic::use_eta_struct(m, induct)
        || !crate::env::structure::is_non_rec_structure(m.env(), induct.clone())
        || dec_level::is_constructor_app_q(m, &major)?.is_some()
    {
        return Ok(major);
    }
    let ty = whnf_type(m, &major)?;
    let ExprView::Const { decl_name: d, us } = ty.get_app_fn().view() else {
        return Ok(major);
    };
    if d != induct {
        return Ok(major);
    }
    let sort = m.infer_type(ty.clone())?;
    let sort = m.with_transparency(T::Default, |m| whnf(m, sort))?;
    if matches!(sort.view(), ExprView::Sort { u } if *u == Level::zero()) {
        return Ok(major);
    }
    let Some(name) = first_ctor(m, d) else {
        return Ok(major);
    };
    let ctor = get_const_info_ctor(m, name.clone())?;
    let args = ty.get_app_args();
    let params = &args[..ctor.num_params().cut().min(args.len())];
    let mut r = mk_app_n(Expr::r#const(name, us.clone()), params);
    for (i, ()) in ctor.num_fields().cut().times().enumerate() {
        r = Expr::app(r, shared::mk_proj_fn(m, &ctor, us, params, i, &major));
    }
    Ok(r)
}

/// `cleanupNatOffsetMajor e`
fn cleanup_nat_offset_major(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    use crate::data::vocab::{expr::mk_nat_lit, expr3};
    let Some((e, k)) = crate::meta::offset::is_offset_q(m, &e)? else {
        return Ok(e);
    };
    Ok(match k.to_small() {
        Some(0) => e,
        Some(1) => expr3::mk_nat_succ(e),
        _ => expr3::mk_nat_succ(expr3::mk_nat_add(e, mk_nat_lit(k.sub(&Nat::small(1))))),
    })
}

/// `reduceRec recVal us args`; `None` for `failK`.
fn reduce_rec(
    m: &mut MetaM<'_>,
    rv: &RecursorVal,
    us: &List<Level>,
    args: &[Expr],
) -> MetaResult<Option<Expr>> {
    let major_idx = get_major_idx(rv).cut().min(args.len());
    let Some(major) = args.get(major_idx).cloned() else {
        return Ok(None);
    };
    let c = rv.to_constant_val();
    let is_wf = c.name() == ACC_REC.get() || c.name() == WF_REC.get();
    let mut major = match is_wf && m.transparency() == T::Default {
        true => m.with_transparency(T::All, |m| whnf(m, major))?,
        false => whnf(m, major)?,
    };
    let induct = crate::data::vocab::declaration::recursor_get_major_induct(rv.clone());
    if rv.k() {
        major = to_ctor_when_k(m, rv, &induct, major)?;
    }
    major = shared::to_ctor_if_lit_by(m, major, whnf)?;
    major = cleanup_nat_offset_major(m, major)?;
    major = to_ctor_when_structure(m, &induct, major)?;
    let ExprView::Const {
        decl_name: ctor, ..
    } = major.get_app_fn().view()
    else {
        return Ok(None);
    };
    let Some(rule) = rv.rules().iter().find(|r| r.ctor() == ctor) else {
        return Ok(None);
    };
    if us.len() != c.level_params().len() {
        return Ok(None);
    }
    let fields = major.get_app_args();
    let r = lean::expr_instantiate_level_params(rule.rhs(), c.level_params(), us);
    let r = mk_app_n(r, &args[..get_first_index_idx(rv).cut().min(args.len())]);
    let r = mk_app_n(r, &fields[fields.len() - rule.nfields().cut()..]);
    Ok(Some(mk_app_n(r, &args[major_idx + 1..])))
}

/// `reduceQuotRec recVal args`; `None` for `failK`.
fn reduce_quot_rec(m: &mut MetaM<'_>, qv: &QuotVal, args: &[Expr]) -> MetaResult<Option<Expr>> {
    let major_pos = match qv.kind() {
        QuotKind::Lift => 5,
        QuotKind::Ind => 4,
        _ => return Ok(None),
    };
    let Some(major) = args.get(major_pos) else {
        return Ok(None);
    };
    let major = whnf(m, major.clone())?;
    let of_mk = major.get_app_args();
    let (ExprView::Const { decl_name: mk, .. }, [_, _, a]) =
        (major.get_app_fn().view(), &of_mk[..])
    else {
        return Ok(None);
    };
    let is_mk = find(m, mk).is_some_and(
        |c| matches!(c.view(), ConstantInfoView::QuotInfo { val } if val.kind() == QuotKind::Ctor),
    );
    let r = Expr::app(args[3].clone(), a.clone());
    Ok(is_mk.then(|| mk_app_n(r, &args[major_pos + 1..])))
}

// ---------------------------------------------------------------------------------------------
// `whnfCore`.

/// `whnfDelayedAssigned? f e`
fn whnf_delayed_assigned_q(m: &mut MetaM<'_>, f: &Expr, e: &Expr) -> MetaResult<Option<Expr>> {
    use crate::meta::meta_basic::mctx_delayed_assignment;
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
    let ExprView::Mvar { mvar_id } = f.view() else {
        return Ok(None);
    };
    let assigned = m.with_mctx_ref(|mctx| mctx_delayed_assignment(mctx, mvar_id).cloned());
    let Some(d) = assigned else {
        return Ok(None);
    };
    let (fvars, args) = (d.fvars(), e.get_app_args());
    if fvars.len() > args.len() {
        return Ok(None);
    }
    let value = m.instantiate_mvars(Expr::mvar(d.mvar_id_pending().clone()));
    if value.has_expr_mvar() {
        return Ok(None);
    }
    let value = slean_leanobj::abstract_::abstract_(&value, fvars);
    let r = lean::instantiate_rev_range_slice(&value, 0, fvars.len(), &args);
    Ok(Some(mk_app_n(r, &args[fvars.len()..])))
}

/// `whnfCore e`
fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    shared::whnf_easy_cases(m, e, &mut |m, e| {
        trace(m, C_WHNF.get(), || m!(e.clone()))?;
        match e.view() {
            ExprView::LetE {
                value,
                body,
                nondep,
                ..
            } => {
                let cfg = m.config_ref();
                if cfg.zeta() && (!nondep || cfg.zeta_have()) {
                    let zeta_have = cfg.zeta_have();
                    return whnf_core(m, shared::expand_let(body, vec![value.clone()], zeta_have));
                }
                if cfg.zeta_unused() && body.loose_bvar_range() == 0 {
                    return whnf_core(m, consume_unused_let(body).clone());
                }
                Ok(e)
            }
            ExprView::App { .. } => whnf_core_app(m, e),
            ExprView::Proj { idx, r#struct, .. } => {
                let c = r#struct.clone();
                let c = match m.config_ref().proj() {
                    ProjReductionKind::No => return Ok(e),
                    ProjReductionKind::Yes => whnf_core(m, c)?,
                    ProjReductionKind::YesWithDelta => whnf(m, c)?,
                    ProjReductionKind::YesWithDeltaI => match m.transparency() {
                        T::All | T::Default | T::Implicit => {
                            m.with_transparency(T::Instances, |m| whnf(m, c))?
                        }
                        _ => whnf(m, c)?,
                    },
                };
                match project_core_q(m, c, idx)? {
                    Some(r) => whnf_core(m, r),
                    None => Ok(e),
                }
            }
            // (a constant)
            _ => Ok(e),
        }
    })
}

fn whnf_core_app(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    use crate::data::vocab::expr::is_lambda;
    let f = e.get_app_fn();
    let f2 = whnf_core(m, f.clone())?;
    if is_lambda(&f2) && (m.config_ref().beta() || !is_lambda(f)) {
        return whnf_core(m, beta_rev(&f2, &rev_args(&e), false, false));
    }
    if let Some(r) = whnf_delayed_assigned_q(m, &f2, &e)? {
        return whnf_core(m, r);
    }
    let e = match *f == f2 {
        true => e,
        false => crate::data::vocab::expr3::update_fn(&e, &f2),
    };
    if !m.config_ref().iota() {
        return Ok(e);
    }
    match app_step(m, &e, true)? {
        Some(r) => whnf_core(m, r),
        None => Ok(e),
    }
}

/// `consumeUnusedLet e`
fn consume_unused_let(mut e: &Expr) -> &Expr {
    while let ExprView::LetE {
        body,
        nondep: false,
        ..
    } = e.view()
        && body.loose_bvar_range() == 0
    {
        e = body;
    }
    e
}

/// `projectCore? e i`
fn project_core_q(m: &mut MetaM<'_>, e: Expr, i: &Nat) -> MetaResult<Option<Expr>> {
    let e = shared::to_ctor_if_lit_by(m, e, whnf)?;
    match i.to_small() {
        Some(i) => shared::project_core_q(m, e, i),
        None => Ok(None),
    }
}

/// `reduceProj? e`
fn reduce_proj_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let ExprView::Proj { idx, r#struct, .. } = e.view() else {
        return Ok(None);
    };
    let c = whnf(m, r#struct.clone())?;
    project_core_q(m, c, idx)
}

// ---------------------------------------------------------------------------------------------
// Unfolding.

/// `canUnfold info`
fn can_unfold(m: &mut MetaM<'_>, info: &ConstantInfo) -> MetaResult<bool> {
    let custom = m.context().custom_can_unfold_predicate_q().get().cloned();
    if let Some(f) = custom {
        let args = vec![m.config_ref().clone().into_obj(), info.clone().into_obj()];
        let r = Closure::from_obj(f).into_call(m.inner_mut(), args);
        return Ok(r.map_err(Exception::from_obj)?.unbox() == Some(1));
    }
    let (mode, at_matcher) = (
        m.transparency(),
        m.config_ref().can_unfold_predicate_config(),
    );
    let c = ci_name(info);
    Ok(m.with_env_ref(|env| can_unfold_name_env(env, mode, at_matcher, &c)))
}

/// `getUnfoldableConst? c`
fn unfoldable_const_q(m: &mut MetaM<'_>, c: &Name) -> MetaResult<Option<ConstantInfo>> {
    match m.with_env_ref(|env| kind_in_view(env, c)) {
        None => throw_unknown_constant(m, c.clone()),
        Some(ConstantKind::Defn) => match find(m, c) {
            Some(info) if can_unfold(m, &info)? => Ok(Some(info)),
            _ => Ok(None),
        },
        Some(_) => Ok(None),
    }
}

/// `smartUnfolding`
fn is_smart(m: &MetaM<'_>) -> bool {
    arena::option_values_of(&m.inner().options()).smart_unfolding
}

/// `isProjInst c`
fn is_proj_inst(m: &MetaM<'_>, c: &Name) -> bool {
    let info = crate::core::proj_fns::get_projection_fn_info_q(m.env(), c.clone());
    info.get().is_some_and(|i| i.from_class())
}

/// `withReducibleAndInstances <| reduceProj? e.getAppFn`, applied to `e`'s arguments and `headBeta`.
fn reduce_instances_proj_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let r = m.with_transparency(T::Instances, |m| reduce_proj_q(m, e.get_app_fn()))?;
    Ok(r.map(|r| head_beta(&mk_app_n(r, &e.get_app_args()))))
}

/// `unfoldProjInst? e`
fn unfold_proj_inst_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let ExprView::Const { decl_name: c, us } = e.get_app_fn().view() else {
        return Ok(None);
    };
    if !is_proj_inst(m, c) {
        return Ok(None);
    }
    let Some(info) = m.with_transparency(T::Default, |m| unfoldable_const_q(m, c))? else {
        return Ok(None);
    };
    let Some(e) = delta_beta(m, &info, us, e, false)? else {
        return Ok(None);
    };
    let r = reduce_instances_proj_q(m, &e)?;
    if r.is_some() {
        record_unfold(m, c.clone());
    }
    Ok(r)
}

/// `unfoldDefault info us e`, `info` a definition.
fn unfold_default(
    m: &mut MetaM<'_>,
    info: &ConstantInfo,
    us: &List<Level>,
    e: &Expr,
) -> MetaResult<Option<Expr>> {
    let c = ci_name(info);
    record_unfold(m, c.clone());
    let Some(e) = delta_beta(m, info, us, e, false)? else {
        return Ok(None);
    };
    let options = arena::option_values_of(&m.inner().options());
    if options.flags.reducible_class_field
        && m.transparency() == T::Reducible
        && is_proj_inst(m, &c)
    {
        return Ok(Some(reduce_instances_proj_q(m, &e)?.unwrap_or(e)));
    }
    Ok(Some(e))
}

/// `unfoldDefinition? e`
fn unfold_definition_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    match e.view() {
        ExprView::App { .. } => {}
        ExprView::Const { decl_name, us } => return unfold_constant_q(m, decl_name, us),
        _ => return Ok(None),
    }
    let found = match e.get_app_fn().view() {
        ExprView::Const { decl_name, us } => unfoldable_const_q(m, decl_name)?.map(|c| (c, us)),
        _ => None,
    };
    let Some((info, us)) = found else {
        // `unfoldProjInstWhenInstances?`
        return match m.transparency() {
            T::Instances | T::Implicit => unfold_proj_inst_q(m, e),
            _ => Ok(None),
        };
    };
    if level_params(&info).len() != us.len() {
        return Ok(None);
    }
    if !is_smart(m) {
        return unfold_default(m, &info, us, e);
    }
    let c = ci_name(&info);
    let sunfold = shared::mk_smart_unfolding_name_for(&c);
    let sunfold = m.with_env_ref(|env| find_non_thm(env, &sunfold, true));
    let Some(sunfold) = sunfold.filter(|c| matches!(c.view(), ConstantInfoView::DefnInfo { .. }))
    else {
        return match m.with_env_ref(|env| lean::get_matcher_info_q(env, &c)) {
            Some(_) => Ok(None),
            None => unfold_default(m, &info, us, e),
        };
    };
    let Some(marked) = delta_beta(m, &sunfold, us, e, true)? else {
        return Ok(None);
    };
    let Some(r) = smart_unfolding_reduce_q(m, &marked)? else {
        return Ok(None);
    };
    if let Some(pos) = get_structural_rec_arg_pos_imp_q(m.inner_mut(), &c)? {
        let args = e.get_app_args();
        let Some(arg) = pos.cut().of(&args) else {
            return Ok(None);
        };
        let arg = whnf_matcher(m, arg.clone())?;
        if !dec_level::is_constructor_app(m, &arg)? {
            return Ok(None);
        }
    }
    record_unfold(m, c);
    Ok(Some(r))
}

/// `unfoldDefinition?` of the constant `c` alone.
fn unfold_constant_q(m: &mut MetaM<'_>, c: &Name, us: &List<Level>) -> MetaResult<Option<Expr>> {
    let Some(info) = find(m, c) else {
        return Ok(None);
    };
    match info.view() {
        ConstantInfoView::DefnInfo { .. } if can_unfold(m, &info)? => {}
        ConstantInfoView::AxiomInfo { .. } => {
            record_unfold_axiom(m, c.clone());
            return Ok(None);
        }
        _ => return Ok(None),
    }
    let is_smart = is_smart(m) && {
        let sunfold = shared::mk_smart_unfolding_name_for(c);
        m.with_env_ref(|env| contains_name(env, &sunfold, true))
    };
    if is_smart || level_params(&info).len() != us.len() {
        return Ok(None);
    }
    let value = value_at(m, &info, us)?;
    record_unfold(m, c.clone());
    Ok(Some(value))
}

/// `smartUnfoldingReduce? e`
fn smart_unfolding_reduce_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    use crate::meta::binding::{exports::mk_let_fvars, mk_lambda_fvars};
    let implicit = BinderInfo::Implicit;
    Ok(match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            let Some(v) = smart_unfolding_reduce_q(m, value)? else {
                return Ok(None);
            };
            m.with_let_decl(decl_name.clone(), r#type.clone(), v, nondep, 0, |m, x| {
                let body = slean_leanobj::instantiate::instantiate1(body, &x);
                let Some(b) = smart_unfolding_reduce_q(m, &body)? else {
                    return Ok(None);
                };
                mk_let_fvars(m, &expr_array(&[x]), b, true, false, implicit).map(Some)
            })?
        }
        ExprView::Lam { .. } => {
            let e = e.clone();
            lean::lambda_telescope_imp(m, e, true, false, true, false, None, false, |m, xs, b| {
                let Some(b) = smart_unfolding_reduce_q(m, &b)? else {
                    return Ok(None);
                };
                let xs = expr_array(xs);
                mk_lambda_fvars(m, &xs, b, false, true, false, true, implicit).map(Some)
            })?
        }
        ExprView::App { r#fn, arg } => {
            let Some(f) = smart_unfolding_reduce_q(m, r#fn)? else {
                return Ok(None);
            };
            smart_unfolding_reduce_q(m, arg)?.map(|a| Expr::app(f, a))
        }
        ExprView::Proj { r#struct, .. } => {
            smart_unfolding_reduce_q(m, r#struct)?.map(|s| e.update_proj(s))
        }
        ExprView::Mdata { expr, .. } => match annotation_q(SUNFOLD_MATCH.get(), e).get() {
            Some(marked) => smart_unfolding_reduce_match_q(m, marked)?,
            None => smart_unfolding_reduce_q(m, expr)?.map(|b| e.update_mdata(b)),
        },
        _ => Some(e.clone()),
    })
}

/// `smartUnfoldingReduce?.goMatch e`
fn smart_unfolding_reduce_match_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    loop {
        match reduce_matcher_q(m, e)? {
            Matched::Reduced(r) => {
                return match annotation_q(SUNFOLD_MATCH_ALT.get(), &r).get() {
                    Some(alt) => Ok(Some(alt.clone())),
                    None => smart_unfolding_reduce_q(m, &r),
                };
            }
            // (Which metavariable it waits for is no question of objects.)
            Matched::Stuck(e) => {
                let Some(id) = arena::get_stuck_mvar_native(m, &e)? else {
                    return Ok(None);
                };
                if !crate::meta::synth_instance::synth_pending(m, id)? {
                    return Ok(None);
                }
            }
            Matched::Not | Matched::Partial => return Ok(None),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `whnf`.

/// `withNatValue a`
fn nat_value(m: &mut MetaM<'_>, a: &Expr) -> MetaResult<Option<Natural>> {
    if !a.has_expr_mvar() && a.has_fvar() {
        return Ok(None);
    }
    let a = m.instantiate_mvars(a.clone());
    if a.has_expr_mvar() || a.has_fvar() {
        return Ok(None);
    }
    Ok(match whnf(m, a)?.view() {
        ExprView::Const { decl_name, .. } if decl_name == NAT_ZERO.get() => Some(Natural::ZERO),
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.into()),
            LiteralView::StrVal { .. } => None,
        },
        _ => None,
    })
}

/// `reduceNat? e`
fn reduce_nat_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let ExprView::App { r#fn: f, arg } = e.view() else {
        return Ok(None);
    };
    let (c, args) = match f.view() {
        ExprView::App { r#fn, arg: a } => (r#fn, vec![a, arg]),
        _ => (f, vec![arg]),
    };
    let ExprView::Const { decl_name: c, .. } = c.view() else {
        return Ok(None);
    };
    let mut kept = Kept::default();
    let head = MetaObjects::new(&mut kept, m).nat_head(c);
    let Some(op) = head
        .map(|h| h.name.text())
        .filter(|op| offset::computes(op, args.len()))
    else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(args.len());
    for a in args {
        match nat_value(m, a)? {
            Some(n) => values.push(n),
            None => return Ok(None),
        }
    }
    if let [_, b] = &values[..] {
        use crate::env::safe_exponentiation::check_exponent;
        if op == "Nat.pow" && !check_exponent(m.inner_mut(), b.into(), true)? {
            return Ok(None);
        }
    }
    if let Some([a, by, b]) = offset::says(op, &values) {
        trace(m, C_REDUCE_BIN_OP.get(), || m!(a, by, b))?;
    }
    let mut kept = Kept::default();
    let r = offset::computed(&MetaObjects::new(&mut kept, m), op, &values);
    Ok(r.map(|r| match r {
        Computed::Nat(n) => crate::data::vocab::expr::mk_raw_nat_lit((&n).into()),
        Computed::Bool(true) => BOOL_TRUE.get().clone(),
        Computed::Bool(false) => BOOL_FALSE.get().clone(),
    }))
}

/// `whnf e`
fn whnf(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    shared::whnf_imp_by(m, e, |m, e| {
        let e = whnf_core(m, e.clone())?;
        if let Some(v) = reduce_nat_q(m, &e)? {
            return Ok(v);
        }
        match unfold_definition_q(m, &e)? {
            Some(e) => whnf(m, e),
            None => Ok(e),
        }
    })
}
