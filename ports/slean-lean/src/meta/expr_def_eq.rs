//! Port of Lean v4.37.0's `src/Lean/Meta/ExprDefEq.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `isExprDefEqAux` (`@[export lean_is_expr_def_eq]`), the
//! assignment checks (`checkAssignment`, `@[export lean_checked_assign]`), lazy delta reduction,
//! the quick cases, projections, eta and the definitional equality caches.

use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps, TransparencyMode, expr_array};
use crate::meta::imports::{self as lean, MetaResult};
use crate::meta::infer_type::LBool;
use lean_obj::except::catch_internal_id;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, ReducibilityHints};

use lean_types::lean::declaration::ConstructorVal;

use crate::core::rt::message::{MessageData, indent_expr};
use crate::core::rt::trace::{
    add_trace, bool_trace_result, is_tracing_enabled_for, with_trace_node_before,
};
use crate::core::rt::views::*;
use crate::m;
use lean_types::lean::exception::Exception;
use slean_leanobj::fx::FxHashSet;
use std::collections::{HashMap, HashSet};

crate::static_name! {
    N_OF_NAT_OF_NAT = "OfNat.ofNat";
    N_OF_SCIENTIFIC_OF_SCIENTIFIC = "OfScientific.ofScientific";
    N_NEG_NEG = "Neg.neg";
    N_FLOAT = "Float";
    N_FLOAT32 = "Float32";
    C_IS_DEF_EQ = "Meta.isDefEq";
    C_ETA_STRUCT = "Meta.isDefEq.eta.struct";
    C_TRANSPARENCY = "Meta.isDefEq.transparency";
    C_CHECK_TYPES = "Meta.isDefEq.assign.checkTypes";
    C_DIAGNOSTICS = "diagnostics";
    C_OUT_OF_SCOPE = "Meta.isDefEq.assign.outOfScopeFVar";
    C_OCCURS = "Meta.isDefEq.assign.occursCheck";
    C_READ_ONLY = "Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx";
    C_FO_APPROX = "Meta.isDefEq.foApprox";
    C_CONST_APPROX = "Meta.isDefEq.constApprox";
    C_ASSIGN = "Meta.isDefEq.assign";
    C_BEFORE_MK_LAMBDA = "Meta.isDefEq.assign.beforeMkLambda";
    C_TYPE_ERROR = "Meta.isDefEq.assign.typeError";
    C_UNFOLD_LEFT = "Meta.isDefEq.delta.unfoldLeft";
    C_UNFOLD_RIGHT = "Meta.isDefEq.delta.unfoldRight";
    C_UNFOLD_LEFT_RIGHT = "Meta.isDefEq.delta.unfoldLeftRight";
    C_DELTA = "Meta.isDefEq.delta";
    C_STUCK = "Meta.isDefEq.stuck";
    C_STUCK_MVAR = "Meta.isDefEq.stuckMVar";
    C_ON_FAILURE = "Meta.isDefEq.onFailure";
    C_CACHE = "Meta.isDefEq.cache";
    N_STRING_OF_LIST = "String.ofList";
    N_PRINT_TRANSPARENCY = "trace.Meta.isDefEq.printTransparency";
}

const FLAG_RESPECT_TRANSPARENCY: u16 = 0x001;
const FLAG_RESPECT_TRANSPARENCY_TYPES: u16 = 0x002;
const FLAG_RESPECT_TRANSPARENCY_INSTANCE_SEARCH_TYPES: u16 = 0x004;
const FLAG_IMPLICIT_BUMP: u16 = 0x008;
const FLAG_REDUCIBLE_CLASS_FIELD: u16 = 0x010;
const FLAG_LAZY_PROJ_DELTA: u16 = 0x020;
const FLAG_LAZY_WHNF_CORE: u16 = 0x040;
const FLAG_THROW_ON_STUCK_AFTER_APP: u16 = 0x100;
const FLAG_DIAG: u16 = 0x200;

// ---------------------------------------------------------------------------------------------
// Helpers.

fn flags(m: &MetaM<'_>) -> u16 {
    lean_types::lean::core_m::ContextApi::option_flags(m.inner().ctx())
}

fn lb(b: bool) -> LBool {
    if b { LBool::True } else { LBool::False }
}

fn to_lbool(r: MetaResult<bool>) -> MetaResult<LBool> {
    r.map(lb)
}

fn trace(
    m: &mut MetaM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut MetaM<'_>) -> MetaResult<MessageData>,
) -> MetaResult<()> {
    if is_tracing_enabled_for(m.inner(), cls) {
        let msg = msg(m)?;
        add_trace(m, cls, msg)?;
    }
    Ok(())
}

/// `withTraceNodeBefore cls msg k` for a `Bool` result (`ExceptToTraceResult ε Bool`).
fn trace_node_before(
    m: &mut MetaM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut MetaM<'_>) -> MetaResult<MessageData>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<bool>,
) -> MetaResult<bool> {
    with_trace_node_before(m, cls, bool_trace_result, msg, k, true, "")
}

/// `toMessageData (es : Array Expr)`: `MessageData.ofList`, as `[a, b]`.
fn msg_exprs(es: &[Expr]) -> MessageData {
    let mut l = List::nil();
    for e in es.iter().rev() {
        l = List::cons(crate::core::rt::message::of_expr(e), l);
    }
    crate::core::rt::message::of_list(l)
}

/// `Meta.isExprDefEqAux t s`.
fn def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    is_expr_def_eq_aux_impl(m, t, s)
}

fn is_level_def_eq_aux(m: &mut MetaM<'_>, u: Level, v: Level) -> MetaResult<bool> {
    crate::meta::level_def_eq::is_level_def_eq_aux_impl(m, u, v)
}

/// `isListLevelDefEqAux us vs`.
fn is_list_level_def_eq_aux(
    m: &mut MetaM<'_>,
    us: &List<Level>,
    vs: &List<Level>,
) -> MetaResult<bool> {
    let (mut i, mut j) = (us.iter(), vs.iter());
    loop {
        match (i.next(), j.next()) {
            (None, None) => return Ok(true),
            (Some(u), Some(v)) => {
                if !is_level_def_eq_aux(m, u.clone(), v.clone())? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
}

fn const_name(e: &Expr) -> Option<&Name> {
    match e.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name),
        _ => None,
    }
}

fn const_levels(e: &Expr) -> List<Level> {
    match e.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => panic!("constLevels!: constant expected"),
    }
}

fn mvar_id(e: &Expr) -> Option<&MVarId> {
    match e.view() {
        ExprView::Mvar { mvar_id } => Some(mvar_id),
        _ => None,
    }
}

/// `(← getEnv).find? n` lent to `f` (slean-env's lending lookup: the constant is not cloned, and
/// the same read is recorded). `f` reads fields only: no lookups, no `MetaM`.
fn find_with<R>(m: &MetaM<'_>, n: &Name, f: impl FnOnce(Option<&ConstantInfo>) -> R) -> R {
    m.with_env_ref(|env| crate::env::environment::find_info_with(env, n, false, f))
}

fn info_name(c: &ConstantInfo) -> Name {
    match c.view() {
        ConstantInfoView::AxiomInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::DefnInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::ThmInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::OpaqueInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::QuotInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::InductInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::CtorInfo { val } => val.to_constant_val().name().clone(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val().name().clone(),
    }
}

fn match_const_ctor(m: &MetaM<'_>, e: &Expr) -> Option<(ConstructorVal, List<Level>)> {
    let ExprView::Const { decl_name, us } = e.view() else {
        return None;
    };
    find_with(m, decl_name, |ci| match ci?.view() {
        ConstantInfoView::CtorInfo { val } => Some((val.clone(), us.clone())),
        _ => None,
    })
}

fn nat_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn mvar_is_assigned(m: &MetaM<'_>, id: &MVarId) -> bool {
    m.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_expr_assignment(mctx, id).is_some())
}

fn is_instance_typed(m: &MetaM<'_>, id: &MVarId) -> bool {
    {
        use slean_rt::containers::PersistentHashMapExt;
        m.with_mctx_ref(|mctx| mctx.instance_typed_m_vars().contains(id))
    }
}

fn get_delayed(
    m: &MetaM<'_>,
    id: &MVarId,
) -> Option<lean_types::lean::metavar_context::DelayedMetavarAssignment> {
    m.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_delayed_assignment(mctx, id).cloned())
}

fn read_only_or_synthetic_opaque(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<bool> {
    crate::meta::meta_basic::mvar_id_is_read_only_or_synthetic_opaque(m, id)
}

fn is_diagnostics_enabled(m: &MetaM<'_>) -> bool {
    flags(m) & FLAG_DIAG != 0
}

fn is_explicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
    p.binder_info() == BinderInfo::Default
}

fn is_inst_implicit(p: &lean_types::lean::meta::basic::ParamInfo) -> bool {
    p.binder_info() == BinderInfo::InstImplicit
}

// ---------------------------------------------------------------------------------------------
// Configurations.

/// `withImplicitConfig x`.
fn with_implicit_config<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let old = m.transparency();
    if lean::transparency_lt(old, TransparencyMode::Implicit) {
        trace(m, C_TRANSPARENCY.get(), |_| {
            Ok(m!(
                "raising transparency ",
                transparency_str(old),
                " → implicit"
            ))
        })?;
    }
    lean::with_at_least_transparency(m, TransparencyMode::Implicit, |m| {
        with_beta_iota_zeta_proj(m, k)
    })
}

fn with_beta_iota_zeta_proj<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let cfg = m.config_ref();
    if cfg.beta()
        && cfg.iota()
        && cfg.zeta()
        && cfg.zeta_have()
        && cfg.zeta_delta()
        && cfg.proj() == lean::PROJ_YES_WITH_DELTA
    {
        k(m)
    } else {
        use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
        crate::meta::derived_ctx::with_derived_ctx(
            m,
            crate::meta::derived_ctx::Site::BetaIotaZetaProj,
            |ctx| {
                let cfg = crate::core::rt::core_m::copy_of(ctx.keyed_config().config())
                    .with_beta(true)
                    .with_iota(true)
                    .with_zeta(true)
                    .with_zeta_have(true)
                    .with_zeta_delta(true)
                    .with_proj(lean::PROJ_YES_WITH_DELTA);
                crate::core::rt::core_m::copy_of(ctx)
                    .with_keyed_config(lean::config_to_config_with_key(cfg))
            },
            k,
        )
    }
}

/// `withExactInstancesConfig x`.
fn with_exact_instances_config<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    m.with_transparency(TransparencyMode::Instances, |m| {
        with_beta_iota_zeta_proj(m, k)
    })
}

/// `toString (mode : TransparencyMode)`.
fn transparency_str(t: TransparencyMode) -> &'static str {
    match t {
        TransparencyMode::All => "all",
        TransparencyMode::Default => "default",
        TransparencyMode::Reducible => "reducible",
        TransparencyMode::Instances => "instances",
        TransparencyMode::None => "none",
        TransparencyMode::Implicit => "implicit",
    }
}

/// `respectTransparencyAtTypes`.
fn respect_transparency_at_types(m: &MetaM<'_>) -> bool {
    let f = flags(m);
    f & FLAG_RESPECT_TRANSPARENCY_TYPES != 0 && f & FLAG_RESPECT_TRANSPARENCY != 0
}

// ---------------------------------------------------------------------------------------------
// Eta, literals and arguments.

/// `isAbstractedUnassignedMVar e`.
pub fn is_abstracted_unassigned_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match e.view() {
        ExprView::Lam { body, .. } => is_abstracted_unassigned_mvar(m, body),
        ExprView::App { r#fn, .. } => is_abstracted_unassigned_mvar(m, r#fn),
        ExprView::Mvar { mvar_id } => {
            if read_only_or_synthetic_opaque(m, mvar_id)? {
                Ok(false)
            } else {
                Ok(!mvar_is_assigned(m, mvar_id))
            }
        }
        _ => Ok(false),
    }
}

/// `isDefEqEtaStruct a b`.
/// `isDefEqEtaStruct a b`: structure eta for `b` a constructor application (of a non-recursive
/// structure) and `a` not one, field by field through `a`'s projections; a partially applied `b`
/// is compared with both sides applied to the remaining binders of its type
/// (`expandIfNeeded`).
fn is_def_eq_eta_struct(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
    {
        let Some((ctor_val, us)) = match_const_ctor(m, b.get_app_fn()) else {
            return Ok(false);
        };
        if !crate::meta::meta_basic::use_eta_struct(m, ctor_val.induct()) {
            return Ok(false);
        }
        if match_const_ctor(m, a.get_app_fn()).is_some() {
            return Ok(false);
        }
        let num_params = nat_usize(ctor_val.num_params());
        let has_eta = matches!(
            crate::env::environment::find_q(m.env(), ctor_val.induct().clone(), false)
                .get()
                .map(|c| c.view()),
            Some(ConstantInfoView::InductInfo { val }) if val.has_eta()
        );
        if !has_eta {
            trace(m, C_ETA_STRUCT.get(), |_| {
                Ok(m!(
                    "failed, type is not a structure with eta",
                    indent_expr(b)
                ))
            })?;
            return Ok(false);
        }
        let ta = m.infer_type(a.clone())?;
        let tb = m.infer_type(b.clone())?;
        if !m.is_def_eq(ta, tb)? {
            return Ok(false);
        }
        let compare = |m: &mut MetaM<'_>, a: &Expr, b: &Expr| -> MetaResult<bool> {
            let args = b.get_app_args();
            let params = &args[..num_params];
            for (i, arg) in args.iter().enumerate().skip(num_params) {
                let j = i - num_params;
                let proj = crate::meta::whnf::mk_proj_fn(m, &ctor_val, &us, params, j, a);
                if crate::meta::infer_type::is_proof(m, &proj)?
                    && !is_abstracted_unassigned_mvar(m, arg)?
                {
                    continue;
                }
                trace(m, C_ETA_STRUCT.get(), |_| {
                    Ok(m!(
                        a.clone(),
                        " =?= ",
                        b.clone(),
                        " @ [",
                        j.to_string(),
                        "], ",
                        proj.clone(),
                        " =?= ",
                        arg.clone()
                    ))
                })?;
                if !m.is_def_eq(proj.clone(), arg.clone())? {
                    trace(m, C_ETA_STRUCT.get(), |_| {
                        Ok(m!(
                            "failed, unexpected arg #",
                            i.to_string(),
                            ", projection",
                            indent_expr(&proj),
                            "\nis not defeq to",
                            indent_expr(arg)
                        ))
                    })?;
                    return Ok(false);
                }
            }
            Ok(true)
        };
        crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
            // `expandIfNeeded`: `b`'s type is its constructor's remaining binders (no whnf
            // needed), so applying both sides to them completes `b`.
            if num_params + nat_usize(ctor_val.num_fields()) == b.get_app_num_args() {
                return compare(m, a, b);
            }
            let b_type = m.infer_type(b.clone())?;
            m.forall_telescope(b_type, false, |m, xs, _| {
                let a2 = mk_app_n(a.clone(), xs);
                let b2 = mk_app_n(b.clone(), xs);
                compare(m, &a2, &b2)
            })
        })
    }
}

/// `isFloatLitCandidate e`: a cheap syntactic filter for [`is_def_eq_float_lit`]: an
/// `OfNat.ofNat`, `OfScientific.ofScientific` or `Neg.neg` application at type `Float` or
/// `Float32`.
fn is_float_lit_candidate(e: &Expr) -> bool {
    if !matches!(e.view(), ExprView::App { .. }) {
        return false;
    }
    let head_ok = [&N_OF_NAT_OF_NAT, &N_OF_SCIENTIFIC_OF_SCIENTIFIC, &N_NEG_NEG]
        .iter()
        .any(|n| crate::data::vocab::expr::is_app_of(e, n.get()));
    if !head_ok {
        return false;
    }
    // `e.getArg! 0`
    let args = e.get_app_args();
    let Some(ty) = args.first() else {
        return false;
    };
    crate::data::vocab::expr::is_const_of(ty, N_FLOAT.get())
        || crate::data::vocab::expr::is_const_of(ty, N_FLOAT32.get())
}

/// `isDefEqFloatLit s t`: `Float`/`Float32` literals (e.g. `5 =?= 1.0`) decided by comparing their
/// values, as lazy delta reduction would unfold the float model on both sides in lockstep; equal
/// values are defeq only at default transparency or above.
fn is_def_eq_float_lit(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<LBool> {
    if !(is_float_lit_candidate(s) && is_float_lit_candidate(t)) {
        return Ok(LBool::Undef);
    }
    let Some(eq) = crate::meta::lit_values::float_lit_values_eq_q(m, s, t)? else {
        return Ok(LBool::Undef);
    };
    if !eq {
        return Ok(LBool::False);
    }
    Ok(match m.transparency() {
        TransparencyMode::Default | TransparencyMode::All => LBool::True,
        _ => LBool::Undef,
    })
}

/// `etaReduceRecursor? a` (v4.38, lean4#12520): eta-expand a partial recursor application of a
/// K-like or eta-structure type so iota reduction can fire on the neutral major premise.
fn eta_reduce_recursor_q(m: &mut MetaM<'_>, a: &Expr) -> MetaResult<Option<Expr>> {
    let afn = a.get_app_fn();
    let ExprView::Const { decl_name, us } = afn.view() else {
        return Ok(None);
    };
    let Some(cinfo) = crate::env::environment::find_q(m.env(), decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let ConstantInfoView::RecInfo { val: rec_val } = cinfo.view() else {
        return Ok(None);
    };
    let major_induct = match rec_val.all().view() {
        lean_types::containers::ListView::Cons { head, .. } => head.clone(),
        lean_types::containers::ListView::Nil => return Ok(None),
    };
    let has_eta = matches!(
        crate::env::environment::find_q(m.env(), major_induct.clone(), false)
            .get()
            .map(|c| c.view()),
        Some(ConstantInfoView::InductInfo { val }) if val.has_eta()
    );
    if !rec_val.k() && !has_eta {
        return Ok(None);
    }
    let args = a.get_app_args();
    let major_idx = nat_usize(rec_val.num_params())
        + nat_usize(rec_val.num_motives())
        + nat_usize(rec_val.num_minors())
        + nat_usize(rec_val.num_indices());
    if args.len() > major_idx {
        return Ok(None);
    }
    let n_exps = major_idx + 1 - args.len();
    let a_type = m.infer_type(a.clone())?;
    let rec_val = rec_val.clone();
    let us = us.clone();
    m.with_transparency(TransparencyMode::Default, |m| {
        m.forall_telescope_reducing_aux(a_type, Some(n_exps), false, true, |m, xs, _| {
            if xs.len() != n_exps {
                return Ok(None);
            }
            let mut all_args = args.clone();
            all_args.extend(xs.iter().cloned());
            match crate::meta::whnf::reduce_rec(m, &rec_val, &us, &all_args)? {
                Some(e) => Ok(Some(crate::meta::meta_tactic::calls::mk_lambda_fvars(
                    m, &xs, e,
                )?)),
                None => Ok(None),
            }
        })
    })
}

/// `isDefEqEta a b`.
fn is_def_eq_eta(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<LBool> {
    if matches!(a.view(), ExprView::Lam { .. }) && !matches!(b.view(), ExprView::Lam { .. }) {
        let b_type = m.infer_type(b.clone())?;
        let b_type = m.whnf_d(b_type)?;
        match b_type.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                binder_info,
                ..
            } => {
                let b2 = Expr::lam(
                    binder_name.clone(),
                    binder_type.clone(),
                    Expr::app(b.clone(), Expr::bvar(Nat::small(0))),
                    binder_info,
                );
                to_lbool(def_eq(m, a.clone(), b2))
            }
            _ => Ok(LBool::Undef),
        }
    } else if let Some(b2) = eta_reduce_recursor_q(m, b)? {
        to_lbool(def_eq(m, a.clone(), b2))
    } else {
        Ok(LBool::Undef)
    }
}

/// `isDefEqNat s t`.
fn is_def_eq_nat(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<LBool> {
    if s.has_fvar() || s.has_mvar() || t.has_fvar() || t.has_mvar() {
        return Ok(LBool::Undef);
    }
    let s2 = crate::meta::whnf::reduce_nat_q(m, s)?;
    let t2 = crate::meta::whnf::reduce_nat_q(m, t)?;
    match (s2, t2) {
        (Some(s), Some(t)) => to_lbool(def_eq(m, s, t)),
        (Some(s), None) => to_lbool(def_eq(m, s, t.clone())),
        (None, Some(t)) => to_lbool(def_eq(m, s.clone(), t)),
        (None, None) => Ok(LBool::Undef),
    }
}

/// `isDefEqStringLit s t`.
fn is_def_eq_string_lit(m: &mut MetaM<'_>, s: &Expr, t: &Expr) -> MetaResult<LBool> {
    use crate::meta::app_builder::{is_app_of, is_string_lit};
    if is_string_lit(s) && is_app_of(t, N_STRING_OF_LIST.get()) {
        let s2 = crate::meta::whnf::to_ctor_if_lit(m, s.clone())?;
        to_lbool(def_eq(m, s2, t.clone()))
    } else if is_app_of(s, N_STRING_OF_LIST.get()) && is_string_lit(t) {
        let t2 = crate::meta::whnf::to_ctor_if_lit(m, t.clone())?;
        to_lbool(def_eq(m, s.clone(), t2))
    } else {
        Ok(LBool::Undef)
    }
}

/// `isEtaUnassignedMVar e`.
fn is_eta_unassigned_mvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match crate::data::vocab::expr2::eta_expanded_q(e.clone()).get() {
        Some(x) => match x.view() {
            ExprView::Mvar { mvar_id } => {
                if read_only_or_synthetic_opaque(m, mvar_id)? {
                    Ok(false)
                } else {
                    Ok(!mvar_is_assigned(m, mvar_id))
                }
            }
            _ => Ok(false),
        },
        None => Ok(false),
    }
}

/// `trySynthPending e`.
fn try_synth_pending(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match crate::meta::whnf::get_stuck_mvar_q(m, e)? {
        Some(id) => crate::meta::synth_instance::exports::synth_pending_imp(m, id),
        None => Ok(false),
    }
}

/// `DefEqArgsFirstPassResult`.
enum FirstPass {
    Failed,
    Ok(Vec<usize>, Vec<usize>),
}

/// `isDefEqArgsFirstPass paramInfo args₁ args₂`.
fn is_def_eq_args_first_pass(
    m: &mut MetaM<'_>,
    param_info: &LArray<lean_types::lean::meta::basic::ParamInfo>,
    args1: &[Expr],
    args2: &[Expr],
) -> MetaResult<FirstPass> {
    let f = flags(m);
    let respect = f & FLAG_RESPECT_TRANSPARENCY != 0;
    let bump = f & FLAG_IMPLICIT_BUMP != 0;
    let mut postponed_implicit = Vec::new();
    let mut postponed_ho = Vec::new();
    for (i, info) in param_info.iter().enumerate() {
        // Borrowed: only the arguments compared now get a new reference.
        let a1 = args1
            .get(i)
            .unwrap_or_else(|| panic!("index out of bounds"));
        let a2 = args2
            .get(i)
            .unwrap_or_else(|| panic!("index out of bounds"));
        if info.depends_on_higher_order_out_param() || info.higher_order_out_param() {
            trace(m, C_IS_DEF_EQ.get(), |_| {
                Ok(m!("found messy ", a1.clone(), " =?= ", a2.clone()))
            })?;
            postponed_ho.push(i);
        } else if is_explicit(info) {
            if info.is_prop()
                && !(is_abstracted_unassigned_mvar(m, a1)? || is_abstracted_unassigned_mvar(m, a2)?)
            {
                continue;
            }
            if !def_eq(m, a1.clone(), a2.clone())? {
                return Ok(FirstPass::Failed);
            }
        } else if is_eta_unassigned_mvar(m, a1)? || is_eta_unassigned_mvar(m, a2)? {
            let (a1, a2) = (a1.clone(), a2.clone());
            let ok = if respect && (is_inst_implicit(info) || bump) {
                with_implicit_config(m, |m| def_eq(m, a1, a2))?
            } else {
                def_eq(m, a1, a2)?
            };
            if !ok {
                return Ok(FirstPass::Failed);
            }
        } else {
            if info.is_prop()
                && !(is_abstracted_unassigned_mvar(m, a1)? || is_abstracted_unassigned_mvar(m, a2)?)
            {
                continue;
            }
            postponed_implicit.push(i);
        }
    }
    Ok(FirstPass::Ok(postponed_implicit, postponed_ho))
}

/// `isDefEqArgs f args₁ args₂`.
fn is_def_eq_args(m: &mut MetaM<'_>, f: &Expr, args1: &[Expr], args2: &[Expr]) -> MetaResult<bool> {
    if args1.len() != args2.len() {
        return Ok(false);
    }
    let finfo =
        crate::meta::fun_info::exports::get_fun_info_n_args(m, f.clone(), Nat::small(args1.len()))?;
    let pinfo = finfo.param_info();
    let FirstPass::Ok(postponed_implicit, postponed_ho) =
        is_def_eq_args_first_pass(m, pinfo, args1, args2)?
    else {
        return Ok(false);
    };
    for i in pinfo.len()..args1.len() {
        if !def_eq(m, args1[i].clone(), args2[i].clone())? {
            return Ok(false);
        }
    }
    let fl = flags(m);
    let respect = fl & FLAG_RESPECT_TRANSPARENCY != 0;
    let bump = fl & FLAG_IMPLICIT_BUMP != 0;
    for i in postponed_implicit {
        let (a1, a2) = (args1[i].clone(), args2[i].clone());
        let info = pinfo.get(i).expect("index in range");
        if is_inst_implicit(info) {
            try_synth_pending(m, &a1)?;
            try_synth_pending(m, &a2)?;
        }
        let ok = if respect && (is_inst_implicit(info) || bump) {
            with_implicit_config(m, |m| def_eq(m, a1, a2))?
        } else if respect {
            def_eq(m, a1, a2)?
        } else {
            crate::meta::infer_type::with_infer_type_config(m, |m| def_eq(m, a1, a2))?
        };
        if !ok {
            return Ok(false);
        }
    }
    for i in postponed_ho {
        let (a1, a2) = (args1[i].clone(), args2[i].clone());
        let is_instance = pinfo.get(i).expect("index in range").is_instance();
        let ok = if respect && (is_instance || bump) {
            with_implicit_config(m, |m| def_eq(m, a1, a2))?
        } else if !respect && is_instance {
            crate::meta::infer_type::with_infer_type_config(m, |m| def_eq(m, a1, a2))?
        } else {
            def_eq(m, a1, a2)?
        };
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `isDefEqBindingDomain fvars ds₂ k`.
fn is_def_eq_binding_domain(
    m: &mut MetaM<'_>,
    fvars: &[Expr],
    ds2: &[Expr],
    i: usize,
    k: &mut dyn FnMut(&mut MetaM<'_>) -> MetaResult<bool>,
) -> MetaResult<bool> {
    if i >= fvars.len() {
        return k(m);
    }
    let fvar = &fvars[i];
    let decl = m.get_fvar_local_decl(fvar)?;
    let fvar_type = decl.type_().clone();
    let d2 = ds2
        .get(i)
        .cloned()
        .unwrap_or_else(|| panic!("index out of bounds"));
    if def_eq(m, fvar_type.clone(), d2)? {
        match m.is_class(fvar_type)? {
            Some(class_name) => m.with_new_local_instance(class_name, fvar, |m| {
                is_def_eq_binding_domain(m, fvars, ds2, i + 1, k)
            }),
            None => is_def_eq_binding_domain(m, fvars, ds2, i + 1, k),
        }
    } else {
        Ok(false)
    }
}

/// `isDefEqBindingAux lctx fvars e₁ e₂ ds₂`.
fn is_def_eq_binding_aux(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    mut fvars: Vec<Expr>,
    e1: Expr,
    e2: Expr,
    mut ds2: Vec<Expr>,
) -> MetaResult<bool> {
    let mut lctx = lctx;
    let mut e1 = e1;
    let mut e2 = e2;
    loop {
        let next = match (e1.view(), e2.view()) {
            (
                ExprView::ForallE {
                    binder_name,
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprView::ForallE {
                    binder_type: d2,
                    body: b2,
                    ..
                },
            )
            | (
                ExprView::Lam {
                    binder_name,
                    binder_type: d1,
                    body: b1,
                    ..
                },
                ExprView::Lam {
                    binder_type: d2,
                    body: b2,
                    ..
                },
            ) => Some((
                binder_name.clone(),
                d1.clone(),
                d2.clone(),
                b1.clone(),
                b2.clone(),
            )),
            _ => None,
        };
        match next {
            Some((n, d1, d2, b1, b2)) => {
                let subst = LArray::from_vec(fvars.clone());
                let d1 = slean_leanobj::instantiate::instantiate_rev(&d1, &subst);
                let d2 = slean_leanobj::instantiate::instantiate_rev(&d2, &subst);
                let id = m.mk_fresh_fvar_id();
                lctx = lean::local_context_mk_local_decl(
                    lctx,
                    id.clone(),
                    n,
                    d1,
                    BinderInfo::Default,
                    0,
                );
                fvars.push(Expr::fvar(id));
                ds2.push(d2);
                e1 = b1;
                e2 = b2;
            }
            None => {
                let subst = LArray::from_vec(fvars.clone());
                let e1 = slean_leanobj::instantiate::instantiate_rev(&e1, &subst);
                let e2 = slean_leanobj::instantiate::instantiate_rev(&e2, &subst);
                let ctx = crate::core::rt::core_m::copy_of(m.context()).with_lctx(lctx);
                return m.with_meta_ctx(&ctx, |m| {
                    let mut k = |m: &mut MetaM<'_>| def_eq(m, e1.clone(), e2.clone());
                    is_def_eq_binding_domain(m, &fvars, &ds2, 0, &mut k)
                });
            }
        }
    }
}

/// `isDefEqBinding a b`.
fn is_def_eq_binding(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
    let lctx = m.lctx().clone();
    is_def_eq_binding_aux(m, lctx, Vec::new(), a.clone(), b.clone(), Vec::new())
}

// ---------------------------------------------------------------------------------------------
// Typing assignments.

/// `spineMVarsAdmissible e`.
fn spine_mvars_admissible(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    if !e.has_expr_mvar() {
        return Ok(true);
    }
    match e.view() {
        ExprView::Mvar { mvar_id } => {
            if let Some(d) = get_delayed(m, mvar_id) {
                spine_mvars_admissible(m, &Expr::mvar(d.mvar_id_pending().clone()))
            } else {
                Ok(is_instance_typed(m, mvar_id) || read_only_or_synthetic_opaque(m, mvar_id)?)
            }
        }
        ExprView::App { r#fn, .. } => spine_mvars_admissible(m, r#fn),
        ExprView::Lam { body, .. } => spine_mvars_admissible(m, body),
        ExprView::LetE { value, body, .. } => {
            Ok(spine_mvars_admissible(m, value)? && spine_mvars_admissible(m, body)?)
        }
        ExprView::Proj { r#struct, .. } => spine_mvars_admissible(m, r#struct),
        ExprView::Mdata { expr, .. } => spine_mvars_admissible(m, expr),
        _ => Ok(true),
    }
}

/// `checkTypesForInstanceTypedMVarAssignment mvarType vType v`.
fn check_types_for_instance_typed_mvar_assignment(
    m: &mut MetaM<'_>,
    mvar_type: &Expr,
    v_type: &Expr,
    v: &Expr,
) -> MetaResult<bool> {
    if with_exact_instances_config(m, |m| def_eq(m, mvar_type.clone(), v_type.clone()))? {
        return Ok(true);
    }
    if !mvar_type.is_forall() {
        return Ok(false);
    }
    let ok = if respect_transparency_at_types(m) {
        with_implicit_config(m, |m| def_eq(m, mvar_type.clone(), v_type.clone()))?
    } else {
        crate::meta::infer_type::with_infer_type_config(m, |m| {
            def_eq(m, mvar_type.clone(), v_type.clone())
        })?
    };
    if !ok {
        return Ok(false);
    }
    m.forall_telescope(mvar_type.clone(), false, |m, xs, body| {
        let t = m.infer_type(mk_app_n(v.clone(), xs))?;
        with_exact_instances_config(m, |m| def_eq(m, body, t))
    })
}

/// `synthInstanceTypedMVarAndUnify mvar v`.
fn synth_instance_typed_mvar_and_unify(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    v: &Expr,
) -> MetaResult<bool> {
    crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
        let id = mvar_id(mvar).expect("a metavariable").clone();
        if !crate::meta::synth_instance::exports::synth_pending_imp(m, id)? {
            if is_diagnostics_enabled(m) {
                let ty = m.infer_type(mvar.clone())?;
                trace(m, C_DIAGNOSTICS.get(), |_| {
                    Ok(m!(
                        "failure when assigning instance metavariable with type",
                        indent_expr(&ty),
                        "\nthe candidate value",
                        indent_expr(v),
                        "\nwas rejected and the instance could not be synthesized directly.\nWorkaround: `set_option backward.isDefEq.respectTransparency.instanceSearchTypes false`"
                    ))
                })?;
            }
            return Ok(false);
        }
        let inst = m.instantiate_mvars(mvar.clone());
        if def_eq(m, v.clone(), inst.clone())? {
            Ok(true)
        } else {
            if is_diagnostics_enabled(m) {
                let ty = m.infer_type(mvar.clone())?;
                trace(m, C_DIAGNOSTICS.get(), |_| {
                    Ok(m!(
                        "failure when assigning instance metavariable with type",
                        indent_expr(&ty),
                        "\nthe rejected candidate value",
                        indent_expr(v),
                        "\nis not definitionally equal to the synthesized instance",
                        indent_expr(&inst),
                        "\nWorkaround: `set_option backward.isDefEq.respectTransparency.instanceSearchTypes false`"
                    ))
                })?;
            }
            Ok(false)
        }
    })
}

/// `mvar.mvarId!.assign v`.
fn assign(m: &mut MetaM<'_>, mvar: &Expr, v: Expr) -> MetaResult<()> {
    lean::mvar_id_assign(m, mvar_id(mvar).expect("a metavariable").clone(), v)
}

/// `checkTypesAndAssign mvar v`.
fn check_types_and_assign(m: &mut MetaM<'_>, mvar: &Expr, v: &Expr) -> MetaResult<bool> {
    trace_node_before(
        m,
        C_CHECK_TYPES.get(),
        |m| {
            let tm = m.infer_type(mvar.clone())?;
            let tv = m.infer_type(v.clone())?;
            Ok(m!(
                "(",
                mvar.clone(),
                " : ",
                tm,
                ") := (",
                v.clone(),
                " : ",
                tv,
                ")"
            ))
        },
        |m| {
            let Some(id) = mvar_id(mvar).cloned() else {
                trace(m, C_CHECK_TYPES.get(), |_| Ok(m!("metavariable expected")))?;
                return Ok(false);
            };
            // The instance-typed path is v4.35's; v4.34 and earlier go straight to the type check
            // (spec 036 FR5).
            if true
                && is_instance_typed(m, &id)
                && flags(m) & FLAG_RESPECT_TRANSPARENCY_INSTANCE_SEARCH_TYPES != 0
            {
                let v = m.instantiate_mvars(v.clone());
                if spine_mvars_admissible(m, &v)? {
                    let mvar_type = m.infer_type(mvar.clone())?;
                    let v_type = m.infer_type(v.clone())?;
                    if check_types_for_instance_typed_mvar_assignment(m, &mvar_type, &v_type, &v)? {
                        assign(m, mvar, v)?;
                        return Ok(true);
                    }
                }
                return synth_instance_typed_mvar_and_unify(m, mvar, &v);
            }
            let mvar_type = m.infer_type(mvar.clone())?;
            let v_type = m.infer_type(v.clone())?;
            if respect_transparency_at_types(m) {
                with_implicit_config(m, |m| {
                    if def_eq(m, mvar_type.clone(), v_type.clone())? {
                        assign(m, mvar, v.clone())?;
                        return Ok(true);
                    }
                    if is_diagnostics_enabled(m) {
                        crate::meta::infer_type::with_infer_type_config(m, |m| {
                            if def_eq(m, mvar_type.clone(), v_type.clone())? {
                                trace(m, C_DIAGNOSTICS.get(), |_| {
                                    Ok(m!(
                                        "failure when assigning metavariable with type",
                                        indent_expr(&mvar_type),
                                        "\nwhich is not definitionally equal to",
                                        indent_expr(&v_type),
                                        "\nwhen using `.implicit` transparency, but it is with `.default`.\nWorkaround: `set_option backward.isDefEq.respectTransparency.types false`"
                                    ))
                                })?;
                            }
                            Ok(())
                        })?;
                    }
                    Ok(false)
                })
            } else {
                crate::meta::infer_type::with_infer_type_config(m, |m| {
                    if def_eq(m, mvar_type.clone(), v_type.clone())? {
                        assign(m, mvar, v.clone())?;
                        Ok(true)
                    } else {
                        Ok(false)
                    }
                })
            }
        },
    )
}

// ---------------------------------------------------------------------------------------------
// `mkLambdaFVarsWithLetDeps`.

fn decl_index(d: &LocalDecl) -> usize {
    nat_usize(&crate::data::vocab::local_context::index(d))
}

fn decl_is_let(d: &LocalDecl) -> bool {
    crate::data::vocab::local_context::is_let(d, false)
}

/// `mkLambdaFVarsWithLetDeps xs v`.
fn mk_lambda_fvars_with_let_deps(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    v: Expr,
) -> MetaResult<Option<Expr>> {
    let ys = if !has_let_decls_in_between(m, xs) {
        xs.to_vec()
    } else {
        add_let_deps(m, xs)?
    };
    let r = crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &expr_array(&ys),
        v,
        false,
        true,
        true,
        true,
        BinderInfo::Implicit,
    )?;
    Ok(Some(r))
}

fn has_let_decls_in_between(m: &MetaM<'_>, xs: &[Expr]) -> bool {
    if xs.len() <= 1 {
        return false;
    }
    let lctx = m.lctx().clone();
    let start = decl_index(&crate::data::vocab::local_context::get_fvar_bang(
        lctx.clone(),
        &xs[0],
    ));
    let stop = decl_index(&crate::data::vocab::local_context::get_fvar_bang(
        lctx.clone(),
        xs.last().expect("non-empty"),
    ));
    for i in start + 1..stop {
        if let Some(d) = crate::data::vocab::local_context::get_at_q(&lctx, &Nat::small(i)).get() {
            if decl_is_let(d) {
                return true;
            }
        }
    }
    false
}

/// `collectLetDeclsFrom e` (visiting `e` with `start` as the reader's index).
fn collect_let_decls_from(
    m: &mut MetaM<'_>,
    start: usize,
    s: &mut HashSet<FVarId>,
    e: &Expr,
) -> MetaResult<()> {
    let e = m.instantiate_mvars(e.clone());
    let mut visited: FxHashSet<usize> = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !visited.insert(e.as_obj().addr()) {
            continue;
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::Fvar { fvar_id } => {
                let d = m.get_fvar_decl(fvar_id)?;
                if decl_is_let(&d) && decl_index(&d) > start {
                    s.insert(d.fvar_id().clone());
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn add_let_deps(m: &mut MetaM<'_>, xs: &[Expr]) -> MetaResult<Vec<Expr>> {
    let lctx = m.lctx().clone();
    let start = decl_index(&crate::data::vocab::local_context::get_fvar_bang(
        lctx.clone(),
        &xs[0],
    ));
    let stop = decl_index(&crate::data::vocab::local_context::get_fvar_bang(
        lctx.clone(),
        xs.last().expect("non-empty"),
    ));
    let mut s: HashSet<FVarId> = xs.iter().map(|x| x.fvar_id().clone()).collect();
    // `collectLetDepsAux stop`: from `stop` down to `start + 1`.
    let mut i = stop;
    while i > start {
        if let Some(d) =
            crate::data::vocab::local_context::get_at_q(&m.lctx().clone(), &Nat::small(i))
                .get()
                .cloned()
        {
            if s.contains(d.fvar_id()) {
                collect_let_decls_from(m, start, &mut s, d.type_())?;
                if let Some(v) = crate::data::vocab::local_context::value_q(&d, false).get() {
                    collect_let_decls_from(m, start, &mut s, v)?;
                }
            }
        }
        i -= 1;
    }
    let mut ys = Vec::new();
    for i in start..=stop {
        if let Some(d) = crate::data::vocab::local_context::get_at_q(&lctx, &Nat::small(i)).get() {
            if s.contains(d.fvar_id()) {
                ys.push(crate::data::vocab::local_context::to_expr(d.clone()));
            }
        }
    }
    Ok(ys)
}

/// `mkAuxMVarFor mvarId lctx localInsts type numScopeArgs` (Lean v4.38, lean4#15776): like
/// `mkAuxMVar`, inheriting the `instanceTyped` mark of `mvarId`.
fn mk_aux_mvar_for(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    num_scope_args: Nat,
) -> MetaResult<Expr> {
    let new_mvar = mk_aux_mvar(m, lctx, local_insts, ty, num_scope_args);
    if is_instance_typed(m, mvar_id)
        && let Some(new_id) = super::expr_def_eq::mvar_id(&new_mvar).cloned()
    {
        lean::mvar_id_mark_instance_typed(m, new_id)?;
    }
    Ok(new_mvar)
}

/// `mkAuxMVar lctx localInsts type numScopeArgs`.
fn mk_aux_mvar(
    m: &mut MetaM<'_>,
    lctx: LocalContext,
    local_insts: LArray<LocalInstance>,
    ty: Expr,
    num_scope_args: Nat,
) -> Expr {
    crate::meta::meta_basic::mk_fresh_expr_mvar_at(
        m,
        lctx,
        local_insts,
        ty,
        0,
        Name::anonymous(),
        num_scope_args,
    )
}

// ---------------------------------------------------------------------------------------------
// `CheckAssignment`.

/// Why a `CheckAssignment` check gave up (its two internal exceptions).
enum CheckFail {
    /// `checkAssignmentExceptionId`.
    Check,
    /// `outOfScopeExceptionId`.
    OutOfScope,
    /// Any other exception.
    Ex(Exception),
}

impl From<Exception> for CheckFail {
    fn from(e: Exception) -> Self {
        CheckFail::Ex(e)
    }
}

type CheckResult<T> = Result<T, CheckFail>;

/// An expression up to `Expr.equal` (`ExprStructMap`'s key).
struct StructEq(Expr);

impl PartialEq for StructEq {
    fn eq(&self, o: &Self) -> bool {
        self.0.as_obj().addr() == o.0.as_obj().addr()
            || slean_leanobj::expr_eq::expr_equal(&self.0, &o.0)
    }
}
impl Eq for StructEq {}
impl std::hash::Hash for StructEq {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
    }
}

struct CheckCtx {
    mvar_id: MVarId,
    mvar_decl: MetavarDecl,
    fvars: Vec<Expr>,
    has_ctx_locals: bool,
    rhs: Expr,
}

struct Checker<'c> {
    ctx: &'c CheckCtx,
    cache: HashMap<StructEq, Expr>,
}

impl Checker<'_> {
    fn add_assignment_info(&self, msg: MessageData) -> MessageData {
        m!(
            msg,
            " @ ",
            Expr::mvar(self.ctx.mvar_id.clone()),
            " ",
            msg_exprs(&self.ctx.fvars),
            " := ",
            self.ctx.rhs.clone()
        )
    }

    fn check_fvar(&mut self, m: &mut MetaM<'_>, fvar: &Expr) -> CheckResult<Expr> {
        if crate::meta::meta_basic::lctx_contains_fvar(self.ctx.mvar_decl.lctx(), fvar) {
            return Ok(fvar.clone());
        }
        let found = crate::data::vocab::local_context::find_fvar_q(m.lctx().clone(), fvar)
            .get()
            .cloned();
        if let Some(d) = found {
            if let lean_types::lean::local_context::LocalDeclView::Ldecl {
                value,
                nondep: false,
                ..
            } = d.view()
            {
                let v = value.clone();
                return self.check(m, &v);
            }
        }
        if self.ctx.fvars.iter().any(|x| x == fvar) {
            return Ok(fvar.clone());
        }
        let info = self.add_assignment_info(m!(fvar.clone()));
        trace(m, C_OUT_OF_SCOPE.get(), |_| Ok(info))?;
        Err(CheckFail::OutOfScope)
    }

    fn check_mvar(&mut self, m: &mut MetaM<'_>, mvar: &Expr) -> CheckResult<Expr> {
        let id = mvar_id(mvar).expect("a metavariable").clone();
        if id == self.ctx.mvar_id {
            let info = self.add_assignment_info(m!("occurs check failed"));
            trace(m, C_OCCURS.get(), |_| Ok(info))?;
            return Err(CheckFail::Check);
        }
        if let Some(v) = m.get_expr_mvar_assignment(&id) {
            return self.check(m, &v);
        }
        let Some(mvar_decl) = crate::meta::meta_basic::mvar_id_find_decl_q(m, &id) else {
            return Err(CheckFail::Ex(throw_unknown_mvar::<()>(m, &id).unwrap_err()));
        };
        if self.ctx.has_ctx_locals {
            return Err(CheckFail::Check);
        }
        if let Some(d) = get_delayed(m, &id) {
            if !occurs_check(
                m,
                &self.ctx.mvar_id,
                &Expr::mvar(d.mvar_id_pending().clone()),
            ) {
                let info = self.add_assignment_info(m!("occurs check failed"));
                trace(m, C_OCCURS.get(), |_| Ok(info))?;
                return Err(CheckFail::Check);
            }
        }
        let fvars = expr_array(&self.ctx.fvars);
        if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
            mvar_decl.lctx(),
            self.ctx.mvar_decl.lctx(),
            &fvars,
        ) {
            return Ok(mvar.clone());
        }
        let depth_differs = m.with_mctx_ref(|mctx| mvar_decl.depth() != mctx.depth());
        if depth_differs
            || crate::data::vocab::metavar_context::metavar_kind_is_synthetic_opaque(
                lean_types::lean::metavar_context::MetavarKind::from_repr(mvar_decl.kind() as u8),
            )
        {
            let info = self.add_assignment_info(m!(Expr::mvar(id.clone())));
            trace(m, C_READ_ONLY.get(), |_| Ok(info))?;
            return Err(CheckFail::Check);
        }
        let cfg = m.config_ref();
        if !(cfg.ctx_approx()
            && crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                self.ctx.mvar_decl.lctx(),
                mvar_decl.lctx(),
                &LArray::new(),
            ))
        {
            let info = self.add_assignment_info(m!(Expr::mvar(id.clone())));
            trace(m, C_READ_ONLY.get(), |_| Ok(info))?;
            return Err(CheckFail::Check);
        }
        let mut to_erase: Vec<FVarId> = Vec::new();
        let decls = local_decls(mvar_decl.lctx());
        for d in decls {
            let fid = d.fvar_id().clone();
            if crate::meta::meta_basic::lctx_contains(self.ctx.mvar_decl.lctx(), &fid) {
                continue;
            }
            if self.ctx.fvars.iter().any(|x| x.fvar_id() == &fid) {
                if find_local_decl_depends_on(m, &d, &to_erase)? {
                    to_erase.push(fid);
                }
            } else {
                to_erase.push(fid);
            }
        }
        let mut lctx = mvar_decl.lctx().clone();
        for f in &to_erase {
            lctx = crate::data::vocab::local_context::erase(lctx, f);
        }
        // `mvarDecl.localInstances.eraseAll toErase.contains`.
        let local_insts: Vec<LocalInstance> =
            crate::data::vocab::metavar_context::local_instances_erase_all(
                mvar_decl.local_instances(),
                |f| to_erase.contains(f),
            )
            .iter()
            .cloned()
            .collect();
        let mvar_type = self.check(m, mvar_decl.r#type())?;
        let new_mvar = mk_aux_mvar_for(
            m,
            &id,
            lctx,
            LArray::from_vec(local_insts),
            mvar_type,
            mvar_decl.num_scope_args().clone(),
        )?;
        lean::mvar_id_assign(m, id, new_mvar.clone())?;
        Ok(new_mvar)
    }

    fn check_app(&mut self, m: &mut MetaM<'_>, e: &Expr) -> CheckResult<Expr> {
        let f = e.get_app_fn().clone();
        let args = e.get_app_args();
        let cfg = m.config_ref();
        if f.is_mvar()
            && cfg.ctx_approx()
            && args
                .iter()
                .all(|a| matches!(a.view(), ExprView::Fvar { .. }))
        {
            let f = self.check(m, &f)?;
            let mut out = Vec::with_capacity(args.len());
            let mut failed = None;
            for a in &args {
                match self.check(m, a) {
                    Ok(a) => out.push(a),
                    Err(CheckFail::OutOfScope) => {
                        failed = Some(CheckFail::OutOfScope);
                        break;
                    }
                    Err(e) => return Err(e),
                }
            }
            let Some(ex) = failed else {
                return Ok(mk_app_n(f, &out));
            };
            let Some(fid) = mvar_id(&f).cloned() else {
                return Err(ex);
            };
            if get_delayed(m, &fid).is_some() {
                return Err(ex);
            }
            let e_type = m.infer_type(e.clone())?;
            let mvar_type = self.check(m, &e_type)?;
            let new_mvar = mk_aux_mvar_for(
                m,
                &fid,
                self.ctx.mvar_decl.lctx().clone(),
                self.ctx.mvar_decl.local_instances().clone(),
                mvar_type,
                Nat::small(0),
            )?;
            if assign_to_const_fun(m, &f, args.len(), &new_mvar)? {
                Ok(new_mvar)
            } else {
                Err(ex)
            }
        } else {
            let f = self.check(m, &f)?;
            let mut out = Vec::with_capacity(args.len());
            for a in &args {
                out.push(self.check(m, a)?);
            }
            Ok(mk_app_n(f, &out))
        }
    }

    fn check(&mut self, m: &mut MetaM<'_>, e: &Expr) -> CheckResult<Expr> {
        if !e.has_expr_mvar() && !e.has_fvar() {
            return Ok(e.clone());
        }
        let key = StructEq(e.clone());
        if let Some(r) = self.cache.get(&key) {
            return Ok(r.clone());
        }
        let r = match e.view() {
            ExprView::Mdata { expr, .. } => {
                let b = self.check(m, expr)?;
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let s = self.check(m, r#struct)?;
                e.update_proj(s)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.check(m, binder_type)?;
                let b = self.check(m, body)?;
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.check(m, binder_type)?;
                let b = self.check(m, body)?;
                e.update_forall(d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.check(m, r#type)?;
                let v = self.check(m, value)?;
                let b = self.check(m, body)?;
                e.update_let(t, v, b)
            }
            ExprView::Bvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Const { .. }
            | ExprView::Lit { .. } => e.clone(),
            ExprView::Fvar { .. } => self.check_fvar(m, e)?,
            ExprView::Mvar { .. } => self.check_mvar(m, e)?,
            ExprView::App { .. } => match self.check_app(m, e) {
                Ok(r) => r,
                Err(CheckFail::Check | CheckFail::OutOfScope)
                    if crate::data::vocab::expr2::is_head_beta_target(e, false) =>
                {
                    self.check_app(m, &crate::data::vocab::expr2::head_beta(e.clone()))?
                }
                Err(err) => return Err(err),
            },
            _ => unreachable!("Expr: a constructor"),
        };
        self.cache.insert(key, r.clone());
        Ok(r)
    }
}

fn throw_unknown_mvar<T>(m: &mut MetaM<'_>, id: &MVarId) -> MetaResult<T> {
    lean::throw_error_meta(m, m!("unknown metavariable '?", id.name().clone(), "'"))
}

/// The declarations of `lctx`, in order.
pub(crate) fn local_decls(lctx: &LocalContext) -> Vec<LocalDecl> {
    let n = nat_usize(&crate::data::vocab::local_context::num_indices(
        lctx.clone(),
    ));
    let mut out = Vec::new();
    for i in 0..n {
        if let Some(d) = crate::data::vocab::local_context::get_at_q(lctx, &Nat::small(i)).get() {
            out.push(d.clone());
        }
    }
    out
}

/// `DependsOn.State.visited`: the expressions the walk met, by address, each kept alive until the
/// walk ends. The walk instantiates metavariable-headed applications (fresh terms, freed when their
/// visit returns) and reads assignments that `instantiateMVars` may replace in the metavariable
/// context; an address in a bare set could then be reused by a later, different term, which the
/// walk would skip as visited and miss its free variables (Lean's `ExprSet` compares
/// structurally). `subst` decided a goal did not depend on its equation that way and built a
/// non-dependent motive the kernel rejected (spec 001 FR1, tests/lean/tactic/subst_dep_elim.lean).
#[derive(Default)]
struct Visited {
    addrs: FxHashSet<usize>,
    keep: Vec<Expr>,
}

impl Visited {
    /// Whether `e` is new (and, if so, records it).
    fn insert(&mut self, e: &Expr) -> bool {
        if self.addrs.insert(e.as_obj().addr()) {
            self.keep.push(e.clone());
            true
        } else {
            false
        }
    }
}

/// `findLocalDeclDependsOn localDecl (toErase.contains ·)` (with `generalizeNondepLet := true`:
/// the value of a nondependent `let` is not visited).
pub(crate) fn find_local_decl_depends_on(
    m: &mut MetaM<'_>,
    d: &LocalDecl,
    to_erase: &[FVarId],
) -> MetaResult<bool> {
    let mut visited = Visited::default();
    if depends_on_main(m, d.type_(), to_erase, &mut visited)? {
        return Ok(true);
    }
    match crate::data::vocab::local_context::value_q(d, false).get() {
        Some(v) => depends_on_main(m, v, to_erase, &mut visited),
        None => Ok(false),
    }
}

/// `dependsOn e fvarId` (`exprDependsOn`: `findExprDependsOn e (fvarId == ·)`).
pub fn expr_depends_on(m: &mut MetaM<'_>, e: &Expr, fvar_id: &FVarId) -> MetaResult<bool> {
    depends_on_main(m, e, std::slice::from_ref(fvar_id), &mut Visited::default())
}

/// `DependsOn.main pf (fun _ => false) e` with `pf := (toErase.contains ·)`; instantiating
/// metavariable-headed applications updates the metavariable context, as `findExprDependsOn`'s
/// `setMCtx` does.
fn depends_on_main(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    if !e.has_fvar() && !e.has_mvar() {
        return Ok(false);
    }
    depends_on_visit(m, e, to_erase, visited)
}

fn depends_on_visit(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    if !e.has_mvar() && !e.has_fvar() {
        return Ok(false);
    }
    if !visited.insert(e) {
        return Ok(false);
    }
    depends_on_visit_main(m, e, to_erase, visited)
}

fn depends_on_visit_app(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    match e.view() {
        ExprView::App { r#fn, arg } => Ok(depends_on_visit_app(m, r#fn, to_erase, visited)?
            || depends_on_visit(m, arg, to_erase, visited)?),
        _ => depends_on_visit(m, e, to_erase, visited),
    }
}

fn depends_on_visit_main(
    m: &mut MetaM<'_>,
    e: &Expr,
    to_erase: &[FVarId],
    visited: &mut Visited,
) -> MetaResult<bool> {
    match e.view() {
        ExprView::Proj { r#struct, .. } => depends_on_visit(m, r#struct, to_erase, visited),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => Ok(depends_on_visit(m, binder_type, to_erase, visited)?
            || depends_on_visit(m, body, to_erase, visited)?),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => Ok(depends_on_visit(m, r#type, to_erase, visited)?
            || depends_on_visit(m, value, to_erase, visited)?
            || depends_on_visit(m, body, to_erase, visited)?),
        ExprView::Mdata { expr, .. } => depends_on_visit(m, expr, to_erase, visited),
        ExprView::App { .. } => {
            let f = e.get_app_fn().clone();
            if f.is_mvar() {
                let e2 = m.instantiate_mvars(e.clone());
                if e2.get_app_fn() != &f {
                    depends_on_visit_main(m, &e2, to_erase, visited)
                } else {
                    depends_on_visit_app(m, e, to_erase, visited)
                }
            } else {
                depends_on_visit_app(m, e, to_erase, visited)
            }
        }
        ExprView::Mvar { mvar_id } => match m.get_expr_mvar_assignment(mvar_id) {
            Some(a) => depends_on_visit(m, &a, to_erase, visited),
            None => {
                // `(← getMCtx).getDecl mvarId |>.lctx`: an unknown metavariable has Lean's
                // `panic!` default, an empty local context.
                Ok(
                    match crate::meta::meta_basic::mvar_id_find_decl_q(m, mvar_id) {
                        Some(decl) => local_decls(decl.lctx())
                            .iter()
                            .any(|d| to_erase.contains(d.fvar_id())),
                        None => false,
                    },
                )
            }
        },
        ExprView::Fvar { fvar_id } => Ok(to_erase.contains(fvar_id)),
        _ => Ok(false),
    }
}

/// `CheckAssignment.run (check v) mvarId fvars hasCtxLocals v` (`checkAssignmentAux`).
fn check_assignment_aux(
    m: &mut MetaM<'_>,
    id: &MVarId,
    fvars: &[Expr],
    has_ctx_locals: bool,
    v: &Expr,
) -> MetaResult<Option<Expr>> {
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, id)?;
    let ctx = CheckCtx {
        mvar_id: id.clone(),
        mvar_decl,
        fvars: fvars.to_vec(),
        has_ctx_locals,
        rhs: v.clone(),
    };
    let mut ch = Checker {
        ctx: &ctx,
        cache: HashMap::new(),
    };
    let r = ch.check(m, v);
    charge_visited(ch.cache.len());
    match r {
        Ok(e) => Ok(Some(e)),
        Err(CheckFail::Check | CheckFail::OutOfScope) => Ok(None),
        Err(CheckFail::Ex(e)) => Err(e),
    }
}

/// `assignToConstFun mvar numArgs newMVar`.
fn assign_to_const_fun(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    num_args: usize,
    new_mvar: &Expr,
) -> MetaResult<bool> {
    let mvar_type = m.infer_type(mvar.clone())?;
    m.forall_telescope_reducing_aux(mvar_type, Some(num_args), false, false, |m, xs, _| {
        if xs.len() != num_args {
            return Ok(false);
        }
        let Some(v) = mk_lambda_fvars_with_let_deps(m, xs, new_mvar.clone())? else {
            return Ok(false);
        };
        let Some(v) =
            check_assignment_aux(m, mvar_id(mvar).expect("a metavariable"), &[], false, &v)?
        else {
            return Ok(false);
        };
        check_types_and_assign(m, mvar, &v)
    })
}

/// `CheckAssignmentQuick.check hasCtxLocals mctx lctx mvarDecl mvarId fvars e`.
fn check_assignment_quick(
    has_ctx_locals: bool,
    mctx: &MetavarContext,
    lctx: &LocalContext,
    mvar_decl: &MetavarDecl,
    id: &MVarId,
    fvars: &[Expr],
    e: &Expr,
) -> bool {
    if !e.has_expr_mvar() && !e.has_fvar() {
        return true;
    }
    let mut visited: FxHashSet<usize> = FxHashSet::default();
    let fvars_arr = expr_array(fvars);
    let r = quick_visit(
        has_ctx_locals,
        mctx,
        lctx,
        mvar_decl,
        id,
        fvars,
        &fvars_arr,
        e,
        &mut visited,
    );
    charge_visited(visited.len());
    r
}

/// spec 001 FR5: the heartbeats of a walk Lean runs in `StateM` over a hash set or map of the
/// nodes it has seen (`PtrSet Expr` in `CheckAssignmentQuick` and `typeOccursCheck`, `ExprSet` in
/// `occursCheck`, `CheckAssignment`'s `ExprStructMap` cache), which the Rust walk keeps in a Rust
/// set and does not allocate for: each node Lean records costs it at least two small objects (the
/// bucket's `AssocList.cons` and the visit's `(result, state)` pair), so `n` recorded nodes charge
/// `2 n`. Without it, a search whose terms grow (a doomed `synthInstance` building ever deeper
/// coercion types) ran several times more steps than Lean before `synthInstance.maxHeartbeats`
/// stopped it, each step costlier than the last.
fn charge_visited(n: usize) {
    slean_leanobj::abi::add_heartbeats(2 * n as u64);
}

#[allow(clippy::too_many_arguments)]
fn quick_visit(
    has_ctx_locals: bool,
    mctx: &MetavarContext,
    lctx: &LocalContext,
    mvar_decl: &MetavarDecl,
    id: &MVarId,
    fvars: &[Expr],
    fvars_arr: &LArray<Expr>,
    e: &Expr,
    visited: &mut FxHashSet<usize>,
) -> bool {
    if !e.has_expr_mvar() && !e.has_fvar() {
        return true;
    }
    if !visited.insert(e.as_obj().addr()) {
        return true;
    }
    let v = |x: &Expr, visited: &mut FxHashSet<usize>| {
        quick_visit(
            has_ctx_locals,
            mctx,
            lctx,
            mvar_decl,
            id,
            fvars,
            fvars_arr,
            x,
            visited,
        )
    };
    match e.view() {
        ExprView::Mdata { expr, .. } => v(expr, visited),
        ExprView::Proj { r#struct, .. } => v(r#struct, visited),
        ExprView::App { r#fn, arg } => v(r#fn, visited) && v(arg, visited),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => v(binder_type, visited) && v(body, visited),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => v(r#type, visited) && v(value, visited) && v(body, visited),
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => true,
        ExprView::Fvar { fvar_id } => {
            if crate::meta::meta_basic::lctx_contains(mvar_decl.lctx(), fvar_id) {
                return true;
            }
            if let Some(d) = crate::meta::meta_basic::lctx_find(&lctx, fvar_id) {
                if matches!(
                    d.view(),
                    lean_types::lean::local_context::LocalDeclView::Ldecl { nondep: false, .. }
                ) {
                    return false;
                }
            }
            fvars.iter().any(|x| x.fvar_id() == fvar_id)
        }
        ExprView::Mvar { mvar_id: id2 } => {
            if crate::meta::meta_basic::mctx_expr_assignment(mctx, id2).is_some() {
                return false;
            }
            if id2 == id {
                return false;
            }
            let Some(d2) = lean::metavar_context_find_decl_q(mctx, id2) else {
                return false;
            };
            if has_ctx_locals {
                return false;
            }
            if !crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                d2.lctx(),
                mvar_decl.lctx(),
                fvars_arr,
            ) {
                return false;
            }
            crate::meta::meta_basic::mctx_delayed_assignment(mctx, id2).is_none()
        }
        _ => unreachable!("Expr: a constructor"),
    }
}

/// `occursCheck mvarId e` (Lean.Util.OccursCheck): whether `e` does not mention `mvarId`,
/// through assignments and delayed assignments.
pub fn occurs_check(m: &MetaM<'_>, id: &MVarId, e: &Expr) -> bool {
    if !e.has_expr_mvar() {
        return true;
    }
    m.with_mctx_ref(|mctx| occurs_check_in(mctx, id, e))
}

fn occurs_check_in(mctx: &MetavarContext, id: &MVarId, e: &Expr) -> bool {
    let mut visited: HashSet<StructEq> = HashSet::new();
    let r = occurs_check_walk(mctx, id, e, &mut visited);
    charge_visited(visited.len());
    r
}

/// `occursCheck`'s walk, recording the nodes it meets in `visited`.
fn occurs_check_walk(
    mctx: &MetavarContext,
    id: &MVarId,
    e: &Expr,
    visited: &mut HashSet<StructEq>,
) -> bool {
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if !e.has_expr_mvar() {
            continue;
        }
        if !visited.insert(StructEq(e.clone())) {
            continue;
        }
        match e.view() {
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Mvar { mvar_id } => {
                let mut cur = mvar_id.clone();
                loop {
                    if &cur == id {
                        return false;
                    }
                    if let Some(v) = crate::meta::meta_basic::mctx_expr_assignment(mctx, &cur) {
                        stack.push(v.clone());
                        break;
                    }
                    match crate::meta::meta_basic::mctx_delayed_assignment(mctx, &cur) {
                        Some(d) => cur = d.mvar_id_pending().clone(),
                        None => break,
                    }
                }
            }
            _ => {}
        }
    }
    true
}

/// `typeOccursCheck mctx mvarId v`.
fn type_occurs_check(mctx: &MetavarContext, id: &MVarId, v: &Expr) -> bool {
    if !v.has_expr_mvar() {
        return true;
    }
    let mut visited: FxHashSet<usize> = FxHashSet::default();
    let r = type_occurs_check_walk(mctx, id, v, &mut visited);
    charge_visited(visited.len());
    r
}

/// `typeOccursCheckImp.visit`'s walk, recording the nodes it meets in `visited`.
fn type_occurs_check_walk(
    mctx: &MetavarContext,
    id: &MVarId,
    v: &Expr,
    visited: &mut FxHashSet<usize>,
) -> bool {
    let mut stack = vec![v.clone()];
    while let Some(e) = stack.pop() {
        if !e.has_expr_mvar() {
            continue;
        }
        if !visited.insert(e.as_obj().addr()) {
            continue;
        }
        match e.view() {
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mvar { mvar_id: id2 } => match lean::metavar_context_find_decl_q(mctx, id2) {
                Some(d) => {
                    if !occurs_check_in(mctx, id, d.r#type()) {
                        return false;
                    }
                }
                None => return false,
            },
            _ => {}
        }
    }
    true
}

/// `checkAssignment mvarId fvars v`.
pub fn check_assignment(
    m: &mut MetaM<'_>,
    id: &MVarId,
    fvars: &[Expr],
    v: &Expr,
) -> MetaResult<Option<Expr>> {
    for fvar in fvars {
        let t = m.infer_type(fvar.clone())?;
        if !occurs_check(m, id, &t) {
            return Ok(None);
        }
    }
    if !v.has_expr_mvar() && !v.has_fvar() {
        return Ok(Some(v.clone()));
    }
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, id)?;
    let has_ctx_locals = fvars
        .iter()
        .any(|f| crate::meta::meta_basic::lctx_contains_fvar(mvar_decl.lctx(), f));
    let lctx = m.lctx().clone();
    let quick = m.with_mctx_ref(|mctx| {
        check_assignment_quick(has_ctx_locals, mctx, &lctx, &mvar_decl, id, fvars, v)
    });
    let v = if quick {
        v.clone()
    } else {
        let vi = m.instantiate_mvars(v.clone());
        match check_assignment_aux(m, id, fvars, has_ctx_locals, &vi)? {
            Some(v) => v,
            None => return Ok(None),
        }
    };
    if !m.with_mctx_ref(|mctx| type_occurs_check(mctx, id, &v)) {
        return Ok(None);
    }
    Ok(Some(v))
}

/// `checkedAssignImpl mvarId val` (`@[export lean_checked_assign]`).
pub fn checked_assign_impl(m: &mut MetaM<'_>, id: MVarId, val: Expr) -> MetaResult<bool> {
    match check_assignment(m, &id, &[], &val)? {
        Some(v) => {
            lean::mvar_id_assign(m, id, v)?;
            Ok(true)
        }
        None => Ok(false),
    }
}

// ---------------------------------------------------------------------------------------------
// Assignments.

/// `processAssignmentFOApproxAux mvar args v`.
fn process_assignment_fo_approx_aux(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    args: &[Expr],
    v: &Expr,
) -> MetaResult<bool> {
    match v.view() {
        ExprView::Mdata { expr, .. } => process_assignment_fo_approx_aux(m, mvar, args, expr),
        ExprView::App { r#fn, arg } => {
            if args.is_empty() {
                Ok(false)
            } else {
                Ok(def_eq(m, args[args.len() - 1].clone(), arg.clone())?
                    && def_eq(
                        m,
                        lean::mk_app_range(mvar.clone(), 0, args.len() - 1, args),
                        r#fn.clone(),
                    )?)
            }
        }
        _ => Ok(false),
    }
}

/// `processAssignmentFOApprox mvar args v`.
fn process_assignment_fo_approx(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    args: &[Expr],
    v: &Expr,
) -> MetaResult<bool> {
    let mut v = v.clone();
    loop {
        if !m.config_ref().fo_approx() {
            return Ok(false);
        }
        trace(m, C_FO_APPROX.get(), |_| {
            Ok(m!(mvar.clone(), " ", msg_exprs(args), " := ", v.clone()))
        })?;
        let v2 = crate::data::vocab::expr2::head_beta(v.clone());
        if crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
            process_assignment_fo_approx_aux(m, mvar, args, &v2)
        })? {
            return Ok(true);
        }
        match crate::meta::whnf::unfold_definition_q(m, &v2, false)? {
            None => return Ok(false),
            Some(v3) => v = v3,
        }
    }
}

/// `simpAssignmentArg arg`.
fn simp_assignment_arg(m: &mut MetaM<'_>, arg: &Expr) -> MetaResult<Expr> {
    let mut e = if arg.get_app_fn().has_expr_mvar() {
        m.instantiate_mvars(arg.clone())
    } else {
        arg.clone()
    };
    loop {
        match e.view() {
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                e = b;
            }
            ExprView::Fvar { fvar_id } => {
                let d = m.get_fvar_decl(fvar_id)?;
                match crate::data::vocab::local_context::value_q(&d, false).get() {
                    Some(v) => e = v.clone(),
                    None => return Ok(e),
                }
            }
            _ => return Ok(e),
        }
    }
}

/// `assignConst mvar numArgs v`.
fn assign_const(m: &mut MetaM<'_>, mvar: &Expr, num_args: usize, v: &Expr) -> MetaResult<bool> {
    let id = mvar_id(mvar).expect("a metavariable").clone();
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, &id)?;
    m.forall_telescope_reducing_aux(
        mvar_decl.r#type().clone(),
        Some(num_args),
        false,
        false,
        |m, xs, _| {
            if xs.len() != num_args {
                return Ok(false);
            }
            let Some(v) = mk_lambda_fvars_with_let_deps(m, xs, v.clone())? else {
                return Ok(false);
            };
            match check_assignment(m, &id, &[], &v)? {
                None => Ok(false),
                Some(v) => {
                    trace(m, C_CONST_APPROX.get(), |_| {
                        Ok(m!(mvar.clone(), " := ", v.clone()))
                    })?;
                    check_types_and_assign(m, mvar, &v)
                }
            }
        },
    )
}

/// `processConstApprox mvar args patternVarPrefix v`.
fn process_const_approx(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    args: &[Expr],
    pattern_var_prefix: usize,
    v: &Expr,
) -> MetaResult<bool> {
    trace(m, C_CONST_APPROX.get(), |_| {
        Ok(m!(mvar.clone(), " ", msg_exprs(args), " := ", v.clone()))
    })?;
    let cfg = m.config_ref();
    let id = mvar_id(mvar).expect("a metavariable").clone();
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, &id)?;
    let num_args = args.len();
    if nat_usize(mvar_decl.num_scope_args()) != num_args && !cfg.const_approx() {
        return Ok(false);
    }
    if pattern_var_prefix == 0 {
        return assign_const(m, mvar, num_args, v);
    }
    let args_prefix: Vec<Expr> = args[..pattern_var_prefix.min(args.len())].to_vec();
    let ty = crate::meta::basic_misc::exports::instantiate_forall(
        m,
        mvar_decl.r#type().clone(),
        &expr_array(&args_prefix),
    )?;
    let suffix_size = num_args - args_prefix.len();
    let orig_v = v;
    m.forall_telescope_reducing_aux(ty, Some(suffix_size), false, false, |m, xs, _| {
        if xs.len() != suffix_size {
            return assign_const(m, mvar, num_args, v);
        }
        let Some(v) = mk_lambda_fvars_with_let_deps(m, xs, v.clone())? else {
            return assign_const(m, mvar, num_args, v);
        };
        const_approx_go(
            m,
            mvar,
            &mvar_decl,
            &id,
            orig_v,
            args.len(),
            args_prefix.clone(),
            v,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn const_approx_go(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    mvar_decl: &MetavarDecl,
    id: &MVarId,
    orig_v: &Expr,
    num_args: usize,
    args_prefix: Vec<Expr>,
    v: Expr,
) -> MetaResult<bool> {
    trace(m, C_IS_DEF_EQ.get(), |_| {
        Ok(m!(
            "processConstApprox.go ",
            mvar.clone(),
            " ",
            msg_exprs(&args_prefix),
            " := ",
            v.clone()
        ))
    })?;
    // `defaultCase` assigns the original `v` (`assignConst mvar args.size v`).
    let cont = |m: &mut MetaM<'_>| -> MetaResult<bool> {
        if args_prefix.is_empty() {
            return assign_const(m, mvar, num_args, orig_v);
        }
        let last = args_prefix[args_prefix.len() - 1].clone();
        let Some(v2) = mk_lambda_fvars_with_let_deps(m, &[last], v.clone())? else {
            return assign_const(m, mvar, num_args, orig_v);
        };
        const_approx_go(
            m,
            mvar,
            mvar_decl,
            id,
            orig_v,
            num_args,
            args_prefix[..args_prefix.len() - 1].to_vec(),
            v2,
        )
    };
    match check_assignment(m, id, &args_prefix, &v)? {
        None => cont(m),
        Some(v_new) => {
            let Some(v_new) = mk_lambda_fvars_with_let_deps(m, &args_prefix, v_new)? else {
                return cont(m);
            };
            if args_prefix
                .iter()
                .any(|a| crate::meta::meta_basic::lctx_contains_fvar(mvar_decl.lctx(), a))
            {
                if crate::meta::check::exports::is_type_correct(m, v_new.clone())?
                    && check_types_and_assign(m, mvar, &v_new)?
                {
                    return Ok(true);
                }
                cont(m)
            } else {
                if check_types_and_assign(m, mvar, &v_new)? {
                    return Ok(true);
                }
                cont(m)
            }
        }
    }
}

/// `processAssignment mvarApp v`.
fn process_assignment(m: &mut MetaM<'_>, mvar_app: &Expr, v: &Expr) -> MetaResult<bool> {
    trace_node_before(
        m,
        C_ASSIGN.get(),
        |_| Ok(m!(mvar_app.clone(), " := ", v.clone())),
        |m| {
            let mvar = mvar_app.get_app_fn().clone();
            let id = mvar_id(&mvar).expect("a metavariable").clone();
            let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, &id)?;
            let mut args = mvar_app.get_app_args();
            let mut i = 0;
            let use_fo_approx = |m: &mut MetaM<'_>, args: &[Expr], i: usize| -> MetaResult<bool> {
                Ok(process_assignment_fo_approx(m, &mvar, args, v)?
                    || process_const_approx(m, &mvar, args, i, v)?)
            };
            loop {
                let cfg = m.config_ref();
                if i < args.len() {
                    let arg = simp_assignment_arg(m, &args[i])?;
                    args[i] = arg.clone();
                    match arg.view() {
                        ExprView::Fvar { fvar_id } => {
                            if args[..i].iter().any(|p| p == &arg) {
                                return use_fo_approx(m, &args, i);
                            } else if crate::meta::meta_basic::lctx_contains(
                                mvar_decl.lctx(),
                                fvar_id,
                            ) && !cfg.quasi_pattern_approx()
                            {
                                return use_fo_approx(m, &args, i);
                            } else {
                                i += 1;
                            }
                        }
                        _ => return use_fo_approx(m, &args, i),
                    }
                } else {
                    let v = m.instantiate_mvars(v.clone());
                    if v.get_app_fn() == &mvar {
                        return use_fo_approx(m, &args, i);
                    }
                    match check_assignment(m, &id, &args, &v)? {
                        None => return use_fo_approx(m, &args, i),
                        Some(v) => {
                            trace(m, C_BEFORE_MK_LAMBDA.get(), |_| {
                                Ok(m!(mvar.clone(), " ", msg_exprs(&args), " := ", v.clone()))
                            })?;
                            let Some(v) = mk_lambda_fvars_with_let_deps(m, &args, v)? else {
                                return Ok(false);
                            };
                            if args.iter().any(|a| {
                                crate::meta::meta_basic::lctx_contains_fvar(mvar_decl.lctx(), a)
                            }) {
                                if crate::meta::check::exports::is_type_correct(m, v.clone())? {
                                    return check_types_and_assign(m, &mvar, &v);
                                }
                                trace(m, C_TYPE_ERROR.get(), |_| {
                                    Ok(m!(mvar.clone(), " := ", v.clone()))
                                })?;
                                return use_fo_approx(m, &args, i);
                            }
                            return check_types_and_assign(m, &mvar, &v);
                        }
                    }
                }
            }
        },
    )
}

/// `processAssignment' mvarApp v`.
fn process_assignment_prime(m: &mut MetaM<'_>, mvar_app: &Expr, v: &Expr) -> MetaResult<bool> {
    if process_assignment(m, mvar_app, v)? {
        return Ok(true);
    }
    let v_new = m.whnf(v.clone())?;
    if &v_new != v {
        if mvar_app == &v_new {
            Ok(true)
        } else {
            process_assignment(m, mvar_app, &v_new)
        }
    } else {
        Ok(false)
    }
}

// ---------------------------------------------------------------------------------------------
// Lazy delta reduction.

/// `isDeltaCandidate? t`.
fn is_delta_candidate_q(m: &mut MetaM<'_>, t: &Expr) -> MetaResult<Option<ConstantInfo>> {
    match t.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => {
            crate::meta::get_unfoldable_const::get_unfoldable_const_q(m, decl_name)
        }
        _ => Ok(None),
    }
}

fn is_list_level_def_eq(
    m: &mut MetaM<'_>,
    us: &List<Level>,
    vs: &List<Level>,
) -> MetaResult<LBool> {
    to_lbool(is_list_level_def_eq_aux(m, us, vs))
}

fn is_def_eq_left(m: &mut MetaM<'_>, f: &Name, t: Expr, s: Expr) -> MetaResult<LBool> {
    trace(m, C_UNFOLD_LEFT.get(), |_| Ok(m!(f.clone())))?;
    to_lbool(def_eq(m, t, s))
}

fn is_def_eq_right(m: &mut MetaM<'_>, f: &Name, t: Expr, s: Expr) -> MetaResult<LBool> {
    trace(m, C_UNFOLD_RIGHT.get(), |_| Ok(m!(f.clone())))?;
    to_lbool(def_eq(m, t, s))
}

fn is_def_eq_left_right(m: &mut MetaM<'_>, f: &Name, t: Expr, s: Expr) -> MetaResult<LBool> {
    trace(m, C_UNFOLD_LEFT_RIGHT.get(), |_| Ok(m!(f.clone())))?;
    to_lbool(def_eq(m, t, s))
}

fn hints(c: &ConstantInfo) -> ReducibilityHints {
    crate::data::vocab::declaration::hints(c)
}

/// `isNonTrivialRegular info`.
fn is_non_trivial_regular(
    m: &mut MetaM<'_>,
    info: &lean_types::lean::declaration::DefinitionVal,
) -> MetaResult<bool> {
    use lean_types::lean::declaration::ReducibilityHintsView as H;
    match info.hints().view() {
        H::Regular { a0 } => {
            if a0 > 2 {
                return Ok(true);
            }
            let mut val = info.value();
            loop {
                match val.view() {
                    ExprView::Mdata { expr, .. } | ExprView::Lam { body: expr, .. } => val = expr,
                    _ => break,
                }
            }
            Ok(!is_simple(val, true))
        }
        H::Abbrev => {
            let name = info.to_constant_val().name().clone();
            match crate::core::proj_fns::get_projection_fn_info_q(m.env(), name).get() {
                Some(p) => Ok(p.from_class()
                    && flags(m) & FLAG_REDUCIBLE_CLASS_FIELD != 0
                    && m.transparency() == TransparencyMode::Reducible),
                None => Ok(false),
            }
        }
        H::Opaque => Ok(false),
    }
}

fn is_simple(e: &Expr, allow_app: bool) -> bool {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Lit { .. }
        | ExprView::Fvar { .. }
        | ExprView::Mvar { .. } => true,
        ExprView::App { r#fn, arg } => is_simple(arg, false) && is_simple(r#fn, allow_app),
        ExprView::Proj { r#struct, .. } => is_simple(r#struct, false),
        ExprView::Mdata { expr, .. } => is_simple(expr, allow_app),
        _ => false,
    }
}

/// `tryHeuristic t s`.
fn try_heuristic(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    let t_fn = t.get_app_fn().clone();
    let s_fn = s.get_app_fn().clone();
    let t_name = const_name(&t_fn).expect("constName!").clone();
    // the definition's value record, cloned only for a definition
    let info = match find_with(m, &t_name, |ci| {
        ci.map(|c| match c.view() {
            ConstantInfoView::DefnInfo { val } => Some(val.clone()),
            _ => None,
        })
    }) {
        None => return lean::throw_unknown_constant::<lean_obj::Obj>(m, t_name).map(|_| false),
        Some(None) => return Ok(false),
        Some(Some(info)) => info,
    };
    if !(is_non_trivial_regular(m, &info)?
        || m.with_env_ref(|env| lean::is_matcher_core(env, &t_name)))
        && !(t.has_expr_mvar() || s.has_expr_mvar())
    {
        return Ok(false);
    }
    trace_node_before(
        m,
        C_DELTA.get(),
        |_| Ok(m!(t.clone(), " =?= ", s.clone())),
        |m| {
            crate::meta::basic_state::exports::record_def_eq_heuristic(m, t_name.clone())?;
            crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
                Ok(
                    is_def_eq_args(m, &t_fn, &t.get_app_args(), &s.get_app_args())?
                        && is_list_level_def_eq_aux(m, &const_levels(&t_fn), &const_levels(&s_fn))?,
                )
            })
        },
    )
}

/// `unfold e failK successK`, the reduct when `e` unfolds.
fn unfold(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    crate::meta::whnf::unfold_definition_q(m, e, false)
}

/// `unfoldBothDefEq fn t s`.
fn unfold_both_def_eq(m: &mut MetaM<'_>, f: &Name, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    match (t.view(), s.view()) {
        (ExprView::Const { us: ls1, .. }, ExprView::Const { us: ls2, .. }) => {
            if is_list_level_def_eq(m, ls1, ls2)? == LBool::True {
                return Ok(LBool::True);
            }
            let Some(t) = unfold(m, t)? else {
                return Ok(LBool::Undef);
            };
            let Some(s) = unfold(m, s)? else {
                return Ok(LBool::Undef);
            };
            is_def_eq_left_right(m, f, t, s)
        }
        (ExprView::App { .. }, ExprView::App { .. }) => {
            if try_heuristic(m, t, s)? {
                return Ok(LBool::True);
            }
            match unfold(m, t)? {
                None => match unfold(m, s)? {
                    None => Ok(LBool::Undef),
                    Some(s) => is_def_eq_right(m, f, t.clone(), s),
                },
                Some(t) => match unfold(m, s)? {
                    None => is_def_eq_left(m, f, t, s.clone()),
                    Some(s) => is_def_eq_left_right(m, f, t, s),
                },
            }
        }
        _ => Ok(LBool::False),
    }
}

/// `sameHeadSymbol t s`.
fn same_head_symbol(t: &Expr, s: &Expr) -> bool {
    match (const_name(t.get_app_fn()), const_name(s.get_app_fn())) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

/// `unfoldComparingHeadsDefEq tInfo sInfo t s`.
fn unfold_comparing_heads_def_eq(
    m: &mut MetaM<'_>,
    t_info: &ConstantInfo,
    s_info: &ConstantInfo,
    t: &Expr,
    s: &Expr,
) -> MetaResult<LBool> {
    match unfold(m, t)? {
        None => match unfold(m, s)? {
            None => Ok(LBool::Undef),
            Some(s) => is_def_eq_right(m, &info_name(s_info), t.clone(), s),
        },
        Some(t_new) => {
            if same_head_symbol(&t_new, s) {
                return is_def_eq_left(m, &info_name(t_info), t_new, s.clone());
            }
            match unfold(m, s)? {
                None => is_def_eq_left(m, &info_name(t_info), t_new, s.clone()),
                Some(s_new) => {
                    if same_head_symbol(t, &s_new) {
                        is_def_eq_right(m, &info_name(s_info), t.clone(), s_new)
                    } else {
                        is_def_eq_left_right(m, &info_name(t_info), t_new, s_new)
                    }
                }
            }
        }
    }
}

/// `unfoldDefEq tInfo sInfo t s`.
fn unfold_def_eq(
    m: &mut MetaM<'_>,
    t_info: &ConstantInfo,
    s_info: &ConstantInfo,
    t: &Expr,
    s: &Expr,
) -> MetaResult<LBool> {
    if !t.has_expr_mvar() && !s.has_expr_mvar() {
        let (th, sh) = (hints(t_info), hints(s_info));
        if crate::data::vocab::declaration::hints_lt(&th, &sh) {
            match unfold(m, t)? {
                None => unfold_comparing_heads_def_eq(m, t_info, s_info, t, s),
                Some(t) => is_def_eq_left(m, &info_name(t_info), t, s.clone()),
            }
        } else if crate::data::vocab::declaration::hints_lt(&sh, &th) {
            match unfold(m, s)? {
                None => unfold_comparing_heads_def_eq(m, t_info, s_info, t, s),
                Some(s) => is_def_eq_right(m, &info_name(s_info), t.clone(), s),
            }
        } else {
            unfold_comparing_heads_def_eq(m, t_info, s_info, t, s)
        }
    } else {
        unfold_comparing_heads_def_eq(m, t_info, s_info, t, s)
    }
}

fn is_reducible(m: &MetaM<'_>, n: &Name) -> bool {
    (crate::env::reducibility_attrs::get_reducibility_status_core_ex(m.env(), n.clone()) as u8) == 0
}

/// `unfoldReducibleDefEq tInfo sInfo t s`.
fn unfold_reducible_def_eq(
    m: &mut MetaM<'_>,
    t_info: &ConstantInfo,
    s_info: &ConstantInfo,
    t: &Expr,
    s: &Expr,
) -> MetaResult<LBool> {
    if m.transparency() == TransparencyMode::Reducible {
        return unfold_def_eq(m, t_info, s_info, t, s);
    }
    let t_red = is_reducible(m, &info_name(t_info));
    let s_red = is_reducible(m, &info_name(s_info));
    if t_red && !s_red {
        match unfold(m, t)? {
            None => unfold_def_eq(m, t_info, s_info, t, s),
            Some(t) => is_def_eq_left(m, &info_name(t_info), t, s.clone()),
        }
    } else if !t_red && s_red {
        match unfold(m, s)? {
            None => unfold_def_eq(m, t_info, s_info, t, s),
            Some(s) => is_def_eq_right(m, &info_name(s_info), t.clone(), s),
        }
    } else {
        unfold_def_eq(m, t_info, s_info, t, s)
    }
}

fn proj_fn_info(
    m: &MetaM<'_>,
    n: &Name,
) -> Option<lean_types::lean::proj_fns::ProjectionFunctionInfo> {
    crate::core::proj_fns::get_projection_fn_info_q(m.env(), n.clone())
        .get()
        .cloned()
}

/// `unfoldNonProjFnDefEq.packedInstanceOf? projInfo? e declName`.
fn packed_instance_of_q(
    m: &mut MetaM<'_>,
    proj_info: Option<lean_types::lean::proj_fns::ProjectionFunctionInfo>,
    e: &Expr,
    decl_name: &Name,
) -> MetaResult<Option<Expr>> {
    let mut proj_info = proj_info;
    let mut e = e.clone();
    loop {
        match &proj_info {
            Some(p) if p.from_class() => {}
            _ => return Ok(None),
        }
        let Some(e2) = unfold(m, &e)? else {
            return Ok(None);
        };
        let e2 = crate::meta::whnf::whnf_core(m, e2)?;
        if crate::meta::app_builder::is_app_of(&e2, decl_name) {
            return Ok(Some(e2));
        }
        let Some(name) = const_name(e2.get_app_fn()).cloned() else {
            return Ok(None);
        };
        proj_info = proj_fn_info(m, &name);
        e = e2;
    }
}

/// `unfoldNonProjFnDefEq tInfo sInfo t s`.
fn unfold_non_proj_fn_def_eq(
    m: &mut MetaM<'_>,
    t_info: &ConstantInfo,
    s_info: &ConstantInfo,
    t: &Expr,
    s: &Expr,
) -> MetaResult<LBool> {
    let t_proj = proj_fn_info(m, &info_name(t_info));
    let s_proj = proj_fn_info(m, &info_name(s_info));
    if let Some(t_new) = packed_instance_of_q(m, t_proj.clone(), t, &info_name(s_info))? {
        return is_def_eq_left(m, &info_name(t_info), t_new, s.clone());
    }
    if let Some(s_new) = packed_instance_of_q(m, s_proj.clone(), s, &info_name(t_info))? {
        return is_def_eq_right(m, &info_name(s_info), t.clone(), s_new);
    }
    match (t_proj.is_some(), s_proj.is_some()) {
        (true, false) => match unfold(m, s)? {
            None => unfold_def_eq(m, t_info, s_info, t, s),
            Some(s) => is_def_eq_right(m, &info_name(s_info), t.clone(), s),
        },
        (false, true) => match unfold(m, t)? {
            None => unfold_def_eq(m, t_info, s_info, t, s),
            Some(t) => is_def_eq_left(m, &info_name(t_info), t, s.clone()),
        },
        _ => unfold_reducible_def_eq(m, t_info, s_info, t, s),
    }
}

/// `isDefEqDelta t s`.
fn is_def_eq_delta(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    let t_info = is_delta_candidate_q(m, t)?;
    let s_info = is_delta_candidate_q(m, s)?;
    match (t_info, s_info) {
        (None, None) => Ok(LBool::Undef),
        (Some(ti), None) => match unfold(m, t)? {
            None => Ok(LBool::Undef),
            Some(t) => is_def_eq_left(m, &info_name(&ti), t, s.clone()),
        },
        (None, Some(si)) => match unfold(m, s)? {
            None => Ok(LBool::Undef),
            Some(s) => is_def_eq_right(m, &info_name(&si), t.clone(), s),
        },
        (Some(ti), Some(si)) => {
            if info_name(&ti) == info_name(&si) {
                unfold_both_def_eq(m, &info_name(&ti), t, s)
            } else {
                unfold_non_proj_fn_def_eq(m, &ti, &si, t, s)
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Quick cases.

/// `isAssigned e`.
fn is_assigned(m: &MetaM<'_>, e: &Expr) -> bool {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_is_assigned(m, mvar_id),
        _ => false,
    }
}

/// `expandDelayedAssigned? t`.
fn expand_delayed_assigned_q(m: &mut MetaM<'_>, t: &Expr) -> MetaResult<Option<Expr>> {
    let t_fn = t.get_app_fn();
    let Some(id) = mvar_id(t_fn) else {
        return Ok(None);
    };
    let Some(d) = get_delayed(m, id) else {
        return Ok(None);
    };
    let t_new = m.instantiate_mvars(t.clone());
    if &t_new != t {
        return Ok(Some(t_new));
    }
    if !m.config_ref().assign_synthetic_opaque() {
        return Ok(None);
    }
    let t_args = t.get_app_args();
    let n = d.fvars().len();
    if t_args.len() < n {
        return Ok(None);
    }
    Ok(Some(lean::mk_app_range(
        Expr::mvar(d.mvar_id_pending().clone()),
        n,
        t_args.len(),
        &t_args,
    )))
}

/// `isAssignable e`.
fn is_assignable(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    match e.view() {
        ExprView::Mvar { mvar_id } => Ok(!read_only_or_synthetic_opaque(m, mvar_id)?),
        _ => Ok(false),
    }
}

/// `etaEq t s`.
fn eta_eq(t: &Expr, s: &Expr) -> bool {
    match eta_expanded_ref(t) {
        Some(t) => t == s,
        None => false,
    }
}

/// `e.etaExpanded?` (Expr.lean's `etaExpandedAux e 0`), read in place: `fun x₁ … xₙ => f x₁ … xₙ`
/// with `f` closed gives `f` (a closed term that is not a lambda is itself).
fn eta_expanded_ref(e: &Expr) -> Option<&Expr> {
    // `etaExpandedAux`: the lambdas counted
    let mut f = e;
    let mut n = 0usize;
    while let ExprView::Lam { body, .. } = f.view() {
        f = body;
        n += 1;
    }
    // `etaExpandedBody f n 0`
    let mut i = 0usize;
    while n > 0 {
        let ExprView::App { r#fn, arg } = f.view() else {
            return None;
        };
        match arg.view() {
            ExprView::Bvar { de_bruijn_index } if nat_usize(de_bruijn_index) == i => {}
            _ => return None,
        }
        f = r#fn;
        n -= 1;
        i += 1;
    }
    (f.loose_bvar_range() == 0).then_some(f)
}

/// `withProofIrrelTransparency k`.
fn with_proof_irrel_transparency<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    if flags(m) & FLAG_RESPECT_TRANSPARENCY != 0 {
        k(m)
    } else {
        crate::meta::infer_type::with_infer_type_config(m, k)
    }
}

/// `isDefEqProofIrrel t s`.
fn is_def_eq_proof_irrel(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    if !m.config_ref().proof_irrelevance() {
        return Ok(LBool::Undef);
    }
    match crate::meta::infer_type::is_proof_quick(m, t)? {
        LBool::False => Ok(LBool::Undef),
        LBool::True => {
            let tt = m.infer_type(t.clone())?;
            let st = m.infer_type(s.clone())?;
            to_lbool(with_proof_irrel_transparency(m, |m| def_eq(m, tt, st)))
        }
        LBool::Undef => {
            let tt = m.infer_type(t.clone())?;
            if crate::meta::infer_type::is_prop(m, &tt)? {
                let st = m.infer_type(s.clone())?;
                to_lbool(with_proof_irrel_transparency(m, |m| def_eq(m, tt, st)))
            } else {
                Ok(LBool::Undef)
            }
        }
    }
}

/// `isDefEqMVarSelf mvar args₁ args₂`.
fn is_def_eq_mvar_self(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    args1: &[Expr],
    args2: &[Expr],
) -> MetaResult<bool> {
    if args1.len() != args2.len() {
        return Ok(false);
    }
    if is_def_eq_args(m, mvar, args1, args2)? {
        return Ok(true);
    }
    if !is_assignable(m, mvar)? {
        return Ok(false);
    }
    let cfg = m.config_ref();
    let id = mvar_id(mvar).expect("a metavariable").clone();
    let mvar_decl = crate::meta::meta_basic::mvar_id_get_decl(m, &id)?;
    if nat_usize(mvar_decl.num_scope_args()) == args1.len() || cfg.const_approx() {
        let ty = m.infer_type(mk_app_n(mvar.clone(), args1))?;
        let aux = mk_aux_mvar_for(
            m,
            &id,
            mvar_decl.lctx().clone(),
            mvar_decl.local_instances().clone(),
            ty,
            Nat::small(0),
        )?;
        assign_const(m, mvar, args1.len(), &aux)
    } else {
        Ok(false)
    }
}

/// `consumeLetIfZeta e`.
fn consume_let_if_zeta<'e>(m: &MetaM<'_>, e: &'e Expr) -> &'e Expr {
    let cfg = m.config_ref();
    if cfg.zeta() || cfg.zeta_unused() {
        crate::meta::whnf::consume_unused_let_ref(e, cfg.zeta_unused() || cfg.zeta_have())
    } else {
        e
    }
}

/// `isDefEqQuick t s`.
fn is_def_eq_quick(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    let t = consume_let_if_zeta(m, t);
    let s = consume_let_if_zeta(m, s);
    match (t.view(), s.view()) {
        (ExprView::Lit { a0: l1 }, ExprView::Lit { a0: l2 }) => Ok(lb(l1 == l2)),
        (ExprView::Sort { u }, ExprView::Sort { u: v }) => {
            to_lbool(is_level_def_eq_aux(m, u.clone(), v.clone()))
        }
        (ExprView::Lam { .. }, ExprView::Lam { .. })
        | (ExprView::ForallE { .. }, ExprView::ForallE { .. }) => {
            if t == s {
                Ok(LBool::True)
            } else {
                to_lbool(is_def_eq_binding(m, &t, &s))
            }
        }
        (ExprView::Fvar { fvar_id: f1 }, ExprView::Fvar { fvar_id: f2 }) => {
            if f1 == f2 {
                return Ok(LBool::True);
            }
            let d1 = m.get_fvar_decl(f1)?;
            if crate::data::vocab::local_context::is_let(&d1, false) {
                return Ok(LBool::Undef);
            }
            let d2 = m.get_fvar_decl(f2)?;
            if crate::data::vocab::local_context::is_let(&d2, false) {
                return Ok(LBool::Undef);
            }
            is_def_eq_proof_irrel(m, &t, &s)
        }
        _ => is_def_eq_quick_other(m, &t, &s),
    }
}

/// `isDefEqQuickOther t s`.
fn is_def_eq_quick_other(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    // `patternAnnotation?` is `none` unless the term is metadata (`inaccessible?`,
    // `patternWithRef?`): only metadata takes the compiled call.
    let is_mdata = |e: &Expr| matches!(e.view(), ExprView::Mdata { .. });
    if is_mdata(t)
        && let Some(t) = crate::data::vocab::expr3::pattern_annotation_q(t).get()
    {
        return is_def_eq_quick(m, t, s);
    }
    if is_mdata(s)
        && let Some(s) = crate::data::vocab::expr3::pattern_annotation_q(s).get()
    {
        return is_def_eq_quick(m, t, s);
    }
    if t == s {
        return Ok(LBool::True);
    }
    if eta_eq(t, s) || eta_eq(s, t) {
        return Ok(LBool::True);
    }
    let t_fn = t.get_app_fn();
    let s_fn = s.get_app_fn();
    if !t_fn.is_mvar() && !s_fn.is_mvar() {
        return Ok(LBool::Undef);
    }
    if is_assigned(m, t_fn) {
        let t = m.instantiate_mvars(t.clone());
        return is_def_eq_quick(m, &t, s);
    }
    if is_assigned(m, s_fn) {
        let s = m.instantiate_mvars(s.clone());
        return is_def_eq_quick(m, t, &s);
    }
    if let Some(t) = expand_delayed_assigned_q(m, t)? {
        return is_def_eq_quick(m, &t, s);
    }
    if let Some(s) = expand_delayed_assigned_q(m, s)? {
        return is_def_eq_quick(m, t, &s);
    }
    if t_fn.is_mvar() && s_fn.is_mvar() && t_fn == s_fn {
        return Ok(lb(is_def_eq_mvar_self(
            m,
            t_fn,
            &t.get_app_args(),
            &s.get_app_args(),
        )?));
    }
    let t_assign = is_assignable(m, t_fn)?;
    let s_assign = is_assignable(m, s_fn)?;
    let msg = |b: bool| if b { "[assignable]" } else { "[nonassignable]" };
    trace(m, C_IS_DEF_EQ.get(), |_| {
        Ok(m!(
            t.clone(),
            " ",
            msg(t_assign),
            " =?= ",
            s.clone(),
            " ",
            msg(s_assign)
        ))
    })?;
    if t_assign && !s_assign {
        to_lbool(process_assignment_prime(m, t, s))
    } else if !t_assign && s_assign {
        to_lbool(process_assignment_prime(m, s, t))
    } else if !t_assign && !s_assign {
        match is_def_eq_proof_irrel(m, t, s)? {
            LBool::True => Ok(LBool::True),
            LBool::False => Ok(LBool::False),
            LBool::Undef => {
                if m.config_ref().is_def_eq_stuck_ex() {
                    trace(m, C_STUCK.get(), |_| Ok(m!(t.clone(), " =?= ", s.clone())))?;
                    crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)
                        .map(|_| LBool::False)
                } else {
                    Ok(LBool::False)
                }
            }
        }
    } else {
        is_def_eq_quick_mvar_mvar(m, t, s)
    }
}

/// `isDefEqQuickMVarMVar t s`.
fn is_def_eq_quick_mvar_mvar(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    if s.is_mvar() && !t.is_mvar() {
        if crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| process_assignment(m, s, t))? {
            Ok(LBool::True)
        } else {
            to_lbool(process_assignment(m, t, s))
        }
    } else if crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| process_assignment(m, t, s))?
    {
        Ok(LBool::True)
    } else {
        to_lbool(process_assignment(m, s, t))
    }
}

/// `whenUndefDo x k`.
fn when_undef_do(
    m: &mut MetaM<'_>,
    x: LBool,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<bool>,
) -> MetaResult<bool> {
    match x {
        LBool::True => Ok(true),
        LBool::False => Ok(false),
        LBool::Undef => k(m),
    }
}

/// `unstuckMVar e successK failK`.
fn unstuck_mvar(
    m: &mut MetaM<'_>,
    e: &Expr,
    success_k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<bool>,
    fail_k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<bool>,
) -> MetaResult<bool> {
    match crate::meta::whnf::get_stuck_mvar_q(m, e)? {
        Some(id) => {
            if is_tracing_enabled_for(m.inner(), C_STUCK_MVAR.get()) {
                let mv = Expr::mvar(id.clone());
                let ty = m.infer_type(mv.clone())?;
                add_trace(
                    m,
                    C_STUCK_MVAR.get(),
                    m!("found stuck MVar ", mv, " : ", ty),
                )?;
            }
            if crate::meta::synth_instance::exports::synth_pending_imp(m, id.clone())? {
                let e = m.instantiate_mvars(e.clone());
                success_k(m, e)
            } else {
                if m.config_ref().is_def_eq_stuck_ex() {
                    let d = crate::meta::meta_basic::mvar_id_get_decl(m, &id)?;
                    if m.with_mctx_ref(|mctx| d.depth() < mctx.depth()) {
                        return crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)
                            .map(|_| false);
                    }
                }
                fail_k(m)
            }
        }
        None => fail_k(m),
    }
}

/// `isDefEqOnFailure t s`.
fn is_def_eq_on_failure(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    trace_node_before(
        m,
        C_ON_FAILURE.get(),
        |_| Ok(m!(t.clone(), " =?= ", s.clone())),
        |m| {
            unstuck_mvar(
                m,
                t,
                |m, t| def_eq(m, t, s.clone()),
                |m| {
                    unstuck_mvar(
                        m,
                        s,
                        |m, s| def_eq(m, t.clone(), s),
                        |m| {
                            Ok(
                                crate::meta::unification_hint::try_unification_hints(m, &t, &s)?
                                    || crate::meta::unification_hint::try_unification_hints(
                                        m, &s, &t,
                                    )?,
                            )
                        },
                    )
                },
            )
        },
    )
}

/// `DeltaStepResult`.
enum DeltaStep {
    Eq,
    Unknown,
    Cont(Expr, Expr),
    Diff(Expr, Expr),
}

/// `isDefEqDeltaStep.k t s`.
fn delta_step_k(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<DeltaStep> {
    let t = crate::meta::whnf::whnf_core(m, t)?;
    let s = crate::meta::whnf::whnf_core(m, s)?;
    Ok(match is_def_eq_quick(m, &t, &s)? {
        LBool::True => DeltaStep::Eq,
        LBool::False => DeltaStep::Diff(t, s),
        LBool::Undef => DeltaStep::Cont(t, s),
    })
}

/// `isDefEqDeltaStep.unfoldBoth t s`.
fn delta_step_unfold_both(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<DeltaStep> {
    match unfold(m, t)? {
        None => match unfold(m, s)? {
            None => Ok(DeltaStep::Unknown),
            Some(s) => delta_step_k(m, t.clone(), s),
        },
        Some(t) => match unfold(m, s)? {
            None => delta_step_k(m, t, s.clone()),
            Some(s) => delta_step_k(m, t, s),
        },
    }
}

/// `isDefEqDeltaStep t s`.
fn is_def_eq_delta_step(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<DeltaStep> {
    let t_info = is_delta_candidate_q(m, t)?;
    let s_info = is_delta_candidate_q(m, s)?;
    match (t_info, s_info) {
        (None, None) => Ok(DeltaStep::Unknown),
        (Some(_), None) => match unfold(m, t)? {
            None => Ok(DeltaStep::Unknown),
            Some(t) => delta_step_k(m, t, s.clone()),
        },
        (None, Some(_)) => match unfold(m, s)? {
            None => Ok(DeltaStep::Unknown),
            Some(s) => delta_step_k(m, t.clone(), s),
        },
        (Some(ti), Some(si)) => {
            match crate::data::vocab::declaration::hints_compare(&hints(&ti), &hints(&si)) as u8 {
                0 => match unfold(m, t)? {
                    None => Ok(DeltaStep::Unknown),
                    Some(t) => delta_step_k(m, t, s.clone()),
                },
                2 => match unfold(m, s)? {
                    None => Ok(DeltaStep::Unknown),
                    Some(s) => delta_step_k(m, t.clone(), s),
                },
                _ => {
                    if info_name(&ti) == info_name(&si) {
                        // `if t.isApp && s.isApp && (← tryHeuristic t s)`: do-notation runs the nested
                        // action before the condition, so `tryHeuristic` runs (and keeps the
                        // assignments it makes) even when `t` or `s` is not an application.
                        let heuristic = try_heuristic(m, t, s)?;
                        if matches!(t.view(), ExprView::App { .. })
                            && matches!(s.view(), ExprView::App { .. })
                            && heuristic
                        {
                            return Ok(DeltaStep::Eq);
                        }
                    }
                    delta_step_unfold_both(m, t, s)
                }
            }
        }
    }
}

/// `isDefEqProjDelta t s i`.
fn is_def_eq_proj_delta(m: &mut MetaM<'_>, t: &Expr, s: &Expr, i: usize) -> MetaResult<bool> {
    let t = crate::meta::whnf::whnf_core(m, t.clone())?;
    let s = crate::meta::whnf::whnf_core(m, s.clone())?;
    if is_def_eq_quick(m, &t, &s)? == LBool::True {
        return Ok(true);
    }
    let (mut t, mut s) = (t, s);
    loop {
        match is_def_eq_delta_step(m, &t, &s)? {
            DeltaStep::Cont(t2, s2) => {
                t = t2;
                s = s2;
            }
            DeltaStep::Eq => return Ok(true),
            DeltaStep::Unknown => return try_reduce_projs(m, t, s, i),
            DeltaStep::Diff(t2, s2) => return try_reduce_projs(m, t2, s2, i),
        }
    }
}

fn try_reduce_projs(m: &mut MetaM<'_>, t: Expr, s: Expr, i: usize) -> MetaResult<bool> {
    let tp = crate::meta::whnf::project_core_q(m, t.clone(), i)?;
    let sp = crate::meta::whnf::project_core_q(m, s.clone(), i)?;
    match (tp, sp) {
        (Some(t), Some(s)) => def_eq(m, t, s),
        _ => def_eq(m, t, s),
    }
}

fn is_class(m: &MetaM<'_>, n: &Name) -> bool {
    crate::env::class::is_class(m.env(), n)
}

/// `isDefEqProj t s`.
fn is_def_eq_proj(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    match (t.view(), s.view()) {
        (
            ExprView::Proj {
                type_name: tn,
                idx: ti,
                r#struct: ts,
            },
            ExprView::Proj {
                type_name: sn,
                idx: si,
                r#struct: ss,
            },
        ) => {
            let from_class = is_class(m, tn);
            let same = ti == si && tn == sn;
            let run = |m: &mut MetaM<'_>, x: &dyn Fn(&mut MetaM<'_>) -> MetaResult<bool>| {
                if from_class {
                    with_implicit_config(m, |m| x(m))
                } else {
                    x(m)
                }
            };
            if m.context().in_type_class_resolution() || flags(m) & FLAG_LAZY_PROJ_DELTA == 0 {
                Ok(same && run(m, &|m| def_eq(m, ts.clone(), ss.clone()))?)
            } else if same {
                let i = nat_usize(ti);
                run(m, &|m| is_def_eq_proj_delta(m, ts, ss, i))
            } else {
                Ok(false)
            }
        }
        (
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            },
            _,
        ) if idx.to_small() == Some(0) => is_def_eq_singleton(m, type_name, r#struct, s),
        (
            _,
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            },
        ) if idx.to_small() == Some(0) => is_def_eq_singleton(m, type_name, r#struct, t),
        _ => Ok(false),
    }
}

/// `isDefEqProj.isDefEqSingleton structName s v`.
fn is_def_eq_singleton(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    s: &Expr,
    v: &Expr,
) -> MetaResult<bool> {
    if is_class(m, struct_name) {
        return Ok(false);
    }
    let Some(ctor_val) =
        crate::env::structure::get_non_rec_structure_ctor_q(m.env(), struct_name.clone())
            .get()
            .cloned()
    else {
        return Ok(false);
    };
    if nat_usize(ctor_val.num_fields()) != 1 {
        return Ok(false);
    }
    let st = m.infer_type(s.clone())?;
    let s_type = m.whnf(st)?;
    let s_type_fn = s_type.get_app_fn().clone();
    if const_name(&s_type_fn) != Some(struct_name) {
        return Ok(false);
    }
    let s = m.whnf(s.clone())?;
    let s_fn = s.get_app_fn().clone();
    if !s_fn.is_mvar() {
        return Ok(false);
    }
    if is_assignable(m, &s_fn)? {
        let ctor_app = Expr::app(
            mk_app_n(
                Expr::r#const(
                    ctor_val.to_constant_val().name().clone(),
                    const_levels(&s_type_fn),
                ),
                &s_type.get_app_args(),
            ),
            v.clone(),
        );
        process_assignment_prime(m, &s, &ctor_app)
    } else {
        Ok(false)
    }
}

/// `isDefEqApp t s`.
fn is_def_eq_app(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    let ok = is_def_eq_app_core(m, t, s)?;
    // v4.34 and earlier try `isDefEqOnFailure t s` when the arguments do not unify; v4.35 dropped
    // it (spec 036 FR5).
    if !ok && false {
        return is_def_eq_on_failure(m, t, s);
    }
    Ok(ok)
}

fn is_def_eq_app_core(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    let t_fn = t.get_app_fn().clone();
    let s_fn = s.get_app_fn().clone();
    match (const_name(&t_fn), const_name(&s_fn)) {
        (Some(a), Some(b)) if a == b => crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
            Ok(
                is_def_eq_args(m, &t_fn, &t.get_app_args(), &s.get_app_args())?
                    && is_list_level_def_eq_aux(m, &const_levels(&t_fn), &const_levels(&s_fn))?,
            )
        }),
        _ => crate::meta::meta_basic::checkpoint_def_eq(m, true, |m| {
            Ok(def_eq(m, t_fn.clone(), s_fn.clone())?
                && is_def_eq_args(m, &t_fn, &t.get_app_args(), &s.get_app_args())?)
        }),
    }
}

/// `isDefEqUnitLike t s`.
fn is_def_eq_unit_like(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    let tt = m.infer_type(t.clone())?;
    let t_type = m.whnf(tt)?;
    // `matchConstNonRecStructure tType.getAppFn (fun _ => return false) fun _ _ ctorVal => ...`.
    let Some(n) = const_name(t_type.get_app_fn()) else {
        return Ok(false);
    };
    // A non-recursive inductive type without indices with exactly one constructor, read in place.
    let Some(ctor) = find_with(m, n, |ci| match ci?.view() {
        ConstantInfoView::InductInfo { val: ival }
            if !ival.is_rec() && nat_usize(ival.num_indices()) == 0 =>
        {
            let mut ctors = ival.ctors().iter();
            match (ctors.next(), ctors.next()) {
                (Some(c), None) => Some(c.clone()),
                _ => None,
            }
        }
        _ => None,
    }) else {
        return Ok(false);
    };
    // The constructor, without fields (`ctorVal.induct` is `n`).
    let no_fields = find_with(m, &ctor, |ci| {
        ci.map(|c| {
            matches!(c.view(), ConstantInfoView::CtorInfo { val } if nat_usize(val.num_fields()) == 0)
        })
    });
    match no_fields {
        None => return lean::throw_unknown_constant::<lean_obj::Obj>(m, ctor).map(|_| false),
        Some(false) => return Ok(false),
        Some(true) => {}
    }
    if crate::meta::meta_basic::use_eta_struct(m, n) {
        let st = m.infer_type(s.clone())?;
        def_eq(m, t_type, st)
    } else {
        Ok(false)
    }
}

/// `isDefEqProjInst t s`.
fn is_def_eq_proj_inst(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    if !matches!(
        m.transparency(),
        TransparencyMode::Instances | TransparencyMode::Implicit
    ) {
        return Ok(LBool::Undef);
    }
    let t2 = crate::meta::whnf::unfold_proj_inst_when_instances_q(m, t)?;
    let s2 = crate::meta::whnf::unfold_proj_inst_when_instances_q(m, s)?;
    if t2.is_some() || s2.is_some() {
        to_lbool(def_eq(
            m,
            t2.unwrap_or_else(|| t.clone()),
            s2.unwrap_or_else(|| s.clone()),
        ))
    } else {
        Ok(LBool::Undef)
    }
}

/// `isDefEqLateSpecialCases t s`.
fn is_def_eq_late_special_cases(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<LBool> {
    match is_def_eq_proj_inst(m, t, s)? {
        LBool::Undef => match is_def_eq_string_lit(m, t, s)? {
            LBool::Undef => Ok(if is_def_eq_unit_like(m, t, s)? {
                LBool::True
            } else {
                LBool::Undef
            }),
            r => Ok(r),
        },
        r => Ok(r),
    }
}

/// `isDefEqAppFallback t s`.
fn is_def_eq_app_fallback(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    if flags(m) & FLAG_THROW_ON_STUCK_AFTER_APP != 0 {
        if is_def_eq_on_failure(m, t, s)? {
            return Ok(true);
        }
        let r = is_def_eq_late_special_cases(m, t, s)?;
        return when_undef_do(m, r, |m| is_def_eq_on_failure(m, t, s));
    }
    let saved = m.save_state()?;
    let stuck_id = lean::is_def_eq_stuck_exception_id();
    let r = catch_internal_id(
        m,
        stuck_id,
        |m| is_def_eq_on_failure(m, t, s).map(Some),
        |m, _| {
            m.restore(&saved)?;
            Ok(None)
        },
    )?;
    if r == Some(true) {
        return Ok(true);
    }
    if is_def_eq_late_special_cases(m, t, s)? == LBool::True {
        return Ok(true);
    }
    if r.is_none() {
        return crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m).map(|_| false);
    }
    Ok(false)
}

/// `isExprDefEqExpensive t s`.
fn is_expr_def_eq_expensive(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    {
        let r = is_def_eq_eta(m, t, s)?;
        when_undef_do(m, r, |m| {
            let r = is_def_eq_eta(m, s, t)?;
            when_undef_do(m, r, |m| {
                if is_def_eq_proj(m, t, s)? {
                    return Ok(true);
                }
                let t2 = crate::meta::whnf::whnf_core(m, t.clone())?;
                let s2 = crate::meta::whnf::whnf_core(m, s.clone())?;
                if &t2 != t || &s2 != s {
                    return def_eq(m, t2, s2);
                }
                let r = is_def_eq_nat(m, t, s)?;
                when_undef_do(m, r, |m| {
                    let r = lbool_of_u8(crate::meta::offset::is_def_eq_offset(m, t, s)?);
                    when_undef_do(m, r, |m| {
                        let r = is_def_eq_float_lit(m, t, s)?;
                        when_undef_do(m, r, |m| {
                            let r = is_def_eq_delta(m, t, s)?;
                            when_undef_do(m, r, |m| {
                                if is_def_eq_eta_struct(m, t, s)? || is_def_eq_eta_struct(m, s, t)?
                                {
                                    return Ok(true);
                                }
                                if t.is_const() && s.is_const() {
                                    if const_name(t) == const_name(s) {
                                        is_list_level_def_eq_aux(
                                            m,
                                            &const_levels(t),
                                            &const_levels(s),
                                        )
                                    } else {
                                        Ok(false)
                                    }
                                } else if matches!(t.view(), ExprView::App { .. })
                                    && matches!(s.view(), ExprView::App { .. })
                                {
                                    if is_def_eq_app(m, t, s)? {
                                        return Ok(true);
                                    }
                                    is_def_eq_app_fallback(m, t, s)
                                } else {
                                    let r = is_def_eq_late_special_cases(m, t, s)?;
                                    when_undef_do(m, r, |m| is_def_eq_on_failure(m, t, s))
                                }
                            })
                        })
                    })
                })
            })
        })
    }
}

fn lbool_of_u8(b: u8) -> LBool {
    match b {
        0 => LBool::False,
        1 => LBool::True,
        _ => LBool::Undef,
    }
}

// ---------------------------------------------------------------------------------------------
// The cache and the entry point.

type DefEqCache = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
    lean_types::lean::meta::basic::DefEqCacheKey,
    lean_types::Boxed<bool>,
>;

/// `mkDefEqCacheKey lhs rhs`.
fn mk_def_eq_cache_key(
    m: &MetaM<'_>,
    lhs: Expr,
    rhs: Expr,
) -> lean_types::lean::meta::basic::DefEqCacheKey {
    let key = m.context().keyed_config().key();
    if slean_leanobj::expr_lt::lt_entry(&lhs, &rhs, true) {
        lean_types::lean::meta::basic::DefEqCacheKey::mk(lhs, rhs, key)
    } else {
        lean_types::lean::meta::basic::DefEqCacheKey::mk(rhs, lhs, key)
    }
}

/// `whnfCoreAtDefEq e`.
fn whnf_core_at_def_eq(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    if flags(m) & FLAG_LAZY_WHNF_CORE != 0 {
        use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
        crate::meta::derived_ctx::with_derived_ctx(
            m,
            crate::meta::derived_ctx::Site::WhnfCoreAtDefEq,
            |ctx| {
                let cfg = crate::core::rt::core_m::copy_of(ctx.keyed_config().config())
                    .with_proj(lean_types::lean::meta::basic::ProjReductionKind::YesWithDeltaI);
                crate::core::rt::core_m::copy_of(ctx)
                    .with_keyed_config(lean::config_to_config_with_key(cfg))
            },
            |m| crate::meta::whnf::whnf_core(m, e),
        )
    } else {
        crate::meta::whnf::whnf_core(m, e)
    }
}

/// `isExprDefEqAuxImpl t s` (`@[export lean_is_expr_def_eq]`), through the replay memo of
/// problems with free variables (spec 027 FR13).
pub fn is_expr_def_eq_aux_impl(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    crate::meta::whnf_memo::is_def_eq(m, t, s, is_expr_def_eq_aux_impl_go)
}

fn is_expr_def_eq_aux_impl_go(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
    m.with_inc_rec_depth(|m| {
        trace_node_before(
            m,
            C_IS_DEF_EQ.get(),
            |m| {
                let print = crate::data::data::options::get_bool(
                    m.options(),
                    N_PRINT_TRANSPARENCY.get(),
                    false,
                );
                if print {
                    Ok(m!(
                        "[",
                        transparency_str(m.transparency()),
                        "] ",
                        t.clone(),
                        " =?= ",
                        s.clone()
                    ))
                } else {
                    Ok(m!(t.clone(), " =?= ", s.clone()))
                }
            },
            |m| is_expr_def_eq_aux_body(m, &t, &s),
        )
    })
}

fn is_expr_def_eq_aux_body(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> MetaResult<bool> {
    m.check_system("isDefEq")?;
    let r = is_def_eq_quick(m, t, s)?;
    when_undef_do(m, r, |m| {
        let r = is_def_eq_proof_irrel(m, t, s)?;
        when_undef_do(m, r, |m| {
            let t2 = whnf_core_at_def_eq(m, t.clone())?;
            let s2 = whnf_core_at_def_eq(m, s.clone())?;
            if &t2 != t || &s2 != s {
                return is_expr_def_eq_aux_impl(m, t2, s2);
            }
            let t = m.instantiate_mvars(t.clone());
            let s = m.instantiate_mvars(s.clone());
            let num_postponed = m.with_state(|st| {
                use slean_rt::containers::PersistentArrayExt;
                PersistentArrayExt::size(st.postponed())
            });
            let has_custom_unfold = m.context().custom_can_unfold_predicate_q().get().is_some();
            let transient = t.has_mvar() || s.has_mvar() || has_custom_unfold;
            let key = mk_def_eq_cache_key(m, t.clone(), s.clone());
            let cache_field = if transient {
                lean::CACHE_DEF_EQ_TRANS
            } else {
                lean::CACHE_DEF_EQ_PERM
            };
            let found = m.with_state(|st| {
                use slean_rt::containers::PersistentHashMapExt;
                let c = if transient {
                    st.cache().def_eq_trans()
                } else {
                    st.cache().def_eq_perm()
                };
                c.find(&key).cloned()
            });
            crate::meta::whnf_memo::log_lookup(
                cache_field,
                key.as_obj(),
                found.as_ref().map(|b| b.as_obj()),
            );
            let cached = found.map(|b| b.get());
            match cached {
                Some(true) => {
                    trace(m, C_CACHE.get(), |_| {
                        Ok(m!("cache hit 'true' for ", t.clone(), " =?= ", s.clone()))
                    })?;
                    Ok(true)
                }
                Some(false) => {
                    trace(m, C_CACHE.get(), |_| {
                        Ok(m!("cache hit 'false' for ", t.clone(), " =?= ", s.clone()))
                    })?;
                    Ok(false)
                }
                None => {
                    let result = is_expr_def_eq_expensive(m, &t, &s)?;
                    let now = m.with_state(|st| {
                        use slean_rt::containers::PersistentArrayExt;
                        PersistentArrayExt::size(st.postponed())
                    });
                    if num_postponed == now {
                        trace(m, C_CACHE.get(), |_| {
                            Ok(m!(
                                "cache ",
                                if result { "true" } else { "false" },
                                " for ",
                                t.clone(),
                                " =?= ",
                                s.clone()
                            ))
                        })?;
                        if transient {
                            let lhs = m.instantiate_mvars(key.lhs().clone());
                            let rhs = m.instantiate_mvars(key.rhs().clone());
                            let key = mk_def_eq_cache_key(m, lhs, rhs);
                            let value = lean_types::Boxed::new(result);
                            crate::meta::whnf_memo::log_insert(
                                lean::CACHE_DEF_EQ_TRANS,
                                key.as_obj(),
                                value.as_obj(),
                            );
                            lean::modify_meta_cache_field(
                                m,
                                lean::CACHE_DEF_EQ_TRANS,
                                |c: DefEqCache| {
                                    use slean_rt::containers::PersistentHashMapExt;
                                    c.insert(key, value)
                                },
                            );
                        } else {
                            let value = lean_types::Boxed::new(result);
                            crate::meta::whnf_memo::log_insert(
                                lean::CACHE_DEF_EQ_PERM,
                                key.as_obj(),
                                value.as_obj(),
                            );
                            lean::modify_meta_cache_field(
                                m,
                                lean::CACHE_DEF_EQ_PERM,
                                |c: DefEqCache| {
                                    use slean_rt::containers::PersistentHashMapExt;
                                    c.insert(key, value)
                                },
                            );
                        }
                    }
                    Ok(result)
                }
            }
        })
    })
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// Runs the Lean action `k : MetaM α`.
    fn run_lean_action(m: &mut MetaM<'_>, k: &lean_obj::Obj) -> MetaResult<lean_obj::Obj> {
        lean_obj::closure::Closure::cast_ref(k)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    }
    /// `withImplicitConfig x` with `x` a Lean action.
    #[lean_obj::lean_export("Lean.Meta.withImplicitConfig", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn with_implicit_config_e(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        super::with_implicit_config(m, |m| run_lean_action(m, &x))
    }
    /// `withExactInstancesConfig x` with `x` a Lean action.
    #[lean_obj::lean_export("Lean.Meta.withExactInstancesConfig", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn with_exact_instances_config_e(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        super::with_exact_instances_config(m, |m| run_lean_action(m, &x))
    }
    /// `isDefEqBindingDomain fvars ds₂ k` with `k` a Lean action.
    #[lean_obj::lean_export("Lean.Meta.isDefEqBindingDomain", boxed)]
    pub fn is_def_eq_binding_domain_e(
        m: &mut MetaM<'_>,
        fvars: LArray<Expr>,
        ds2: LArray<Expr>,
        k: lean_obj::Obj,
    ) -> MetaResult<bool> {
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        let ds2: Vec<Expr> = ds2.iter().cloned().collect();
        super::is_def_eq_binding_domain(m, &fvars, &ds2, 0, &mut |m| {
            run_lean_action(m, &k).map(|b| b.unbox() == Some(1))
        })
    }
    /// `whenUndefDo x k`: `x`'s answer, or `k` when it is `undef` (both Lean actions).
    #[lean_obj::lean_export("Lean.Meta.whenUndefDo", boxed)]
    pub fn when_undef_do_e(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
        k: lean_obj::Obj,
    ) -> MetaResult<bool> {
        // `LBool`: false, true, undef.
        match run_lean_action(m, &x)?.unbox() {
            Some(0) => Ok(false),
            Some(1) => Ok(true),
            _ => run_lean_action(m, &k).map(|b| b.unbox() == Some(1)),
        }
    }

    /// `respectTransparencyAtTypes` in `CoreM`: both option flags set.
    #[lean_obj::lean_export("Lean.Meta.respectTransparencyAtTypes", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn respect_transparency_at_types_core(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> MetaResult<bool> {
        let f = lean_types::lean::core_m::ContextApi::option_flags(m.ctx());
        Ok(f & super::FLAG_RESPECT_TRANSPARENCY_TYPES != 0
            && f & super::FLAG_RESPECT_TRANSPARENCY != 0)
    }

    #[lean_obj::lean_export("Lean.Meta.mkAuxMVar", boxed)]
    pub fn mk_aux_mvar(
        m: &mut MetaM<'_>,
        lctx: LocalContext,
        local_insts: LArray<LocalInstance>,
        ty: Expr,
        num_scope_args: Nat,
    ) -> MetaResult<Expr> {
        Ok(super::mk_aux_mvar(m, lctx, local_insts, ty, num_scope_args))
    }

    #[lean_obj::lean_export("Lean.Meta.isListLevelDefEqAux", boxed)]
    pub fn is_list_level_def_eq_aux(
        m: &mut MetaM<'_>,
        us: List<Level>,
        vs: List<Level>,
    ) -> MetaResult<bool> {
        super::is_list_level_def_eq_aux(m, &us, &vs)
    }

    // The helpers' own entries (the module's sweep).

    use lean_types::lean::data::l_bool::LBool as LeanLBool;
    fn ll(b: LBool) -> LeanLBool {
        match b {
            LBool::False => LeanLBool::False,
            LBool::True => LeanLBool::True,
            LBool::Undef => LeanLBool::Undef,
        }
    }
    fn arr(a: &LArray<Expr>) -> Vec<Expr> {
        a.iter().cloned().collect()
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqEtaStruct", boxed)]
    pub fn is_def_eq_eta_struct(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_eta_struct(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqBinding", boxed)]
    pub fn is_def_eq_binding_e(m: &mut MetaM<'_>, a: Expr, b: &Expr) -> MetaResult<bool> {
        super::is_def_eq_binding(m, &a, b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.checkTypesAndAssign", boxed)]
    pub fn check_types_and_assign_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::check_types_and_assign(m, &a, &b)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.synthInstanceTypedMVarAndUnify",
        boxed
    )]
    pub fn synth_instance_typed_mvar_and_unify_e(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<bool> {
        super::synth_instance_typed_mvar_and_unify(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.processAssignment", boxed)]
    pub fn process_assignment_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::process_assignment(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.processAssignment'", boxed)]
    pub fn process_assignment_prime_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::process_assignment_prime(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.tryHeuristic", boxed)]
    pub fn try_heuristic_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::try_heuristic(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqOnFailure", boxed)]
    pub fn is_def_eq_on_failure_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_on_failure(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqProj", boxed)]
    pub fn is_def_eq_proj_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_proj(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqApp", boxed)]
    pub fn is_def_eq_app_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_app(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqUnitLike", boxed)]
    pub fn is_def_eq_unit_like_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_unit_like(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqAppFallback", boxed)]
    pub fn is_def_eq_app_fallback_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_def_eq_app_fallback(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isExprDefEqExpensive", boxed)]
    pub fn is_expr_def_eq_expensive_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq_expensive(m, &a, &b)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqEta", boxed, ret_repr = u8)]
    pub fn is_def_eq_eta_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_eta(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqDelta", boxed, ret_repr = u8)]
    pub fn is_def_eq_delta_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_delta(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqProofIrrel", boxed, ret_repr = u8)]
    pub fn is_def_eq_proof_irrel_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_proof_irrel(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqQuick", boxed, ret_repr = u8)]
    pub fn is_def_eq_quick_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_quick(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqQuickOther", boxed, ret_repr = u8)]
    pub fn is_def_eq_quick_other_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_quick_other(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqQuickMVarMVar", boxed, ret_repr = u8)]
    pub fn is_def_eq_quick_mvar_mvar_e(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<LeanLBool> {
        super::is_def_eq_quick_mvar_mvar(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqProjInst", boxed, ret_repr = u8)]
    pub fn is_def_eq_proj_inst_e(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_proj_inst(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqLateSpecialCases", boxed, ret_repr = u8)]
    pub fn is_def_eq_late_special_cases_e(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<LeanLBool> {
        super::is_def_eq_late_special_cases(m, &a, &b).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.trySynthPending", boxed)]
    pub fn try_synth_pending_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::try_synth_pending(m, &e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqArgs", boxed)]
    pub fn is_def_eq_args_e(
        m: &mut MetaM<'_>,
        f: Expr,
        args1: &LArray<Expr>,
        args2: &LArray<Expr>,
    ) -> MetaResult<bool> {
        super::is_def_eq_args(m, &f, &arr(args1), &arr(args2))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.checkTypesForInstanceTypedMVarAssignment",
        boxed
    )]
    pub fn check_types_for_instance_typed_mvar_assignment_e(
        m: &mut MetaM<'_>,
        mvar_type: Expr,
        v_type: Expr,
        v: Expr,
    ) -> MetaResult<bool> {
        super::check_types_for_instance_typed_mvar_assignment(m, &mvar_type, &v_type, &v)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.processAssignmentFOApproxAux",
        boxed
    )]
    pub fn process_assignment_fo_approx_aux_e(
        m: &mut MetaM<'_>,
        mvar: Expr,
        args: &LArray<Expr>,
        v: Expr,
    ) -> MetaResult<bool> {
        super::process_assignment_fo_approx_aux(m, &mvar, &arr(args), &v)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.processAssignmentFOApprox",
        boxed
    )]
    pub fn process_assignment_fo_approx_e(
        m: &mut MetaM<'_>,
        mvar: Expr,
        args: LArray<Expr>,
        v: Expr,
    ) -> MetaResult<bool> {
        super::process_assignment_fo_approx(m, &mvar, &arr(&args), &v)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.simpAssignmentArg", boxed)]
    pub fn simp_assignment_arg_e(m: &mut MetaM<'_>, arg: Expr) -> MetaResult<Expr> {
        super::simp_assignment_arg(m, &arg)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.assignConst", boxed)]
    pub fn assign_const_e(
        m: &mut MetaM<'_>,
        mvar: Expr,
        num_args: Nat,
        v: Expr,
    ) -> MetaResult<bool> {
        super::assign_const(m, &mvar, super::nat_usize(&num_args), &v)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDeltaCandidate?", boxed)]
    pub fn is_delta_candidate_q_e(
        m: &mut MetaM<'_>,
        t: &Expr,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        Ok(lean_types::Option::from_option(
            super::is_delta_candidate_q(m, t)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqLeft", boxed, ret_repr = u8)]
    pub fn is_def_eq_left_e(m: &mut MetaM<'_>, f: Name, t: Expr, s: Expr) -> MetaResult<LeanLBool> {
        super::is_def_eq_left(m, &f, t, s).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqRight", boxed, ret_repr = u8)]
    pub fn is_def_eq_right_e(
        m: &mut MetaM<'_>,
        f: Name,
        t: Expr,
        s: Expr,
    ) -> MetaResult<LeanLBool> {
        super::is_def_eq_right(m, &f, t, s).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqLeftRight", boxed, ret_repr = u8)]
    pub fn is_def_eq_left_right_e(
        m: &mut MetaM<'_>,
        f: Name,
        t: Expr,
        s: Expr,
    ) -> MetaResult<LeanLBool> {
        super::is_def_eq_left_right(m, &f, t, s).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.unfoldBothDefEq", boxed, ret_repr = u8)]
    pub fn unfold_both_def_eq_e(
        m: &mut MetaM<'_>,
        f: Name,
        t: Expr,
        s: Expr,
    ) -> MetaResult<LeanLBool> {
        super::unfold_both_def_eq(m, &f, &t, &s).map(ll)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.sameHeadSymbol", boxed)]
    pub fn same_head_symbol_e(t: &Expr, s: &Expr) -> bool {
        super::same_head_symbol(t, s)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isAssigned", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_assigned_e(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
        Ok(super::is_assigned(m, e))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.expandDelayedAssigned?", boxed, red_arg(x0, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn expand_delayed_assigned_q_e(
        m: &mut MetaM<'_>,
        t: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(
            super::expand_delayed_assigned_q(m, &t)?,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isAssignable", boxed)]
    pub fn is_assignable_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_assignable(m, &e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.etaEq", boxed)]
    pub fn eta_eq_e(t: Expr, s: &Expr) -> bool {
        super::eta_eq(&t, s)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqMVarSelf", boxed)]
    pub fn is_def_eq_mvar_self_e(
        m: &mut MetaM<'_>,
        mvar: Expr,
        args1: &LArray<Expr>,
        args2: &LArray<Expr>,
    ) -> MetaResult<bool> {
        super::is_def_eq_mvar_self(m, &mvar, &arr(args1), &arr(args2))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.consumeLetIfZeta", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn consume_let_if_zeta_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        Ok(super::consume_let_if_zeta(m, &e).clone())
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isDefEqProjDelta", boxed)]
    pub fn is_def_eq_proj_delta_e(
        m: &mut MetaM<'_>,
        t: Expr,
        s: Expr,
        i: &Nat,
    ) -> MetaResult<bool> {
        super::is_def_eq_proj_delta(m, &t, &s, super::nat_usize(i))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.whnfCoreAtDefEq", boxed)]
    pub fn whnf_core_at_def_eq_e(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::whnf_core_at_def_eq(m, e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isNonTrivialRegular", boxed)]
    pub fn is_non_trivial_regular_e(
        m: &mut MetaM<'_>,
        info: lean_types::lean::declaration::DefinitionVal,
    ) -> MetaResult<bool> {
        super::is_non_trivial_regular(m, &info)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.isNonTrivialRegular.isSimple", boxed, red_arg(x0 borrowed), red_arg_boxed)]
    pub fn is_simple_e(e: &Expr, allow_app: bool) -> bool {
        super::is_simple(e, allow_app)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheck", boxed)]
    pub fn type_occurs_check_e(mctx: MetavarContext, id: &MVarId, v: Expr) -> bool {
        super::type_occurs_check(&mctx, id, &v)
    }
    /// `typeOccursCheckImp mctx mvarId v` (private): the implementation `typeOccursCheck` runs.
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.typeOccursCheckImp", boxed)]
    pub fn type_occurs_check_imp_e(mctx: MetavarContext, id: &MVarId, v: Expr) -> bool {
        super::type_occurs_check(&mctx, id, &v)
    }
    /// `CheckAssignmentQuick.checkImpl hasCtxLocals mctx lctx mvarDecl mvarId fvars e`: the unsafe
    /// implementation `CheckAssignmentQuick.check` runs (the same function; inlined user code
    /// calls it by name).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Meta.CheckAssignmentQuick.checkImpl", boxed)]
    pub fn check_assignment_quick_impl(
        has_ctx_locals: bool,
        mctx: &MetavarContext,
        lctx: &LocalContext,
        mvar_decl: &MetavarDecl,
        mvar_id: &MVarId,
        fvars: &lean_obj::LArray<Expr>,
        e: Expr,
    ) -> bool {
        let lctx = lctx.clone();
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        super::check_assignment_quick(has_ctx_locals, mctx, &lctx, mvar_decl, mvar_id, &fvars, &e)
    }
    use super::*;

    fn lbool_u8(b: LBool) -> u8 {
        match b {
            LBool::False => 0,
            LBool::True => 1,
            LBool::Undef => 2,
        }
    }

    /// `isExprDefEqAuxImpl t s` (`@[export lean_is_expr_def_eq]`).
    #[lean_obj::lean_export("Lean.Meta.isExprDefEqAuxImpl", symbol = "lean_is_expr_def_eq", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn is_expr_def_eq_aux_impl(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        super::is_expr_def_eq_aux_impl(m, t, s)
    }

    /// `checkedAssignImpl mvarId val` (`@[export lean_checked_assign]`).
    #[lean_obj::lean_export("Lean.Meta.checkedAssignImpl", symbol = "lean_checked_assign", boxed)]
    pub fn checked_assign_impl(m: &mut MetaM<'_>, id: MVarId, val: Expr) -> MetaResult<bool> {
        super::checked_assign_impl(m, id, val)
    }

    /// `checkAssignment mvarId fvars v`.
    #[lean_obj::lean_export("Lean.Meta.checkAssignment", boxed)]
    pub fn check_assignment(
        m: &mut MetaM<'_>,
        id: MVarId,
        fvars: LArray<Expr>,
        v: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        super::check_assignment(m, &id, &fvars, &v).map(lean_types::Option::from_option)
    }

    /// `isDefEqNat s t`.
    #[lean_obj::lean_export("Lean.Meta.isDefEqNat", boxed, ret_repr = u8)]
    pub fn is_def_eq_nat(m: &mut MetaM<'_>, s: Expr, t: Expr) -> MetaResult<u8> {
        super::is_def_eq_nat(m, &s, &t).map(lbool_u8)
    }

    /// `isDefEqStringLit s t`.
    pub fn is_def_eq_string_lit(m: &mut MetaM<'_>, s: Expr, t: Expr) -> MetaResult<u8> {
        super::is_def_eq_string_lit(m, &s, &t).map(lbool_u8)
    }

    /// `isAbstractedUnassignedMVar e`.
    #[lean_obj::lean_export("Lean.Meta.isAbstractedUnassignedMVar", boxed)]
    pub fn is_abstracted_unassigned_mvar(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_abstracted_unassigned_mvar(m, &e)
    }

    /// `isEtaUnassignedMVar e`.
    #[lean_obj::lean_export("Lean.Meta.isEtaUnassignedMVar", boxed)]
    pub fn is_eta_unassigned_mvar(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::is_eta_unassigned_mvar(m, &e)
    }

    /// `spineMVarsAdmissible e`.
    #[lean_obj::lean_export("Lean.Meta.spineMVarsAdmissible", boxed)]
    pub fn spine_mvars_admissible(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
        super::spine_mvars_admissible(m, &e)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_CheckAssignment_instMonadCacheExprCheckAssignmentM___private__1___boxed" / 8;
        pap fn p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_3_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_CheckAssignment_instMonadCacheExprCheckAssignmentM___private__3___boxed" / 9;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM", module = "Lean.Meta.ExprDefEq")] pub c_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm "Lean.Meta.CheckAssignment.instMonadCacheExprCheckAssignmentM" = {
        let v936_x_1 = obj(p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_3_boxed_0());
        let v936_x_2 = obj(p_l_lean_meta_checkassignment_instmonadcacheexprcheckassignmentm_private_1_boxed_0());
        ctor(0, [v936_x_2.clone(), v936_x_1.clone()], 0).finish()
    } }
}
