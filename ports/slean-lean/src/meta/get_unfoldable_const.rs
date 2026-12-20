//! Port of Lean v4.36.0's `src/Lean/Meta/GetUnfoldableConst.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: which constants `whnf` may unfold at the
//! current transparency.

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta::imports::{self as lean, MetaResult};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::environment::ConstantKind;
use lean_types::lean::meta::basic::Config as MetaConfig;

crate::static_name! {
    N_OF_NAT = "OfNat.ofNat";
    N_NAT_CAST = "NatCast.natCast";
    N_ZERO = "Zero.zero";
    N_ONE = "One.one";
    N_DEC_EQ = "decEq";
    N_NAT_DEC_EQ = "Nat.decEq";
    N_CHAR_OF_NAT = "Char.ofNat";
    N_CHAR_OF_NAT_AUX = "Char.ofNatAux";
    N_STRING_DEC_EQ = "String.decEq";
    N_LIST_HAS_DEC_EQ = "List.hasDecEq";
    N_FIN_OF_NAT = "Fin.ofNat";
    N_UINT8_OF_NAT = "UInt8.ofNat";
    N_UINT8_DEC_EQ = "UInt8.decEq";
    N_UINT16_OF_NAT = "UInt16.ofNat";
    N_UINT16_DEC_EQ = "UInt16.decEq";
    N_UINT32_OF_NAT = "UInt32.ofNat";
    N_UINT32_DEC_EQ = "UInt32.decEq";
    N_UINT64_OF_NAT = "UInt64.ofNat";
    N_UINT64_DEC_EQ = "UInt64.decEq";
    N_HMOD = "HMod.hMod";
    N_MOD = "Mod.mod";
}

/// `ReducibilityStatus` constructor indices.
const STATUS_REDUCIBLE: u8 = 0;
const STATUS_IRREDUCIBLE: u8 = 2;
const STATUS_IMPLICIT_REDUCIBLE: u8 = 3;
const STATUS_INSTANCE_REDUCIBLE: u8 = 4;

fn info_name(info: &ConstantInfo) -> &Name {
    match info.view() {
        ConstantInfoView::AxiomInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::DefnInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::ThmInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::OpaqueInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::QuotInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::InductInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::CtorInfo { val } => val.to_constant_val().name(),
        ConstantInfoView::RecInfo { val } => val.to_constant_val().name(),
    }
}

/// `canUnfoldDefault cfg info`.
pub fn can_unfold_default(m: &MetaM<'_>, cfg: &MetaConfig, info: &ConstantInfo) -> bool {
    m.with_env_ref(|env| can_unfold_default_env(env, cfg, info))
}

/// `canUnfoldDefault cfg info` over the environment (its only `CoreM` read). The status comes
/// from slean-env's `getReducibilityStatusCore` called directly (borrowed arguments), not through
/// the compiled entry.
pub fn can_unfold_default_env(
    env: &lean_types::lean::environment::LeanEnvironment,
    cfg: &MetaConfig,
    info: &ConstantInfo,
) -> bool {
    can_unfold_name_env(env, cfg.transparency(), false, info_name(info))
}

/// `canUnfoldDefault` (or, with `at_matcher`, `canUnfoldAtMatcher`) at transparency `mode` of the
/// constant named `n`: what Step 3's native reductions ask (spec 027 FR15).
pub fn can_unfold_name_env(
    env: &lean_types::lean::environment::LeanEnvironment,
    mode: TransparencyMode,
    at_matcher: bool,
    n: &Name,
) -> bool {
    let status = || crate::env::reducibility_attrs::get_reducibility_status_core(env, n) as u8;
    let default = match mode {
        TransparencyMode::None => false,
        TransparencyMode::All => true,
        TransparencyMode::Default => status() != STATUS_IRREDUCIBLE,
        mode => {
            let s = status();
            s == STATUS_REDUCIBLE
                || (s == STATUS_INSTANCE_REDUCIBLE
                    && matches!(
                        mode,
                        TransparencyMode::Instances | TransparencyMode::Implicit
                    ))
                || (s == STATUS_IMPLICIT_REDUCIBLE && mode == TransparencyMode::Implicit)
        }
    };
    if default || !at_matcher {
        return default;
    }
    if crate::meta_match::match_::match_pattern_attr::exports::has_match_pattern_attribute(
        env.clone(),
        n.clone(),
    ) {
        return true;
    }
    [
        &N_OF_NAT,
        &N_NAT_CAST,
        &N_ZERO,
        &N_ONE,
        &N_DEC_EQ,
        &N_NAT_DEC_EQ,
        &N_CHAR_OF_NAT,
        &N_CHAR_OF_NAT_AUX,
        &N_STRING_DEC_EQ,
        &N_LIST_HAS_DEC_EQ,
        &N_FIN_OF_NAT,
        &N_UINT8_OF_NAT,
        &N_UINT8_DEC_EQ,
        &N_UINT16_OF_NAT,
        &N_UINT16_DEC_EQ,
        &N_UINT32_OF_NAT,
        &N_UINT32_DEC_EQ,
        &N_UINT64_OF_NAT,
        &N_UINT64_DEC_EQ,
        &N_HMOD,
        &N_MOD,
    ]
    .iter()
    .any(|c| n == c.get())
}

/// `canUnfoldAtMatcher cfg info`.
pub fn can_unfold_at_matcher(m: &MetaM<'_>, cfg: &MetaConfig, info: &ConstantInfo) -> bool {
    m.with_env_ref(|env| can_unfold_at_matcher_env(env, cfg, info))
}

/// `canUnfoldAtMatcher cfg info` over the environment (its only `CoreM` read).
pub fn can_unfold_at_matcher_env(
    env: &lean_types::lean::environment::LeanEnvironment,
    cfg: &MetaConfig,
    info: &ConstantInfo,
) -> bool {
    can_unfold_name_env(env, cfg.transparency(), true, info_name(info))
}

/// `canUnfold info`.
pub fn can_unfold(m: &mut MetaM<'_>, info: &ConstantInfo) -> MetaResult<bool> {
    can_unfold_ported(m, info)
}

/// `canUnfold info`: the context's `canUnfold?` predicate (a Lean closure
/// `Config → ConstantInfo → CoreM Bool`) when it has one, else `canUnfoldDefault`. The closure
/// `whnfMatcher` installs ([`can_unfold_at_matcher_pred`]) is answered natively.
pub fn can_unfold_ported(m: &mut MetaM<'_>, info: &ConstantInfo) -> MetaResult<bool> {
    use lean_obj::Value as _;
    let custom = m.context().can_unfold_q().get().cloned();
    if let Some(f) = custom {
        let cfg = m.config_ref().clone();
        if is_can_unfold_at_matcher_pred(&f) {
            return Ok(can_unfold_at_matcher(m, &cfg, info));
        }
        let f = lean_obj::closure::Closure::from_obj(f);
        let r = f
            .call(m.core_mut(), vec![cfg.into_obj(), info.clone().into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        return Ok(r.unbox() == Some(1));
    }
    let cfg = m.config_ref();
    Ok(can_unfold_default(m, &cfg, info))
}

lean_obj::import! {
    pap fn can_unfold_at_matcher_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_canUnfoldAtMatcher___boxed" / 5;
}

static CAN_UNFOLD_AT_MATCHER_PRED: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(can_unfold_at_matcher_pap()));

/// `canUnfoldAtMatcher` as the `canUnfold?` closure `withCanUnfoldPred canUnfoldAtMatcher`
/// installs (`whnfMatcher`, `Simp.dischargeEqnThmHypothesis?`): one shared object, so that
/// [`can_unfold_ported`] recognizes it.
pub fn can_unfold_at_matcher_pred() -> lean_obj::Obj {
    CAN_UNFOLD_AT_MATCHER_PRED.get().clone()
}

/// Whether `f` is [`can_unfold_at_matcher_pred`].
pub fn is_can_unfold_at_matcher_pred(f: &lean_obj::Obj) -> bool {
    f.ptr_eq(CAN_UNFOLD_AT_MATCHER_PRED.get())
}

/// `getUnfoldableConst? constName`: the definition, when the current transparency unfolds it.
/// The lookup is slean-env's native `findAsync?` (borrowed, no `Option` object).
pub fn get_unfoldable_const_q(m: &mut MetaM<'_>, n: &Name) -> MetaResult<Option<ConstantInfo>> {
    // `findAsync?` lent (slean-env's lending lookup): a definition's `ConstantInfo` (the task's
    // value, blocking as the compiled `Task.get`) is the only clone. An imported constant is lent
    // where it is, without the `ofConstantInfo` wrapper and its two tasks `findAsync?` builds
    // around it (lean4#15670).
    let found = m.with_env_ref(|env| {
        use crate::env::environment::AsyncOrInfo;
        crate::env::environment::find_async_either_with(env, n, false, |a| {
            a.map(|a| match (a.kind(), a) {
                (ConstantKind::Defn, AsyncOrInfo::Info(c)) => Some(c.clone()),
                (ConstantKind::Defn, AsyncOrInfo::Async(a)) => {
                    use lean_types::lean::environment::AsyncConstantInfoApi as _;
                    Some(a.const_info().get().clone())
                }
                _ => None,
            })
        })
    });
    let Some(defn) = found else {
        return lean::throw_unknown_constant::<lean_obj::Obj>(m, n.clone()).map(|_| None);
    };
    match defn {
        Some(info) => Ok(if can_unfold(m, &info)? {
            Some(info)
        } else {
            None
        }),
        None => Ok(None),
    }
}

/// `getUnfoldableConstNoEx? constName`.
pub fn get_unfoldable_const_no_ex_q(
    m: &mut MetaM<'_>,
    n: &Name,
) -> MetaResult<Option<ConstantInfo>> {
    let Some(info) = m.with_env_ref(|env| crate::env::environment::find_non_thm(env, n, false))
    else {
        return Ok(None);
    };
    match info.view() {
        ConstantInfoView::DefnInfo { .. } => Ok(if can_unfold(m, &info)? {
            Some(info)
        } else {
            None
        }),
        ConstantInfoView::AxiomInfo { .. } => {
            crate::meta::basic_state::record_unfold_axiom(m, n.clone());
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// `canUnfoldDefault cfg info`.
    #[lean_obj::lean_export("Lean.Meta.canUnfoldDefault", boxed)]
    pub fn can_unfold_default(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        cfg: &MetaConfig,
        info: &ConstantInfo,
    ) -> MetaResult<bool> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(m.with_env_ref(|env| super::can_unfold_default_env(env, cfg, info)))
    }
    /// `canUnfoldAtMatcher cfg info`.
    #[lean_obj::lean_export("Lean.Meta.canUnfoldAtMatcher", boxed)]
    pub fn can_unfold_at_matcher(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        cfg: &MetaConfig,
        info: &ConstantInfo,
    ) -> MetaResult<bool> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(m.with_env_ref(|env| super::can_unfold_at_matcher_env(env, cfg, info)))
    }

    /// `canUnfold info`.
    #[lean_obj::lean_export("Lean.Meta.canUnfold", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn can_unfold(m: &mut MetaM<'_>, info: ConstantInfo) -> MetaResult<bool> {
        super::can_unfold_ported(m, &info)
    }
    use super::*;

    /// `getUnfoldableConst? constName`.
    #[lean_obj::lean_export("Lean.Meta.getUnfoldableConst?", boxed)]
    pub fn get_unfoldable_const_q(
        m: &mut MetaM<'_>,
        n: Name,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        super::get_unfoldable_const_q(m, &n).map(lean_types::Option::from_option)
    }

    /// `getUnfoldableConstNoEx? constName`.
    #[lean_obj::lean_export("Lean.Meta.getUnfoldableConstNoEx?", boxed)]
    pub fn get_unfoldable_const_no_ex_q(
        m: &mut MetaM<'_>,
        n: Name,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        super::get_unfoldable_const_no_ex_q(m, &n).map(lean_types::Option::from_option)
    }
}
