//! Port of Lean v4.36.0's `src/Lean/Meta/FunInfo.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: what `getFunInfo` keeps of a function's parameters, in Meta's cache
//! and in the environment (`checkFunInfoCache`). The native engine works it out
//! ([`crate::meta::arena::fun_info`]).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::lean::meta::basic::FunInfo;
use lean_types::monad::MetaFamily;
use slean_rt::containers::PersistentHashMapExt as _;

lean_obj::global! {
    /// `instBEqFunInfoEnvCacheKey` (private, FunInfo.lean:20, derived).
    pub static INST_BEQ_FUN_INFO_ENV_CACHE_KEY: Obj =
        "l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey";
    /// `instHashableFunInfoEnvCacheKey` (private, derived).
    pub static INST_HASHABLE_FUN_INFO_ENV_CACHE_KEY: Obj =
        "l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey";
    /// `instTypeNameFunInfoEnvCacheKey` (private, derived).
    pub static INST_TYPE_NAME_FUN_INFO_ENV_CACHE_KEY: Obj =
        "l___private_Lean_Meta_FunInfo_0__Lean_Meta_instTypeNameFunInfoEnvCacheKey";
    /// `instTypeNameFunInfo` (Meta/Basic.lean, derived).
    pub static INST_TYPE_NAME_FUN_INFO: Obj = "l_Lean_Meta_instTypeNameFunInfo";
}

/// `getFunInfoAux fn maxArgs?`, as `checkFunInfoCache` keeps it: from Meta's cache, else worked out,
/// once for all threads that see a constant without universe metavariables (`realizeValue c { c, ls,
/// maxArgs? }`), and filed in Meta's cache either way.
fn get_fun_info_aux(m: &mut MetaM<'_>, f: &Expr, max_args: Option<Nat>) -> MetaResult<FunInfo> {
    // (no type has 2^32 parameters: more than that asks for all of them)
    let n = max_args
        .as_ref()
        .and_then(|n| u32::try_from(n.to_u64()?).ok());
    let n = n.map_or(usize::MAX, |n| n as usize);
    let max_args = lean_types::Option::from_option(max_args);
    let key = crate::meta::basic_state::mk_info_cache_key(m, f.clone(), max_args.clone());
    let found = m.with_state(|s| s.cache().fun_info().find(&key).cloned());
    if let Some(info) = found {
        return Ok(info);
    }
    let info = match f.view() {
        ExprView::Const { decl_name, us } if !us.iter().any(|l| l.has_mvar()) => {
            // `{ c, ls, maxArgs? : FunInfoEnvCacheKey }`.
            let env_key = Obj::new_ctor(
                0,
                [
                    decl_name.clone().into_obj(),
                    us.clone().into_obj(),
                    max_args.into_obj(),
                ],
                0,
            )
            .finish();
            // The function is the closure's capture (spec 003 FR13).
            let analyze = Closure::from_monadic_fn_with::<MetaFamily>(
                vec![f.clone().into_obj()],
                0,
                move |m, caps, _| match crate::meta::arena::fun_info(m, Expr::cast_ref(&caps[0]), n)
                {
                    Ok(v) => Ok(v.into_obj()),
                    Err(e) => Err(e.into_obj()),
                },
            );
            FunInfo::from_obj(crate::meta::realize::realize_value(
                m,
                Value::from_obj(INST_BEQ_FUN_INFO_ENV_CACHE_KEY.get().clone()),
                Value::from_obj(INST_HASHABLE_FUN_INFO_ENV_CACHE_KEY.get().clone()),
                Value::from_obj(INST_TYPE_NAME_FUN_INFO_ENV_CACHE_KEY.get().clone()),
                Value::from_obj(INST_TYPE_NAME_FUN_INFO.get().clone()),
                decl_name.clone(),
                env_key,
                analyze.into_obj(),
            )?)
        }
        _ => crate::meta::arena::fun_info(m, f, n)?,
    };
    let kept = info.clone();
    crate::meta::basic_state::modify_cache(m, |c| c.update_fun_info(|map| map.insert(key, kept)));
    Ok(info)
}

/// `getFunInfo fn`'s answer, if Meta's cache has it.
pub(crate) fn known_fun_info(m: &MetaM<'_>, f: &Expr) -> Option<FunInfo> {
    let key = crate::meta::basic_state::mk_info_cache_key(m, f.clone(), lean_types::Option::none());
    m.with_state(|s| s.cache().fun_info().find(&key).cloned())
}

/// `getFunInfo fn maxArgs?`.
pub fn get_fun_info(m: &mut MetaM<'_>, f: &Expr, max_args: Option<Nat>) -> MetaResult<FunInfo> {
    get_fun_info_aux(m, f, max_args)
}

/// `getFunInfoNArgs fn nargs`.
pub fn get_fun_info_n_args(m: &mut MetaM<'_>, f: &Expr, nargs: usize) -> MetaResult<FunInfo> {
    get_fun_info_aux(m, f, Some(Nat::small(nargs)))
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux", boxed)]
    pub fn get_fun_info_aux(
        m: &mut MetaM<'_>,
        f: Expr,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, max_args.get().cloned())
    }
    #[lean_obj::lean_export("Lean.Meta.getFunInfo", boxed)]
    pub fn get_fun_info(
        m: &mut MetaM<'_>,
        f: Expr,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, max_args.get().cloned())
    }
    #[lean_obj::lean_export("Lean.Meta.getFunInfoNArgs", boxed)]
    pub fn get_fun_info_n_args(m: &mut MetaM<'_>, f: Expr, nargs: Nat) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, Some(nargs))
    }
    #[lean_obj::lean_export("Lean.Meta.FunInfo.getArity", boxed)]
    pub fn get_arity(info: &FunInfo) -> Nat {
        Nat::small(info.param_info().len())
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.instImpl._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65", module = "Lean.Meta.FunInfo")] pub c_private_lean_meta_funinfo_0_lean_meta_instimpl_lean_meta_funinfo_117766202_hygctx_hyg_65 "_private.Lean.Meta.FunInfo.0.Lean.Meta.instImpl._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Meta.FunInfo.0.Lean.Meta.FunInfoEnvCacheKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.instTypeNameFunInfoEnvCacheKey", module = "Lean.Meta.FunInfo")] pub c_private_lean_meta_funinfo_0_lean_meta_insttypenamefuninfoenvcachekey "_private.Lean.Meta.FunInfo.0.Lean.Meta.instTypeNameFunInfoEnvCacheKey" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Meta.FunInfo.0.Lean.Meta.FunInfoEnvCacheKey")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fun_info/derived.rs"]
pub mod derived;
