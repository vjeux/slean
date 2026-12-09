//! Port of Lean v4.36.0's `src/Lean/Meta/FunInfo.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `getFunInfo`/`getFunInfoNArgs` answer from the `MetaM` cache
//! (`checkFunInfoCache`'s lookup) in Rust; a miss runs the compiled `getFunInfoAux`, which computes
//! the information (through `realizeValue` for constants) and caches it.

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_containers::PersistentHashMapExt as _;
use lean_obj::Nat;
use lean_types::lean::meta::basic::{
    CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, FunInfo, FunInfoApi as _, InfoCacheKey,
    InfoCacheKeyApi as _, StateApi as _,
};
use slean_core::rt::views::*;

/// `getFunInfoAux fn maxArgs?`: the cache lookup of `checkFunInfoCache`, then the compiled body.
pub fn get_fun_info_aux(m: &mut MetaM<'_>, f: &Expr, max_args: Option<Nat>) -> MetaResult<FunInfo> {
    let key = InfoCacheKey::mk(
        m.context().keyed_config().key(),
        f.clone(),
        lean_types::Option::from_option(max_args.clone()),
    );
    if let Some(info) = m.with_state(|s| s.cache().fun_info().find(&key).cloned()) {
        return Ok(info);
    }
    lc::meta::fun_info::get_fun_info_aux(m, f.clone(), lean_types::Option::from_option(max_args))
}

/// `getFunInfo fn maxArgs?`.
pub fn get_fun_info(m: &mut MetaM<'_>, f: &Expr, max_args: Option<Nat>) -> MetaResult<FunInfo> {
    get_fun_info_aux(m, f, max_args)
}

/// `getFunInfoNArgs fn nargs`.
pub fn get_fun_info_n_args(m: &mut MetaM<'_>, f: &Expr, nargs: usize) -> MetaResult<FunInfo> {
    get_fun_info_aux(m, f, Some(Nat::small(nargs)))
}

/// `FunInfo.getArity info`.
pub fn get_arity(info: &FunInfo) -> usize {
    info.param_info().len()
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    pub fn get_fun_info(
        m: &mut MetaM<'_>,
        f: Expr,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, max_args.get().cloned())
    }
    pub fn get_fun_info_n_args(m: &mut MetaM<'_>, f: Expr, nargs: Nat) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, Some(nargs))
    }
}
