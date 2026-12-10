//! Port of `recordLocalHyp` from Lean v4.36.0's
//! `src/Lean/Meta/Tactic/BVDecide/Normalize/CollectHyps.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): a local hypothesis as a `bv_decide` `Hyp`. The collection driver stays compiled.

use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    Hyp, HypApi, HypSource, HypSourceApi,
};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `recordLocalHyp fvarId`: the hypothesis' name, its type (`instantiateMVarsS`), the free
/// variable as its proof, and its source.
pub fn record_local_hyp(s: &mut SymM<'_>, fvar_id: &FVarId) -> Res<Hyp> {
    let name = lean_calls::lean::meta::basic::get_user_name(s.inner_mut(), fvar_id.clone())?;
    let ty = lean_calls::lean::meta::basic::get_type(s.inner_mut(), fvar_id.clone())?;
    let ty = crate::instantiate_mvars_s::instantiate_mvars_s(s, ty)?;
    Ok(Hyp::mk(
        name,
        ty,
        Expr::fvar(fvar_id.clone()),
        HypSource::lctx(fvar_id.clone()),
    ))
}

/// `recordLocalHyp fvarId`.
pub fn entry_record_local_hyp(s: &mut SymM<'_>, fvar_id: FVarId) -> Res<Hyp> {
    record_local_hyp(s, &fvar_id)
}
