//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/InferType.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `inferType` and `getLevel` cached by address in `Sym.State`, with
//! maximally shared types, and `mkEqRefl`, over the uncached `inferTypeWithoutCache` and `getLevelWithoutCache`.
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::name;
use lean_calls::lean::meta::basic::infer_type as meta_infer_type;
use lean_calls::lean::meta::infer_type::get_level as meta_get_level;
use lean_calls::lean::meta::sym::sym_m::share_common_inc;
use lean_containers::PersistentHashMapExt;
use lean_obj::Value;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

name! {
    EQ_REFL = "Eq.refl",
}

/// `withReader (fun c => { c with cacheInferType := false }) x`.
fn without_cache<R>(m: &mut MetaM<'_>, x: impl FnOnce(&mut MetaM<'_>) -> Res<R>) -> Res<R> {
    let ctx = m.ctx().clone().with_cache_infer_type(false);
    m.with_ctx(&ctx, |m| x(m))
}

/// `inferType e`: the type of `e`, maximally shared, cached by `e`'s address.
pub fn infer_type(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    type Cache = PersistentHashMap<ExprPtr, Expr>;
    let key = ExprPtr::mk(e.clone());
    if let Some(t) = s.with_state(|st| Cache::cast_ref(st.infer_type()).find(&key).cloned()) {
        return Ok(t);
    }
    let t = infer_type_without_cache(s.inner_mut(), e)?;
    let t = share_common_inc(s, t)?;
    let mut st = s.state();
    st.update(|st| {
        let cache = Cache::from_obj(st.infer_type().clone()).insert(key, t.clone());
        st.with_infer_type(cache.into_obj())
    });
    Ok(t)
}

/// `getLevel type`, cached by `type`'s address.
pub fn get_level(s: &mut SymM<'_>, ty: Expr) -> Res<Level> {
    type Cache = PersistentHashMap<ExprPtr, Level>;
    let key = ExprPtr::mk(ty.clone());
    if let Some(u) = s.with_state(|st| Cache::cast_ref(st.get_level()).find(&key).cloned()) {
        return Ok(u);
    }
    let u = get_level_without_cache(s.inner_mut(), ty)?;
    let mut st = s.state();
    st.update(|st| {
        let cache = Cache::from_obj(st.get_level().clone()).insert(key, u.clone());
        st.with_get_level(cache.into_obj())
    });
    Ok(u)
}

/// `mkEqRefl e`: `@Eq.refl α e` at `e`'s type's universe.
pub fn mk_eq_refl(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let ty = infer_type(s, e.clone())?;
    let u = get_level(s, ty.clone())?;
    let refl = Expr::r#const(
        EQ_REFL.get().clone(),
        lean_types::List::cons(u, lean_types::List::nil()),
    );
    Ok(Expr::app(Expr::app(refl, ty), e))
}

/// `inferTypeWithoutCache e`: `Meta.inferType e` without `MetaM`'s type cache.
pub fn infer_type_without_cache(m: &mut MetaM<'_>, e: Expr) -> Res<Expr> {
    without_cache(m, |m| meta_infer_type(m, e))
}

/// `getLevelWithoutCache type`: `Meta.getLevel type` without `MetaM`'s type cache.
pub fn get_level_without_cache(m: &mut MetaM<'_>, ty: Expr) -> Res<Level> {
    without_cache(m, |m| meta_get_level(m, ty))
}
