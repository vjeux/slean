//! `dsimp`'s entry and its cache, on SAFETY.md's safe API (Copyright Lean FRO and Microsoft
//! Corporation, Apache 2.0):
//! - `src/Lean/Meta/Tactic/Simp/Main.lean`: `dsimpImpl` (`@[export lean_dsimp]`), which the native
//!   engine answers (spec 027 FR27);
//! - `src/Lean/Meta/Tactic/Simp/Types.lean`: `Simp.State.dsimpCache`, an `ExprStructMap Expr`
//!   (a `Std.HashMap` keyed by `ExprStructEq`), where a native run's `dsimp`s are written.

#![forbid(unsafe_code)]

use crate::simp::runtime::*;
use crate::simp::types::R;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;
use slean_rt::containers::key::KeyOps;

/// `ExprStructEq`'s `Hashable` (`Expr.hash`) and `BEq` (`Expr.equal`) on the cache's keys.
struct ExprStructEqOps;

impl KeyOps for ExprStructEqOps {
    fn hash(&self, k: &Obj) -> u64 {
        lean_types::expr_data::ExprDataApi::hash(Expr::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.addr() == b.addr()
            || slean_leanobj::expr_eq::expr_equal(Expr::cast_ref(a), Expr::cast_ref(b))
    }
}

/// `cache[e]?` on a `dsimp` cache (`Simp.State.dsimpCache`, an `ExprStructMap Expr`).
pub(crate) fn dsimp_cache_find<'a>(cache: &'a Obj, e: &Expr) -> Option<&'a Expr> {
    let r = slean_rt::containers::hash_map::raw::find_entry(&ExprStructEqOps, cache, e.as_obj());
    r.map(|(_, r)| Expr::cast_ref(r))
}

/// `cache.insert e r` on a `dsimp` cache.
pub(crate) fn dsimp_cache_insert(cache: Obj, e: &Expr, r: &Expr) -> Obj {
    slean_rt::containers::hash_map::raw::insert(
        &ExprStructEqOps,
        cache,
        e.clone().into_obj(),
        r.clone().into_obj(),
        true,
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `dsimpImpl e` (`@[export lean_dsimp]`): a call Lean's code makes (a simproc's or a
    /// tactic's `Simp.dsimp` on a term, from a closure the native simp runs or not), answered by
    /// the native engine as `Simp.dsimpMain`'s are (spec 027 FR27).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.dsimpImpl", symbol = "lean_dsimp", monad = MetaSimpM, owned_slots = [0, 1, 2, 3, 4, 5, 6], boxed)]
    pub fn dsimp_impl(m: &mut SimpM<'_>, e: Expr) -> R<Expr> {
        use crate::meta::arena::simp_native;
        let p = simp_native::promote_dsimp(m, &e, simp_native::Reads::State)?;
        simp_native::apply_dsimp(m, p)
    }
}
