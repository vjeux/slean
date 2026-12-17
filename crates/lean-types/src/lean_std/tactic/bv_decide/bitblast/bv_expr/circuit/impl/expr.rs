//! Lean module `Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Tactic.BVDecide.BVExpr.Cache", trivial)]
pub struct Cache {
    map: crate::lean_std::data::d_hash_map::basic::DHashMap<Key, lean_obj::Obj>,
}

#[lean_obj::lean_struct("Std.Tactic.BVDecide.BVExpr.Cache.Key")]
pub struct Key {
    w: lean_obj::Nat,
    expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
}

#[lean_obj::lean_struct("Std.Tactic.BVDecide.BVExpr.WithCache")]
pub struct WithCache<T0> {
    val: T0,
    cache: Cache,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Cache;
    pub struct Key;
    pub struct WithCache<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
