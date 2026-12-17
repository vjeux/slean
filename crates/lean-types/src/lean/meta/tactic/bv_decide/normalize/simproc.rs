//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Simproc`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.OpCache")]
pub struct OpCache {
    one_width_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, crate::init::prelude::Name>,
        crate::lean::expr::Expr,
    >,
    extract_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::lean::meta::sym::expr_ptr::ExprPtr,
            crate::Prod<
                crate::lean::meta::sym::expr_ptr::ExprPtr,
                crate::lean::meta::sym::expr_ptr::ExprPtr,
            >,
        >,
        crate::lean::expr::Expr,
    >,
    append_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::lean::meta::sym::expr_ptr::ExprPtr,
            crate::Prod<
                crate::lean::meta::sym::expr_ptr::ExprPtr,
                crate::lean::meta::sym::expr_ptr::ExprPtr,
            >,
        >,
        crate::lean::expr::Expr,
    >,
    statistics:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct OpCache;
}
