//! Lean module `Lean.Meta.Sym.AlphaShareCommon`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.AlphaKey", trivial)]
pub struct AlphaKey {
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.AlphaShareCommon.Context")]
pub struct Context {
    env: crate::lean::environment::LeanEnvironment,
    check_reducible: bool,
    check_proj: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.AlphaShareCommon.State", trivial)]
pub struct AlphaShareCommonState {
    set: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.State")]
pub struct SymState {
    map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::lean::expr::Expr,
    >,
    set: lean_obj::Obj,
}

/// `Hash`/`Eq` of [`AlphaKey`] from Lean's instances (spec 026 FR8).
impl lean_obj::HashEq for kinds::AlphaKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Sym_instHashableAlphaKey___private__1(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Sym_instBEqAlphaKey___private__1(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AlphaKey;
    pub struct Context;
    pub struct AlphaShareCommonState;
    pub struct SymState;
}
