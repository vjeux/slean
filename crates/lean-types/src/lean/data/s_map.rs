//! Lean module `Lean.Data.SMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.SMap")]
pub struct SMap<T0, T1> {
    #[lean("stage₁")]
    stage1: bool,
    #[lean("map₁")]
    map1: crate::lean_std::data::hash_map::basic::HashMap<T0, T1>,
    #[lean("map₂")]
    map2: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
