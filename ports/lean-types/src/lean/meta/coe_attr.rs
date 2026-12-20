//! Lean module `Lean.Meta.CoeAttr`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.CoeFnInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <CoeFnInfo as CoeFnInfoApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <CoeFnType as crate::derive::Inhabited>::default_value()))]
pub struct CoeFnInfo {
    num_args: lean_obj::Nat,
    coercee: lean_obj::Nat,
    #[lean(scalar = u8)]
    r#type: CoeFnType,
}

#[lean_obj::lean_enum("Lean.Meta.CoeFnType")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::coe_attr::CoeFnType::Coe)]
pub enum CoeFnType {
    Coe,
    CoeFun,
    CoeSort,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CoeFnInfo;
}
