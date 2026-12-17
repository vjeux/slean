//! Lean module `Lean.AuxRecursor`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.NoConfusionInfo")]
#[derive(LeanInhabited)]
#[lean(default = <NoConfusionInfo as NoConfusionInfoApi>::regular(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub enum NoConfusionInfo {
    Regular {
        arity: lean_obj::Nat,
        lhs: lean_obj::Nat,
        rhs: lean_obj::Nat,
    },
    PerCtor {
        arity: lean_obj::Nat,
        fields: lean_obj::Nat,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NoConfusionInfo;
}
