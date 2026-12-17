//! Lean module `Lean.Meta.InferType`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Meta.InferType.0.Lean.Meta.ArrowPropResult")]
pub enum ArrowPropResult {
    False,
    True,
    Undef,
    Bvar {
        idx: lean_obj::Nat,
        num_args: lean_obj::Nat,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ArrowPropResult;
}
