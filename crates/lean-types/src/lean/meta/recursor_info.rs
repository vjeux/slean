//! Lean module `Lean.Meta.RecursorInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.RecursorInfo")]
pub struct RecursorInfo {
    recursor_name: crate::init::prelude::Name,
    type_name: crate::init::prelude::Name,
    univ_level_pos: crate::List<RecursorUnivLevelPos>,
    dep_elim: bool,
    recursive: bool,
    num_args: lean_obj::Nat,
    major_pos: lean_obj::Nat,
    params_pos: crate::List<crate::Option<lean_obj::Nat>>,
    indices_pos: crate::List<lean_obj::Nat>,
    produce_motive: crate::List<crate::Boxed<bool>>,
}

#[lean_obj::lean_enum("Lean.Meta.RecursorUnivLevelPos")]
pub enum RecursorUnivLevelPos {
    Motive,
    MajorType { idx: lean_obj::Nat },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RecursorInfo;
    pub struct RecursorUnivLevelPos;
}
