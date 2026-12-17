//! Lean module `Lean.Meta.ArgsPacker.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.ArgsPacker", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <ArgsPacker as ArgsPackerApi>::mk(<lean_obj::LArray<lean_obj::LArray<crate::init::prelude::Name>>>::new()))]
pub struct ArgsPacker {
    var_namess: lean_obj::LArray<lean_obj::LArray<crate::init::prelude::Name>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ArgsPacker;
}
