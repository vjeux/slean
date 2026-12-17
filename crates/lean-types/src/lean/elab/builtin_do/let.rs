//! Lean module `Lean.Elab.BuiltinDo.Let`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Do.LetOrReassign")]
pub enum LetOrReassign {
    Let {
        #[lean("mutTk?")]
        mut_tk_q: crate::Option<crate::init::prelude::Syntax>,
        erased: bool,
    },
    Have,
    Reassign,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LetOrReassign;
}
