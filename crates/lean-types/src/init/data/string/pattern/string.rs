//! Lean module `Init.Data.String.Pattern.String`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("String.Slice.Pattern.ForwardSliceSearcher")]
#[lean(skip(Elim))]
pub enum ForwardSliceSearcher {
    EmptyBefore {
        pos: crate::init::data::string::defs::SlicePos,
    },
    EmptyAt {
        pos: crate::init::data::string::defs::SlicePos,
    },
    Proper {
        needle: crate::init::data::string::defs::Slice,
        table: crate::init::data::vector::basic::Vector<lean_obj::Nat>,
        stack_pos: crate::init::prelude::PosRaw,
        needle_pos: crate::init::prelude::PosRaw,
    },
    AtEnd,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ForwardSliceSearcher;
}
