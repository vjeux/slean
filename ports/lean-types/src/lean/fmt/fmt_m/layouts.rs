//! Lean module `Lean.Fmt.FmtM.Layouts`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.Layouts.Types.Block")]
#[derive(LeanInhabited)]
#[lean(default =<Block as BlockApi>:: mk (< crate::lean::fmt::fmt_m::attribute::TaggedDoc as crate::derive::Inhabited>:: default_value (), true))]
pub struct Block {
    block: crate::lean::fmt::fmt_m::attribute::TaggedDoc,
    hard_nested_if_first: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Block;
}
