//! Lean module `Lean.CompactedRegion`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Lean.CompactedRegion",
    ctor = "_private.Lean.CompactedRegion.0.Lean.CompactedRegion.mk"
)]
pub struct CompactedRegion {
    file_path: crate::init::system::file_path::FilePath,
    size: usize,
    is_memory_mapped: bool,
    base_addr: usize,
    buffer_offset: usize,
    root: crate::init::core::NonScalar,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CompactedRegion;
}
