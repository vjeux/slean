//! Lean module `Std.Time.Zoned.Database.TZdb`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Time.Database.TZdb", trivial)]
pub struct TZdb {
    zones_paths: lean_obj::LArray<crate::init::system::file_path::FilePath>,
}

#[lean_obj::lean_enum("Std.Time.Database.TZdb.TZSpec")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(Elim))]
pub enum TZSpec {
    FilePath { p: lean_obj::LString },
    ZoneId { id: lean_obj::LString },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TZdb;
    pub struct TZSpec;
}
