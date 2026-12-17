//! Lean module `Lake.Build.Trace`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.BuildTrace")]
pub struct BuildTrace {
    caption: lean_obj::LString,
    inputs: lean_obj::LArray<BuildTrace>,
    hash: u64,
    mtime: crate::init::system::io::SystemTime,
}

/// `Lake.Hash`, represented by its field `val`.
pub type Hash = u64;

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuildTrace;
}
