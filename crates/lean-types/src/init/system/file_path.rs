//! Lean module `Init.System.FilePath`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("System.FilePath", trivial)]
#[derive(LeanHashable, LeanInhabited, LeanDecidableEq)]
#[lean(default = <FilePath as FilePathApi>::mk(lean_obj::LString::new("")))]
pub struct FilePath {
    to_string: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FilePath;
}
