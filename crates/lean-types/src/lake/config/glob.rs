//! Lean module `Lake.Config.Glob`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.Glob")]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <Glob as GlobApi>::one(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub enum Glob {
    One(crate::init::prelude::Name),
    Submodules(crate::init::prelude::Name),
    AndSubmodules(crate::init::prelude::Name),
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Glob;
}
