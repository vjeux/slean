//! Lean module `Lean.Data.OpenDecl`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.OpenDecl")]
#[derive(LeanBEq)]
pub enum OpenDecl {
    Simple {
        ns: crate::init::prelude::Name,
        except: crate::List<crate::init::prelude::Name>,
    },
    Explicit {
        id: crate::init::prelude::Name,
        decl_name: crate::init::prelude::Name,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct OpenDecl;
}
