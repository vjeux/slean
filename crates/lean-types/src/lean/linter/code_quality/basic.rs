//! Lean module `Lean.Linter.CodeQuality.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Linter.CodeQuality.Entry")]
#[derive(LeanToJson)]
pub struct Entry {
    name: lean_obj::LString,
    source: Source,
    value: Value,
}

#[lean_obj::lean_enum("Lean.Linter.CodeQuality.Source")]
#[derive(LeanToJson)]
pub enum Source {
    Module {
        name: crate::init::prelude::Name,
    },
    Declaration {
        module: crate::init::prelude::Name,
        name: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_enum("Lean.Linter.CodeQuality.Value")]
#[derive(LeanToJson)]
pub enum Value {
    Scalar {
        value: f64,
    },
    Dict {
        dictionary:
            crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, crate::Boxed<f64>>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Entry;
    pub struct Source;
    pub struct Value;
}
