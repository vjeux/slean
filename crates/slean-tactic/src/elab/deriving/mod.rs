//! `Lean.Elab.Deriving.*`: the deriving handlers.

use lean_types::init::prelude::{Name, NameApi};

pub mod hashable;
pub mod lawful_beq;
pub mod nonempty;
pub mod refl_beq;
pub mod util;

/// The name `a.b.c` of its components.
pub(crate) fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(crate::names::anonymous(), |n, s| {
        Name::str(n, lean_obj::LString::new(s))
    })
}
