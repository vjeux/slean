//! Lean module `Init.Data.String.Iterator`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("String.Legacy.Iterator")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Iterator as IteratorApi>::mk(lean_obj::LString::new(""), <crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))))]
pub struct Iterator {
    s: lean_obj::LString,
    i: crate::init::prelude::PosRaw,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Iterator;
}
