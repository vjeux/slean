//! Lean module `Lean.Linter.Deprecated`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Linter.DeprecationEntry")]
#[derive(LeanInhabited)]
#[lean(default = <DeprecationEntry as DeprecationEntryApi>::mk(<crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct DeprecationEntry {
    #[lean("newName?")]
    new_name_q: crate::Option<crate::init::prelude::Name>,
    #[lean("text?")]
    text_q: crate::Option<lean_obj::LString>,
    #[lean("since?")]
    since_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_enum("Lean.Linter.DeprecationHint")]
#[lean(skip(Elim))]
pub enum DeprecationHint {
    None,
    Ident,
    Custom { mk_: lean_obj::Obj },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeprecationEntry;
    pub struct DeprecationHint;
}
