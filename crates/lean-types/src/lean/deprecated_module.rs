//! Lean module `Lean.DeprecatedModule`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.DeprecatedModuleEntry")]
#[derive(LeanInhabited)]
#[lean(default = <DeprecatedModuleEntry as DeprecatedModuleEntryApi>::mk(<crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct DeprecatedModuleEntry {
    #[lean("message?")]
    message_q: crate::Option<lean_obj::LString>,
    #[lean("since?")]
    since_q: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeprecatedModuleEntry;
}
