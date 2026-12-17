//! Lean module `Lean.Elab.DeprecatedArg`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.DeprecatedArgEntry")]
#[derive(LeanInhabited)]
#[lean(default = <DeprecatedArgEntry as DeprecatedArgEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct DeprecatedArgEntry {
    decl_name: crate::init::prelude::Name,
    old_arg: crate::init::prelude::Name,
    #[lean("newArg?")]
    new_arg_q: crate::Option<crate::init::prelude::Name>,
    #[lean("text?")]
    text_q: crate::Option<lean_obj::LString>,
    #[lean("since?")]
    since_q: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeprecatedArgEntry;
}
