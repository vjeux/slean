//! Lean module `Lean.Data.Lsp.Client`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.Registration")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct Registration {
    id: lean_obj::LString,
    method: lean_obj::LString,
    register_options: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_struct("Lean.Lsp.RegistrationParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct RegistrationParams {
    registrations: lean_obj::LArray<Registration>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Registration;
    pub struct RegistrationParams;
}
