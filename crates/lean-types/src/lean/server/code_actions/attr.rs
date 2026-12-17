//! Lean module `Lean.Server.CodeActions.Attr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.CodeAction.CommandCodeActionEntry")]
#[derive(LeanInhabited)]
#[lean(default = <CommandCodeActionEntry as CommandCodeActionEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::init::prelude::Name>>::new()))]
pub struct CommandCodeActionEntry {
    decl_name: crate::init::prelude::Name,
    cmd_kinds: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.CodeAction.CommandCodeActions")]
#[derive(LeanInhabited)]
#[lean(default = <CommandCodeActions as CommandCodeActionsApi>::mk(<lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct CommandCodeActions {
    on_any_cmd: lean_obj::LArray<lean_obj::Obj>,
    on_cmd: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CommandCodeActionEntry;
    pub struct CommandCodeActions;
}
