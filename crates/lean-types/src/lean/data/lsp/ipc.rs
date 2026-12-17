//! Lean module `Lean.Data.Lsp.Ipc`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.Ipc.CallHierarchy")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CallHierarchy {
    item: crate::lean::data::lsp::language_features::CallHierarchyItem,
    from_ranges: lean_obj::LArray<crate::lean::data::lsp::basic_aux::Range>,
    children: lean_obj::LArray<CallHierarchy>,
}

#[lean_obj::lean_struct("Lean.Lsp.Ipc.ModuleHierarchy")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ModuleHierarchy {
    item: crate::lean::data::lsp::extra::LeanImport,
    children: lean_obj::LArray<ModuleHierarchy>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CallHierarchy;
    pub struct ModuleHierarchy;
}
