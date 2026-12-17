//! Lean module `Lean.Util.CollectAxioms`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.State")]
pub struct State {
    seen: lean_obj::Obj,
    axioms: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("_private.Lean.Util.CollectAxioms.0.Lean.ExportedAxiomsState", trivial)]
pub struct ExportedAxiomsState {
    imported_module_entries: lean_obj::LArray<
        lean_obj::LArray<
            crate::Prod<crate::init::prelude::Name, lean_obj::LArray<crate::init::prelude::Name>>,
        >,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
    pub struct ExportedAxiomsState;
}
