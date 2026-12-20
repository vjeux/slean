//! Lean module `Lean.Util.CollectAxioms`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.State")]
pub struct State {
    seen: lean_obj::Obj,
    axioms: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    unresolved: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    index: lean_obj::Obj,
    stack: lean_obj::LArray<crate::init::prelude::Name>,
    lowlink: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.CollectAxioms.OnUnresolved")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = OnUnresolved::Error)]
pub enum OnUnresolved {
    Error,
    Interactive,
    Ignore,
}

#[lean_obj::lean_struct("Lean.CollectAxioms.Request")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Request {
    imports: lean_obj::LArray<crate::lean::setup::Import>,
    search_path: lean_obj::LArray<crate::init::system::file_path::FilePath>,
    consts: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.CollectedAxioms")]
#[derive(LeanInhabited)]
#[lean(default =<CollectedAxioms as CollectedAxiomsApi>:: mk (lean_obj::LArray::from_vec (vec ! []), lean_obj::LArray::from_vec (vec ! [])))]
pub struct CollectedAxioms {
    axioms: lean_obj::LArray<crate::init::prelude::Name>,
    unresolved: lean_obj::LArray<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
    pub struct Request;
    pub struct CollectedAxioms;
}
