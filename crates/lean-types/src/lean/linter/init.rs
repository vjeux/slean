//! Lean module `Lean.Linter.Init`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Linter.LinterOptions")]
pub struct LinterOptions {
    to_options: crate::lean::data::options::Options,
    linter_sets: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Linter.LinterSetsState")]
#[derive(LeanInhabited)]
#[lean(default = <LinterSetsState as LinterSetsStateApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::LArray::from_vec(vec![])))]
pub struct LinterSetsState {
    merged: lean_obj::Obj,
    local_entries: lean_obj::LArray<
        crate::Prod<
            crate::init::prelude::Name,
            crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
        >,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LinterOptions;
    pub struct LinterSetsState;
}
