//! Lean module `Lean.Elab.Do.InferControlInfo`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Do.ControlInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ControlInfo as ControlInfoApi>::mk(false, false, false, lean_obj::Nat::from_u64(1), false, <crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf())))))]
pub struct ControlInfo {
    breaks: bool,
    continues: bool,
    returns_early: bool,
    num_regular_exits: lean_obj::Nat,
    no_fallthrough: bool,
    reassigns: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Elab.Do.ControlInfoCache", trivial)]
pub struct ControlInfoCache {
    r#ref: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ControlInfo;
    pub struct ControlInfoCache;
}
