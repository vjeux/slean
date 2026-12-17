//! Lean module `Lean.Compiler.LCNF.Simp.JpCases`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.JpCasesAlt")]
pub struct JpCasesAlt {
    decl: crate::lean::compiler::lcnf::basic::FunDecl,
    default: bool,
    depends_on_discr: bool,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.JpCasesInfo")]
#[derive(LeanInhabited)]
#[lean(default = <JpCasesInfo as JpCasesInfoApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf())))))]
pub struct JpCasesInfo {
    param_idx: lean_obj::Nat,
    ctor_names: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct JpCasesAlt;
    pub struct JpCasesInfo;
}
