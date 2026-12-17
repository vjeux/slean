//! Lean module `Lean.Compiler.LCNF.SpecInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.SpecEntry")]
#[derive(LeanInhabited)]
#[lean(default = <SpecEntry as SpecEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<SpecParamInfo>>::new(), false))]
pub struct SpecEntry {
    decl_name: crate::init::prelude::Name,
    params_info: lean_obj::LArray<SpecParamInfo>,
    already_specialized: bool,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.SpecParamInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr), borrowed(Elim))]
#[lean(default = <SpecParamInfo as SpecParamInfoApi>::fixed_inst(false))]
pub enum SpecParamInfo {
    FixedInst {
        weak: bool,
    },
    #[lean(fn = fixed_ho)]
    FixedHO,
    FixedNeutral,
    User,
    Other,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.SpecState", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <SpecState as SpecStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct SpecState {
    spec_info: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SpecEntry;
    pub struct SpecParamInfo;
    pub struct SpecState;
}
