//! Lean module `Lean.Structure`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.StructureDescr")]
#[derive(LeanInhabited)]
#[lean(default = <StructureDescr as StructureDescrApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<StructureFieldInfo>>::new()))]
pub struct StructureDescr {
    struct_name: crate::init::prelude::Name,
    fields: lean_obj::LArray<StructureFieldInfo>,
}

#[lean_obj::lean_struct("Lean.StructureFieldInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <StructureFieldInfo as StructureFieldInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <crate::lean::expr::BinderInfo as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none()))]
pub struct StructureFieldInfo {
    field_name: crate::init::prelude::Name,
    proj_fn: crate::init::prelude::Name,
    #[lean("subobject?")]
    subobject_q: crate::Option<crate::init::prelude::Name>,
    #[lean(scalar = u8)]
    binder_info: crate::lean::expr::BinderInfo,
    #[lean("autoParam?")]
    auto_param_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.StructureInfo")]
#[derive(LeanInhabited)]
#[lean(default = <StructureInfo as StructureInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![])))]
pub struct StructureInfo {
    struct_name: crate::init::prelude::Name,
    field_names: lean_obj::LArray<crate::init::prelude::Name>,
    field_info: lean_obj::LArray<StructureFieldInfo>,
    parent_info: lean_obj::LArray<StructureParentInfo>,
}

#[lean_obj::lean_struct("Lean.StructureParentInfo")]
#[derive(LeanInhabited)]
#[lean(default = <StructureParentInfo as StructureParentInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), false, <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct StructureParentInfo {
    struct_name: crate::init::prelude::Name,
    subobject: bool,
    proj_fn: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.StructureResolutionOrderConflict")]
#[derive(LeanInhabited)]
#[lean(default = <StructureResolutionOrderConflict as StructureResolutionOrderConflictApi>::mk(false, <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::Prod<crate::Boxed<bool>, crate::init::prelude::Name>>>::new()))]
pub struct StructureResolutionOrderConflict {
    is_direct_parent: bool,
    bad_parent: crate::init::prelude::Name,
    conflicts: lean_obj::LArray<crate::Prod<crate::Boxed<bool>, crate::init::prelude::Name>>,
}

#[lean_obj::lean_struct("Lean.StructureResolutionOrderResult")]
#[derive(LeanInhabited)]
#[lean(default = <StructureResolutionOrderResult as StructureResolutionOrderResultApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), lean_obj::LArray::from_vec(vec![])))]
pub struct StructureResolutionOrderResult {
    resolution_order: lean_obj::LArray<crate::init::prelude::Name>,
    conflicts: lean_obj::LArray<StructureResolutionOrderConflict>,
}

#[lean_obj::lean_struct("Lean.StructureResolutionState", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <StructureResolutionState as StructureResolutionStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct StructureResolutionState {
    resolutions: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Lean.Structure.0.Lean.StructureState", trivial)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.instInhabitedStructureState"))]
#[lean(default = <StructureState as StructureStateApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, StructureInfo> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, StructureInfo>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, StructureInfo> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, StructureInfo>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, StructureInfo, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, StructureInfo>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, StructureInfo, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, StructureInfo>>>::null(); 32])))))]
pub struct StructureState {
    map: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        StructureInfo,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct StructureDescr;
    pub struct StructureFieldInfo;
    pub struct StructureInfo;
    pub struct StructureParentInfo;
    pub struct StructureResolutionOrderConflict;
    pub struct StructureResolutionOrderResult;
    pub struct StructureResolutionState;
    pub struct StructureState;
}
