//! Lean module `Lean.Meta.Tactic.Grind.EMatchDiagnostics`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.EMatchDiagnostics.0.Lean.Meta.Grind.InstGraph",
    trivial
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Grind.instInhabitedInstGraph"))]
#[lean(default = <InstGraph as InstGraphApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::meta::tactic::grind::types::EMatchDiagNode, NodeInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, NodeInfo>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::nil(); 16]))))))]
pub struct InstGraph {
    info: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::tactic::grind::types::EMatchDiagNode,
        NodeInfo,
    >,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.EMatchDiagnostics.0.Lean.Meta.Grind.NodeInfo"
)]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Grind.instInhabitedNodeInfo"))]
#[lean(default = <NodeInfo as NodeInfoApi>::mk(<crate::lean_std::data::hash_set::basic::HashSet<crate::lean::meta::tactic::grind::types::EMatchDiagNode> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::meta::tactic::grind::types::EMatchDiagNode, lean_obj::Obj>>::nil(); 16]))))), <crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value()))]
pub struct NodeInfo {
    children: crate::lean_std::data::hash_set::basic::HashSet<
        crate::lean::meta::tactic::grind::types::EMatchDiagNode,
    >,
    lctx: crate::lean::local_context::LocalContext,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InstGraph;
    pub struct NodeInfo;
}
