//! Lean module `Lean.Meta.Instances`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.DefaultInstanceEntry")]
pub struct DefaultInstanceEntry {
    class_name: crate::init::prelude::Name,
    instance_name: crate::init::prelude::Name,
    priority: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.DefaultInstances")]
#[derive(LeanInhabited)]
#[lean(default = <DefaultInstances as DefaultInstancesApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::Nat> as crate::lean_std::data::tree_set::basic::TreeSetApi<lean_obj::Nat>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Nat, lean_obj::Obj>>::leaf())))))]
pub struct DefaultInstances {
    default_instances: lean_obj::Obj,
    priorities: crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.InstanceEntry")]
#[derive(LeanInhabited)]
#[lean(default = <InstanceEntry as InstanceEntryApi>::mk(<lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), <lean_obj::LArray<lean_obj::Nat>>::new(), <crate::lean::attributes::AttributeKind as crate::derive::Inhabited>::default_value()))]
pub struct InstanceEntry {
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    val: crate::lean::expr::Expr,
    priority: lean_obj::Nat,
    #[lean("globalName?")]
    global_name_q: crate::Option<crate::init::prelude::Name>,
    synth_order: lean_obj::LArray<lean_obj::Nat>,
    #[lean(scalar = u8)]
    attr_kind: crate::lean::attributes::AttributeKind,
}

#[lean_obj::lean_struct("Lean.Meta.InstanceModuleSummary")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <InstanceModuleSummary as InstanceModuleSummaryApi>::mk(<lean_obj::LArray<crate::Prod<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>>>>::new(), <crate::Prod<lean_obj::LArray<crate::init::prelude::Name>, lean_obj::LArray<InstanceEntry>> as crate::ProdApi<_, _>>::new(<lean_obj::LArray<crate::init::prelude::Name>>::new(), <lean_obj::LArray<InstanceEntry>>::new()), <crate::Prod<lean_obj::LArray<crate::init::prelude::Name>, lean_obj::LArray<InstanceEntry>> as crate::ProdApi<_, _>>::new(<lean_obj::LArray<crate::init::prelude::Name>>::new(), <lean_obj::LArray<InstanceEntry>>::new())))]
pub struct InstanceModuleSummary {
    roots: lean_obj::LArray<
        crate::Prod<
            crate::lean::meta::discr_tree::types::Key,
            crate::lean::meta::discr_tree::types::Trie<InstanceEntry>,
        >,
    >,
    owned:
        crate::Prod<lean_obj::LArray<crate::init::prelude::Name>, lean_obj::LArray<InstanceEntry>>,
    foreign:
        crate::Prod<lean_obj::LArray<crate::init::prelude::Name>, lean_obj::LArray<InstanceEntry>>,
}

#[lean_obj::lean_struct("Lean.Meta.Instances")]
#[derive(LeanInhabited)]
#[lean(default = <Instances as InstancesApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<InstanceEntry> as crate::lean::meta::discr_tree::types::DiscrTreeApi<InstanceEntry>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<InstanceEntry>>>>::null(); 32])))), <crate::lean::decl_keyed_map::DeclKeyedMap<crate::init::prelude::Name, InstanceEntry> as crate::lean::decl_keyed_map::DeclKeyedMapApi<crate::init::prelude::Name, InstanceEntry>>::mk(<crate::lean::decl_keyed_map::ImportedDeclKeyedMap<crate::init::prelude::Name, InstanceEntry> as crate::lean::decl_keyed_map::ImportedDeclKeyedMapApi<crate::init::prelude::Name, InstanceEntry>>::mk(<crate::lean::const_trie::ImportedConsts<crate::lean::declaration::ConstantInfo> as crate::lean::const_trie::ImportedConstsApi<crate::lean::declaration::ConstantInfo>>::mk(<crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none(), <crate::lean::const_trie::ImportedTree<crate::lean::declaration::ConstantInfo> as crate::lean::const_trie::ImportedTreeApi<crate::lean::declaration::ConstantInfo>>::merged(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::Prod<crate::lean::declaration::ConstantInfo, lean_obj::Nat>> as crate::OptionApi<_>>::none(), lean_obj::LArray::from_vec(vec![]))), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Instances {
    discr_tree: crate::lean::meta::discr_tree::types::DiscrTree<InstanceEntry>,
    instance_names:
        crate::lean::decl_keyed_map::DeclKeyedMap<crate::init::prelude::Name, InstanceEntry>,
    erased: lean_obj::Obj,
    class_changes: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DefaultInstanceEntry;
    pub struct DefaultInstances;
    pub struct InstanceEntry;
    pub struct InstanceModuleSummary;
    pub struct Instances;
}
