//! Lean module `Lean.Meta.Tactic.Cbv.CbvSimproc`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs")]
#[derive(LeanInhabited)]
#[lean(default = <BuiltinCbvSimprocs as BuiltinCbvSimprocsApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16]))))))]
pub struct BuiltinCbvSimprocs {
    keys: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    >,
    procs:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvSimprocDecl")]
#[derive(LeanInhabited)]
#[lean(default = <CbvSimprocDecl as CbvSimprocDeclApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>::new()))]
pub struct CbvSimprocDecl {
    decl_name: crate::init::prelude::Name,
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvSimprocDeclExtState")]
#[derive(LeanInhabited)]
#[lean(default = <CbvSimprocDeclExtState as CbvSimprocDeclExtStateApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct CbvSimprocDeclExtState {
    builtin: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    >,
    new_entries: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvSimprocEntry")]
pub struct CbvSimprocEntry {
    to_cbv_simproc_o_lean_entry: CbvSimprocOLeanEntry,
    proc: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvSimprocOLeanEntry")]
#[derive(LeanInhabited)]
#[lean(default = <CbvSimprocOLeanEntry as CbvSimprocOLeanEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), crate::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocPhase::Post, lean_obj::LArray::from_vec(vec![])))]
pub struct CbvSimprocOLeanEntry {
    decl_name: crate::init::prelude::Name,
    #[lean(scalar = u8)]
    phase: CbvSimprocPhase,
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.Cbv.CbvSimprocPhase")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocPhase::Pre)]
pub enum CbvSimprocPhase {
    Pre,
    Eval,
    Post,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.Cbv.CbvSimprocs")]
#[derive(LeanInhabited)]
#[lean(default = <CbvSimprocs as CbvSimprocsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<CbvSimprocEntry> as crate::lean::meta::discr_tree::types::DiscrTreeApi<CbvSimprocEntry>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>>::null(); 32])))), <crate::lean::meta::discr_tree::types::DiscrTree<CbvSimprocEntry> as crate::lean::meta::discr_tree::types::DiscrTreeApi<CbvSimprocEntry>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>>::null(); 32])))), <crate::lean::meta::discr_tree::types::DiscrTree<CbvSimprocEntry> as crate::lean::meta::discr_tree::types::DiscrTreeApi<CbvSimprocEntry>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<CbvSimprocEntry>>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct CbvSimprocs {
    pre: crate::lean::meta::discr_tree::types::DiscrTree<CbvSimprocEntry>,
    eval: crate::lean::meta::discr_tree::types::DiscrTree<CbvSimprocEntry>,
    post: crate::lean::meta::discr_tree::types::DiscrTree<CbvSimprocEntry>,
    simproc_names: lean_obj::Obj,
    erased: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BuiltinCbvSimprocs;
    pub struct CbvSimprocDecl;
    pub struct CbvSimprocDeclExtState;
    pub struct CbvSimprocEntry;
    pub struct CbvSimprocOLeanEntry;
    pub struct CbvSimprocs;
}
