//! Lean module `Lean.Meta.Tactic.Simp.SimpTheorems`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Origin")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <Origin as OriginApi>::decl(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), false, false))]
pub enum Origin {
    Decl {
        decl_name: crate::init::prelude::Name,
        post: bool,
        inv: bool,
    },
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
    },
    Stx {
        id: crate::init::prelude::Name,
        r#ref: crate::init::prelude::Syntax,
    },
    Other {
        name: crate::init::prelude::Name,
    },
}

#[lean_obj::lean_enum("Lean.Meta.SimpEntry")]
#[derive(LeanInhabited)]
#[lean(default = <SimpEntry as SimpEntryApi>::thm(<SimpTheorem as crate::derive::Inhabited>::default_value()))]
pub enum SimpEntry {
    Thm(SimpTheorem),
    ToUnfold(crate::init::prelude::Name),
    ToUnfoldThms(
        crate::init::prelude::Name,
        lean_obj::LArray<crate::init::prelude::Name>,
    ),
}

#[lean_obj::lean_struct("Lean.Meta.SimpLemmaNames", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <SimpLemmaNames as SimpLemmaNamesApi>::mk(<crate::lean::decl_keyed_map::DeclKeyedMap<Origin, lean_obj::Obj> as crate::lean::decl_keyed_map::DeclKeyedMapApi<Origin, lean_obj::Obj>>::mk(<crate::lean::decl_keyed_map::ImportedDeclKeyedMap<Origin, lean_obj::Obj> as crate::lean::decl_keyed_map::ImportedDeclKeyedMapApi<Origin, lean_obj::Obj>>::mk(<crate::lean::const_trie::ImportedConsts<crate::lean::declaration::ConstantInfo> as crate::lean::const_trie::ImportedConstsApi<crate::lean::declaration::ConstantInfo>>::mk(<crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none(), <crate::lean::const_trie::ImportedTree<crate::lean::declaration::ConstantInfo> as crate::lean::const_trie::ImportedTreeApi<crate::lean::declaration::ConstantInfo>>::merged(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::Prod<crate::lean::declaration::ConstantInfo, lean_obj::Nat>> as crate::OptionApi<_>>::none(), lean_obj::LArray::from_vec(vec![]))), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))))]
pub struct SimpLemmaNames {
    to_decl_keyed_map: crate::lean::decl_keyed_map::DeclKeyedMap<Origin, lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Meta.SimpModuleSummary")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <SimpModuleSummary as SimpModuleSummaryApi>::mk(<lean_obj::LArray<crate::Prod<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>>::new(), <lean_obj::LArray<crate::Prod<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>>::new(), <lean_obj::LArray<Origin>>::new(), <lean_obj::LArray<Origin>>::new(), <lean_obj::LArray<crate::init::prelude::Name>>::new(), <lean_obj::LArray<SimpEntry>>::new()))]
pub struct SimpModuleSummary {
    pre: lean_obj::LArray<
        crate::Prod<
            crate::lean::meta::discr_tree::types::Key,
            crate::lean::meta::discr_tree::types::Trie<SimpTheorem>,
        >,
    >,
    post: lean_obj::LArray<
        crate::Prod<
            crate::lean::meta::discr_tree::types::Key,
            crate::lean::meta::discr_tree::types::Trie<SimpTheorem>,
        >,
    >,
    owned: lean_obj::LArray<Origin>,
    foreign: lean_obj::LArray<Origin>,
    backward: lean_obj::LArray<crate::init::prelude::Name>,
    rest: lean_obj::LArray<SimpEntry>,
}

#[lean_obj::lean_struct("Lean.Meta.SimpTheorem")]
#[derive(LeanInhabited)]
#[lean(default = <SimpTheorem as SimpTheoremApi>::mk(lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(1000), true, false, <Origin as crate::derive::Inhabited>::default_value(), false, false))]
pub struct SimpTheorem {
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
    level_params: lean_obj::LArray<crate::init::prelude::Name>,
    proof: crate::lean::expr::Expr,
    priority: lean_obj::Nat,
    post: bool,
    perm: bool,
    origin: Origin,
    rfl: bool,
    backward_rfl: bool,
}

#[lean_obj::lean_struct("Lean.Meta.SimpTheorems")]
#[derive(LeanInhabited)]
#[lean(default = <SimpTheorems as SimpTheoremsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<SimpTheorem> as crate::lean::meta::discr_tree::types::DiscrTreeApi<SimpTheorem>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>>::null(); 32])))), <crate::lean::meta::discr_tree::types::DiscrTree<SimpTheorem> as crate::lean::meta::discr_tree::types::DiscrTreeApi<SimpTheorem>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimpTheorem>>>>::null(); 32])))), <SimpLemmaNames as SimpLemmaNamesApi>::mk(<crate::lean::decl_keyed_map::DeclKeyedMap<Origin, lean_obj::Obj> as crate::lean::decl_keyed_map::DeclKeyedMapApi<Origin, lean_obj::Obj>>::mk(<crate::lean::decl_keyed_map::ImportedDeclKeyedMap<Origin, lean_obj::Obj> as crate::lean::decl_keyed_map::ImportedDeclKeyedMapApi<Origin, lean_obj::Obj>>::mk(<crate::lean::const_trie::ImportedConsts<crate::lean::declaration::ConstantInfo> as crate::lean::const_trie::ImportedConstsApi<crate::lean::declaration::ConstantInfo>>::mk(<crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none(), <crate::lean::const_trie::ImportedTree<crate::lean::declaration::ConstantInfo> as crate::lean::const_trie::ImportedTreeApi<crate::lean::declaration::ConstantInfo>>::merged(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::Prod<crate::lean::declaration::ConstantInfo, lean_obj::Nat>> as crate::OptionApi<_>>::none(), lean_obj::LArray::from_vec(vec![]))), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct SimpTheorems {
    pre: crate::lean::meta::discr_tree::types::DiscrTree<SimpTheorem>,
    post: crate::lean::meta::discr_tree::types::DiscrTree<SimpTheorem>,
    lemma_names: SimpLemmaNames,
    to_unfold: lean_obj::Obj,
    erased: lean_obj::Obj,
    to_unfold_thms: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Origin;
    pub struct SimpEntry;
    pub struct SimpLemmaNames;
    pub struct SimpModuleSummary;
    pub struct SimpTheorem;
    pub struct SimpTheorems;
}
