//! Lean module `Lean.Meta.Tactic.Simp.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Lean.Meta.Simp.Context",
    ctor = "_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.Context.mk"
)]
#[derive(LeanInhabited)]
#[lean(default = <Context as ContextApi>::mk(<crate::init::meta_types::SimpConfig as crate::init::meta_types::SimpConfigApi>::mk(lean_obj::Nat::from_u64(100000), lean_obj::Nat::from_u64(2), false, true, false, true, true, true, crate::init::meta_types::EtaStructMode::All, true, true, false, false, false, true, true, false, false, false, true, true, true, true, true, true, true, true, true, false, <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), false, false), <crate::lean::data::options::Options as crate::lean::data::options::OptionsApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), false), <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf()))), <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf()))), <crate::lean::meta::basic::ConfigWithKey as crate::lean::meta::basic::ConfigWithKeyApi>::mk(<crate::lean::meta::basic::Config as crate::lean::meta::basic::ConfigApi>::mk(false, false, false, false, false, true, true, false, true, crate::init::meta_types::TransparencyMode::Default, crate::init::meta_types::EtaStructMode::All, true, true, true, crate::lean::meta::basic::ProjReductionKind::YesWithDelta, true, true, true, true, false, true), 24247041u64), <crate::lean::meta::basic::ConfigWithKey as crate::lean::meta::basic::ConfigWithKeyApi>::mk(<crate::lean::meta::basic::Config as crate::lean::meta::basic::ConfigApi>::mk(false, false, false, false, false, true, true, false, true, crate::init::meta_types::TransparencyMode::Default, crate::init::meta_types::EtaStructMode::All, true, true, true, crate::lean::meta::basic::ProjReductionKind::YesWithDelta, true, true, true, true, false, true), 24247041u64), 2u32, <lean_obj::LArray<crate::lean::meta::tactic::simp::simp_theorems::SimpTheorems>>::new(), <crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems as crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheoremsApi>::mk(<crate::lean::data::s_map::SMap<crate::init::prelude::Name, crate::List<crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem>> as crate::lean::data::s_map::SMapApi<crate::init::prelude::Name, crate::List<crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem>>>::mk(true, <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::List<crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::List<crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorem>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), 0u32, lean_obj::Nat::from_u64(0), false))]
pub struct Context {
    config: crate::init::meta_types::SimpConfig,
    user_config: crate::lean::data::options::Options,
    zeta_delta_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    init_used_zeta_delta:
        crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    meta_config: crate::lean::meta::basic::ConfigWithKey,
    index_config: crate::lean::meta::basic::ConfigWithKey,
    max_discharge_depth: u32,
    simp_theorems: lean_obj::LArray<crate::lean::meta::tactic::simp::simp_theorems::SimpTheorems>,
    congr_theorems: crate::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems,
    #[lean("parent?")]
    parent_q: crate::Option<crate::lean::expr::Expr>,
    discharge_depth: u32,
    lctx_init_indices: lean_obj::Nat,
    in_d_simp: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.Diagnostics")]
#[derive(LeanInhabited)]
#[lean(default = <Diagnostics as DiagnosticsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)))))]
pub struct Diagnostics {
    used_thm_counter: lean_obj::Obj,
    tried_thm_counter: lean_obj::Obj,
    congr_thm_counter: lean_obj::Obj,
    thms_with_bad_keys: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.Methods")]
pub struct Methods {
    pre: lean_obj::Obj,
    post: lean_obj::Obj,
    dpre: lean_obj::Obj,
    dpost: lean_obj::Obj,
    #[lean("discharge?")]
    discharge_q: lean_obj::Obj,
    well_behaved_discharge: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.Result")]
#[derive(LeanInhabited)]
#[lean(default = <Result as ResultApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), true))]
pub struct Result {
    expr: crate::lean::expr::Expr,
    #[lean("proof?")]
    proof_q: crate::Option<crate::lean::expr::Expr>,
    cache: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.SimprocEntry")]
pub struct SimprocEntry {
    to_simproc_o_lean_entry: SimprocOLeanEntry,
    proc: crate::init::core::Sum<lean_obj::Obj, lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.SimprocOLeanEntry")]
#[derive(LeanInhabited)]
#[lean(default = <SimprocOLeanEntry as SimprocOLeanEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), true, lean_obj::LArray::from_vec(vec![])))]
pub struct SimprocOLeanEntry {
    decl_name: crate::init::prelude::Name,
    post: bool,
    keys: lean_obj::LArray<crate::lean::meta::discr_tree::types::Key>,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.Simprocs")]
#[derive(LeanInhabited)]
#[lean(default = <Simprocs as SimprocsApi>::mk(<crate::lean::meta::discr_tree::types::DiscrTree<SimprocEntry> as crate::lean::meta::discr_tree::types::DiscrTreeApi<SimprocEntry>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>>>::null(); 32])))), <crate::lean::meta::discr_tree::types::DiscrTree<SimprocEntry> as crate::lean::meta::discr_tree::types::DiscrTreeApi<SimprocEntry>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>, crate::lean::data::persistent_hash_map::Node<crate::lean::meta::discr_tree::types::Key, crate::lean::meta::discr_tree::types::Trie<SimprocEntry>>>>::null(); 32])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Simprocs {
    pre: crate::lean::meta::discr_tree::types::DiscrTree<SimprocEntry>,
    post: crate::lean::meta::discr_tree::types::DiscrTree<SimprocEntry>,
    simproc_names: lean_obj::Obj,
    erased: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.State")]
pub struct State {
    cache: lean_obj::Obj,
    congr_cache: lean_obj::Obj,
    dsimp_cache: lean_obj::Obj,
    used_theorems: UsedSimps,
    num_steps: lean_obj::Nat,
    diag: Diagnostics,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.Stats")]
#[derive(LeanInhabited)]
#[lean(default = <Stats as StatsApi>::mk(<UsedSimps as UsedSimpsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0)), <Diagnostics as DiagnosticsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))))))]
pub struct Stats {
    used_theorems: UsedSimps,
    diag: Diagnostics,
}

#[lean_obj::lean_enum("Lean.Meta.Simp.Step")]
#[derive(LeanInhabited)]
#[lean(default = <Step as StepApi>::done(<Result as crate::derive::Inhabited>::default_value()))]
pub enum Step {
    Done {
        r: Result,
    },
    Visit {
        e: Result,
    },
    Continue {
        #[lean("e?")]
        e_q: crate::Option<Result>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Simp.UsedSimps")]
#[derive(LeanInhabited)]
#[lean(default = <UsedSimps as UsedSimpsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0)))]
pub struct UsedSimps {
    map: lean_obj::Obj,
    size: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct Diagnostics;
    pub struct Methods;
    pub struct Result;
    pub struct SimprocEntry;
    pub struct SimprocOLeanEntry;
    pub struct Simprocs;
    pub struct State;
    pub struct Stats;
    pub struct Step;
    pub struct UsedSimps;
}
