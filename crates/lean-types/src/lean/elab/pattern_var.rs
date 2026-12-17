//! Lean module `Lean.Elab.PatternVar`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.CollectPatternVars.Context")]
#[derive(LeanInhabited)]
#[lean(default = <Context as ContextApi>::mk(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::Option<crate::lean::declaration::ConstructorVal> as crate::OptionApi<_>>::none(), false, false, <lean_obj::LArray<crate::Prod<crate::init::prelude::Name, crate::Boxed<crate::lean::expr::BinderInfo>>>>::new(), lean_obj::Nat::from_u64(0), <lean_obj::LArray<crate::lean::elab::arg::NamedArg>>::new(), <crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16]))))), <crate::List<crate::lean::elab::arg::Arg> as crate::ListApi<_>>::nil(), lean_obj::LArray::from_vec(vec![])))]
pub struct Context {
    fun_id: crate::init::prelude::TSyntax,
    #[lean("ctorVal?")]
    ctor_val_q: crate::Option<crate::lean::declaration::ConstructorVal>,
    explicit: bool,
    ellipsis: bool,
    param_decls: lean_obj::LArray<
        crate::Prod<crate::init::prelude::Name, crate::Boxed<crate::lean::expr::BinderInfo>>,
    >,
    param_decl_idx: lean_obj::Nat,
    named_args: lean_obj::LArray<crate::lean::elab::arg::NamedArg>,
    used_names: crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
    args: crate::List<crate::lean::elab::arg::Arg>,
    new_args: lean_obj::LArray<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.CollectPatternVars.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::init::prelude::Name>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::init::prelude::Name, lean_obj::Obj>>::leaf()))), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![])))]
pub struct State {
    found: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    vars: lean_obj::LArray<crate::init::prelude::Syntax>,
    choice_resolutions: lean_obj::LArray<crate::lean::elab::info_tree::types::ChoiceResolutionInfo>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}
