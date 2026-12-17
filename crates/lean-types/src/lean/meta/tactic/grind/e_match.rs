//! Lean module `Lean.Meta.Tactic.Grind.EMatch`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatch.Choice")]
#[derive(LeanInhabited)]
#[lean(default = <Choice as ChoiceApi>::mk(<crate::List<Cnstr> as crate::ListApi<_>>::nil(), lean_obj::Nat::from_u64(0), <lean_obj::LArray<crate::lean::expr::Expr>>::new(), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Choice {
    cnstrs: crate::List<Cnstr>,
    r#gen: lean_obj::Nat,
    assignment: lean_obj::LArray<crate::lean::expr::Expr>,
    sources: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.EMatch.Cnstr")]
#[derive(LeanInhabited)]
#[lean(default = <Cnstr as CnstrApi>::r#match(<crate::Option<crate::lean::meta::tactic::grind::e_match_theorem::GenPatternInfo> as crate::OptionApi<_>>::none(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub enum Cnstr {
    Match {
        #[lean("gen?")]
        gen_q: crate::Option<crate::lean::meta::tactic::grind::e_match_theorem::GenPatternInfo>,
        pat: crate::lean::expr::Expr,
        e: crate::lean::expr::Expr,
    },
    Offset {
        #[lean("gen?")]
        gen_q: crate::Option<crate::lean::meta::tactic::grind::e_match_theorem::GenPatternInfo>,
        pat: crate::lean::expr::Expr,
        k: lean_obj::Nat,
        e: crate::lean::expr::Expr,
    },
    Continue {
        pat: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatch.Context")]
#[derive(LeanInhabited)]
#[lean(default = <Context as ContextApi>::mk(true, <crate::lean::meta::tactic::grind::extension::EMatchTheorem as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct Context {
    #[lean("useMT")]
    use_mt: bool,
    thm: crate::lean::meta::tactic::grind::extension::EMatchTheorem,
    init_app: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatch.SearchState")]
#[derive(LeanInhabited)]
#[lean(default = <SearchState as SearchStateApi>::mk(<crate::List<Choice> as crate::ListApi<_>>::nil(), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::lean::meta::tactic::grind::extension::EMatchTheorem> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::lean::meta::tactic::grind::extension::EMatchTheorem>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16]))))))]
pub struct SearchState {
    choice_stack: crate::List<Choice>,
    instance_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::lean::meta::tactic::grind::extension::EMatchTheorem,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Choice;
    pub struct Cnstr;
    pub struct Context;
    pub struct SearchState;
}
