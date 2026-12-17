//! Lean module `Lean.Meta.Tactic.ElimInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.CustomEliminator")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <CustomEliminator as CustomEliminatorApi>::mk(false, <lean_obj::LArray<crate::init::prelude::Name>>::new(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct CustomEliminator {
    induction: bool,
    type_names: lean_obj::LArray<crate::init::prelude::Name>,
    elim_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Meta.CustomEliminators", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <CustomEliminators as CustomEliminatorsApi>::mk(<crate::lean::data::s_map::SMap<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, crate::init::prelude::Name> as crate::lean::data::s_map::SMapApi<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, crate::init::prelude::Name>>::mk(true, <crate::lean_std::data::hash_map::basic::HashMap<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, crate::init::prelude::Name> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, crate::init::prelude::Name>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>, lean_obj::Obj>>::nil(); 16])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))))]
#[lean(borrowed(Repr))]
pub struct CustomEliminators {
    map: crate::lean::data::s_map::SMap<
        crate::Prod<crate::Boxed<bool>, lean_obj::LArray<crate::init::prelude::Name>>,
        crate::init::prelude::Name,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.ElimAltInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <ElimAltInfo as ElimAltInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none(), lean_obj::Nat::from_u64(0), false))]
pub struct ElimAltInfo {
    name: crate::init::prelude::Name,
    #[lean("declName?")]
    decl_name_q: crate::Option<crate::init::prelude::Name>,
    num_fields: lean_obj::Nat,
    proves_motive: bool,
}

#[lean_obj::lean_struct("Lean.Meta.ElimInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <ElimInfo as ElimInfoApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), lean_obj::Nat::from_u64(0)))]
pub struct ElimInfo {
    elim_expr: crate::lean::expr::Expr,
    elim_type: crate::lean::expr::Expr,
    motive_pos: lean_obj::Nat,
    targets_pos: lean_obj::LArray<lean_obj::Nat>,
    alts_info: lean_obj::LArray<ElimAltInfo>,
    num_complex_motive_args: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CustomEliminator;
    pub struct CustomEliminators;
    pub struct ElimAltInfo;
    pub struct ElimInfo;
}
