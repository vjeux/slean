//! Lean module `Lean.Meta.HaveTelescope`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.HaveInfo")]
#[derive(LeanInhabited)]
#[lean(default = <HaveInfo as HaveInfoApi>::mk(<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat> as crate::lean_std::data::hash_set::basic::HashSetApi<lean_obj::Nat>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16]))))), <crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat> as crate::lean_std::data::hash_set::basic::HashSetApi<lean_obj::Nat>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16]))))), <crate::lean::local_context::LocalDecl as crate::derive::Inhabited>::default_value(), <crate::lean::level::Level as crate::derive::Inhabited>::default_value()))]
pub struct HaveInfo {
    type_back_deps: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    value_back_deps: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    decl: crate::lean::local_context::LocalDecl,
    level: crate::lean::level::Level,
}

#[lean_obj::lean_struct("Lean.Meta.HaveTelescopeInfo")]
#[derive(LeanInhabited)]
#[lean(default = <HaveTelescopeInfo as HaveTelescopeInfoApi>::mk(lean_obj::LArray::from_vec(vec![]), <crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat> as crate::lean_std::data::hash_set::basic::HashSetApi<lean_obj::Nat>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16]))))), <crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat> as crate::lean_std::data::hash_set::basic::HashSetApi<lean_obj::Nat>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16]))))), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_have_telescope_info_dummy_")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_have_telescope_info_dummy_")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::level::Level as crate::lean::level::LevelApi>::param(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_have_telescope_info_dummy_")))))]
pub struct HaveTelescopeInfo {
    have_info: lean_obj::LArray<HaveInfo>,
    body_deps: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    body_type_deps: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    body: crate::lean::expr::Expr,
    body_type: crate::lean::expr::Expr,
    level: crate::lean::level::Level,
}

#[lean_obj::lean_enum("Lean.Meta.ZetaUnusedMode")]
pub enum ZetaUnusedMode {
    No,
    SinglePass,
    TwoPasses,
}

#[lean_obj::lean_struct("_private.Lean.Meta.HaveTelescope.0.Lean.Meta.SimpHaveResult")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.instInhabitedSimpHaveResult"))]
#[lean(default = <SimpHaveResult as SimpHaveResultApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), false))]
pub struct SimpHaveResult {
    expr: crate::lean::expr::Expr,
    expr_type: crate::lean::expr::Expr,
    expr_init: crate::lean::expr::Expr,
    expr_result: crate::lean::expr::Expr,
    proof: crate::lean::expr::Expr,
    modified: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HaveInfo;
    pub struct HaveTelescopeInfo;
    pub struct SimpHaveResult;
}
