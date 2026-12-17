//! Lean module `Lean.Compiler.LCNF.PullFunDecls`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.PullFunDecls.ToPull")]
#[derive(LeanInhabited)]
#[lean(default = <ToPull as ToPullApi>::mk(false, <crate::lean::compiler::lcnf::basic::FunDecl as crate::lean::compiler::lcnf::basic::FunDeclApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::lean::compiler::lcnf::basic::Param>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::compiler::lcnf::basic::Code as crate::lean::compiler::lcnf::basic::CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::compiler::lcnf::basic::Arg>>::new())), <crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))))))]
pub struct ToPull {
    is_fun: bool,
    decl: crate::lean::compiler::lcnf::basic::FunDecl,
    used: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ToPull;
}
