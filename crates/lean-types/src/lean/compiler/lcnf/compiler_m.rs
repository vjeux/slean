//! Lean module `Lean.Compiler.LCNF.CompilerM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.CacheExtension", trivial)]
pub struct CacheExtension<T0, T1> {
    to_env_extension:
        crate::lean::environment::EnvExtension<crate::Prod<crate::List<T0>, lean_obj::Obj>>,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.CompilerM.Context")]
#[derive(LeanInhabited)]
#[lean(default = <Context as ContextApi>::mk(<Phase as crate::derive::Inhabited>::default_value(), <crate::lean::compiler::lcnf::config_options::ConfigOptions as crate::derive::Inhabited>::default_value()))]
pub struct Context {
    #[lean(scalar = u8)]
    phase: Phase,
    config: crate::lean::compiler::lcnf::config_options::ConfigOptions,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.CompilerM.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<crate::lean::compiler::lcnf::l_ctx::LCtx as crate::lean::compiler::lcnf::l_ctx::LCtxApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::Param> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::Param>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::Param> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::Param>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::LetDecl> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::LetDecl>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::LetDecl> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::LetDecl>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::FunDecl> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::FunDecl>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::FunDecl> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::lean::compiler::lcnf::basic::FunDecl>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16]))))), lean_obj::Nat::from_u64(1)))]
pub struct State {
    lctx: crate::lean::compiler::lcnf::l_ctx::LCtx,
    next_idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.MonadFVarSubst", trivial)]
pub struct MonadFVarSubst<T0> {
    get_subst: T0,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.MonadFVarSubstState", trivial)]
pub struct MonadFVarSubstState<T0> {
    modify_subst: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.NormFVarResult")]
#[derive(LeanInhabited)]
#[lean(default = <NormFVarResult as NormFVarResultApi>::fvar(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value()))]
pub enum NormFVarResult {
    Fvar { fvar_id: crate::lean::expr::FVarId },
    Erased,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Phase")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::compiler::lcnf::compiler_m::Phase::Base)]
pub enum Phase {
    Base,
    Mono,
    Impure,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CacheExtension<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Context;
    pub struct State;
    pub struct MonadFVarSubst<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadFVarSubstState<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct NormFVarResult;
}
