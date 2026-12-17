//! Lean module `Lean.Compiler.LCNF.PropagateBorrow`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.LCNF.Ownedness")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::compiler::lcnf::propagate_borrow::Ownedness::Bot)]
pub enum Ownedness {
    Bot,
    Borrow,
    Own,
    Top,
}

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.PropagateBorrow.0.Lean.Compiler.LCNF.State")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Compiler.LCNF.instInhabitedState"))]
#[lean(default = <State as StateApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, crate::Boxed<Ownedness>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::lean::expr::FVarId, crate::Boxed<Ownedness>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::lean::expr::FVarId, lean_obj::Obj>>::nil(); 16])))), false))]
pub struct State {
    values: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::FVarId,
        crate::Boxed<Ownedness>,
    >,
    modified: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
