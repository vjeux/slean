//! Lean module `Lean.Meta.Tactic.FunIndInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.FunIndInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <FunIndInfo as FunIndInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::Boxed<bool>>>::new(), <lean_obj::LArray<crate::Boxed<FunIndParamKind>>>::new()))]
pub struct FunIndInfo {
    fun_name: crate::init::prelude::Name,
    fun_ind_name: crate::init::prelude::Name,
    level_mask: lean_obj::LArray<crate::Boxed<bool>>,
    params: lean_obj::LArray<crate::Boxed<FunIndParamKind>>,
}

#[lean_obj::lean_enum("Lean.Meta.FunIndParamKind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::tactic::fun_ind_info::FunIndParamKind::Dropped)]
pub enum FunIndParamKind {
    Dropped,
    Param,
    Target,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FunIndInfo;
}
