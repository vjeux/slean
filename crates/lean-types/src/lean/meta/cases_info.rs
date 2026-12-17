//! Lean module `Lean.Meta.CasesInfo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.CasesAltInfo")]
#[derive(LeanInhabited)]
#[lean(default = <CasesAltInfo as CasesAltInfoApi>::ctor(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0)))]
pub enum CasesAltInfo {
    Ctor {
        ctor_name: crate::init::prelude::Name,
        num_fields: lean_obj::Nat,
    },
    Default {
        num_hyps: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.CasesInfo")]
pub struct CasesInfo {
    decl_name: crate::init::prelude::Name,
    ind_name: crate::init::prelude::Name,
    arity: lean_obj::Nat,
    discr_pos: lean_obj::Nat,
    motive_pos: lean_obj::Nat,
    alts_range: crate::init::data::range::polymorphic::p_range::Rco<lean_obj::Nat>,
    alt_num_params: lean_obj::LArray<CasesAltInfo>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CasesAltInfo;
    pub struct CasesInfo;
}
