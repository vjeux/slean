//! Lean module `Lean.Elab.PreDefinition.FixedParams`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.FixedParamPerms")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <FixedParamPerms as FixedParamPermsApi>::mk(lean_obj::Nat::from_u64(0), <lean_obj::LArray<lean_obj::LArray<crate::Option<lean_obj::Nat>>>>::new(), <lean_obj::LArray<lean_obj::LArray<lean_obj::LArray<lean_obj::Nat>>>>::new()))]
pub struct FixedParamPerms {
    num_fixed: lean_obj::Nat,
    perms: lean_obj::LArray<lean_obj::LArray<crate::Option<lean_obj::Nat>>>,
    rev_deps: lean_obj::LArray<lean_obj::LArray<lean_obj::LArray<lean_obj::Nat>>>,
}

#[lean_obj::lean_struct("Lean.Elab.FixedParams.Info")]
pub struct Info {
    graph: lean_obj::LArray<
        lean_obj::LArray<crate::Option<lean_obj::LArray<crate::Option<lean_obj::Nat>>>>,
    >,
    rev_deps: lean_obj::LArray<lean_obj::LArray<lean_obj::LArray<lean_obj::Nat>>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FixedParamPerms;
    pub struct Info;
}
