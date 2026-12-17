//! Lean module `Lean.Meta.Sym.DSimp.Variant`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.SymDSimpVariant")]
#[derive(LeanInhabited)]
#[lean(default = <SymDSimpVariant as SymDSimpVariantApi>::mk(<crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::lean::meta::sym::d_simp::d_simp_m::Config as crate::lean::meta::sym::d_simp::d_simp_m::ConfigApi>::mk(lean_obj::Nat::from_u64(100000), false)))]
pub struct SymDSimpVariant {
    #[lean("pre?")]
    pre_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("post?")]
    post_q: crate::Option<crate::init::prelude::Syntax>,
    config: crate::lean::meta::sym::d_simp::d_simp_m::Config,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.DSimp.SymDSimpVariantEntry")]
#[derive(LeanInhabited)]
#[lean(default = <SymDSimpVariantEntry as SymDSimpVariantEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <SymDSimpVariant as crate::derive::Inhabited>::default_value()))]
pub struct SymDSimpVariantEntry {
    name: crate::init::prelude::Name,
    variant: SymDSimpVariant,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SymDSimpVariant;
    pub struct SymDSimpVariantEntry;
}
