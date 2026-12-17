//! Lean module `Lean.Meta.Sym.Simp.Variant`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.SymSimpVariant")]
#[derive(LeanInhabited)]
#[lean(default = <SymSimpVariant as SymSimpVariantApi>::mk(<crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::lean::meta::sym::simp::simp_m::Config as crate::lean::meta::sym::simp::simp_m::ConfigApi>::mk(lean_obj::Nat::from_u64(100000), lean_obj::Nat::from_u64(2))))]
pub struct SymSimpVariant {
    #[lean("pre?")]
    pre_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("post?")]
    post_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("discharger?")]
    discharger_q: crate::Option<crate::init::prelude::Syntax>,
    config: crate::lean::meta::sym::simp::simp_m::Config,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Simp.SymSimpVariantEntry")]
#[derive(LeanInhabited)]
#[lean(default = <SymSimpVariantEntry as SymSimpVariantEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <SymSimpVariant as crate::derive::Inhabited>::default_value()))]
pub struct SymSimpVariantEntry {
    name: crate::init::prelude::Name,
    variant: SymSimpVariant,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SymSimpVariant;
    pub struct SymSimpVariantEntry;
}
