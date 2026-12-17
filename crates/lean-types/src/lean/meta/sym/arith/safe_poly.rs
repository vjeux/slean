//! Lean module `Lean.Meta.Sym.Arith.SafePoly`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.PolyConfig")]
pub struct PolyConfig {
    #[lean("char?")]
    char_q: crate::Option<lean_obj::Nat>,
    semiring: bool,
    commutative: bool,
    #[lean("maxTerms?")]
    max_terms_q: crate::Option<lean_obj::Nat>,
    #[lean("maxDegree?")]
    max_degree_q: crate::Option<lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PolyConfig;
}
