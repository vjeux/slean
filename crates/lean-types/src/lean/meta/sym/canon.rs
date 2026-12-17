//! Lean module `Lean.Meta.Sym.Canon`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.ShouldCanonResult")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Sym.Canon.instInhabitedShouldCanonResult"))]
#[lean(default = crate::lean::meta::sym::canon::ShouldCanonResult::CanonType)]
pub enum ShouldCanonResult {
    CanonType,
    CanonInst,
    CanonImplicit,
    Visit,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
