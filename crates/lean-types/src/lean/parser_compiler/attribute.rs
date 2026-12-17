//! Lean module `Lean.ParserCompiler.Attribute`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ParserCompiler.CombinatorAttribute")]
pub struct CombinatorAttribute {
    r#impl: crate::lean::attributes::AttributeImpl,
    ext: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CombinatorAttribute;
}
