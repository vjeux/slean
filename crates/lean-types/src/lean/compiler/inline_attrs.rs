//! Lean module `Lean.Compiler.InlineAttrs`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.InlineAttributeKind")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = crate::lean::compiler::inline_attrs::InlineAttributeKind::Inline)]
pub enum InlineAttributeKind {
    Inline,
    Noinline,
    MacroInline,
    InlineIfReduce,
    AlwaysInline,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
