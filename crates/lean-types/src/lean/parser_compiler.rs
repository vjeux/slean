//! Lean module `Lean.ParserCompiler`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ParserCompiler.Context")]
pub struct Context<T0> {
    var_name: crate::init::prelude::Name,
    category_attr: crate::lean::keyed_decls_attribute::KeyedDeclsAttribute<T0>,
    combinator_attr: crate::lean::parser_compiler::attribute::CombinatorAttribute,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}

pub mod attribute;
