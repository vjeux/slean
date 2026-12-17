//! Lean module `Lean.Elab.Arg`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Term.Arg")]
#[derive(LeanInhabited)]
#[lean(default = <Arg as ArgApi>::stx(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub enum Arg {
    Stx { val: crate::init::prelude::Syntax },
    Expr { val: crate::lean::expr::Expr },
}

#[lean_obj::lean_struct("Lean.Elab.Term.NamedArg")]
#[derive(LeanInhabited)]
#[lean(default = <NamedArg as NamedArgApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <Arg as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0)))]
pub struct NamedArg {
    r#ref: crate::init::prelude::Syntax,
    name: crate::init::prelude::Name,
    val: Arg,
    num_implicit_params: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Arg;
    pub struct NamedArg;
}
