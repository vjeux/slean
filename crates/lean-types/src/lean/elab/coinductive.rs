//! Lean module `Lean.Elab.Coinductive`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Command.CoinductiveElabData")]
#[derive(LeanInhabited)]
#[lean(default = <CoinductiveElabData as CoinductiveElabDataApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::elab::decl_modifiers::Modifiers as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::init::prelude::Syntax>>::new(), false, <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none()))]
pub struct CoinductiveElabData {
    decl_id: crate::init::prelude::Syntax,
    decl_name: crate::init::prelude::Name,
    r#ref: crate::init::prelude::Syntax,
    modifiers: crate::lean::elab::decl_modifiers::Modifiers,
    ctor_syntax: lean_obj::LArray<crate::init::prelude::Syntax>,
    is_greatest: bool,
    #[lean("monotonicity?")]
    monotonicity_q: crate::Option<crate::init::prelude::TSyntax>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CoinductiveElabData;
}
