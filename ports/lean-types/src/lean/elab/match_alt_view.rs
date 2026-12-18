//! Lean module `Lean.Elab.MatchAltView`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Term.MatchAltView")]
#[derive(LeanInhabited)]
#[lean(no_inst(Inhabited), extra(Inhabited = [&::lean_obj::Obj]))]
#[lean(default = <MatchAltView as MatchAltViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <lean_obj::LArray<crate::init::prelude::Syntax>>::new(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
#[lean(no_red(Inhabited))]
pub struct MatchAltView {
    r#ref: crate::init::prelude::Syntax,
    patterns: lean_obj::LArray<crate::init::prelude::Syntax>,
    lhs: crate::init::prelude::Syntax,
    rhs: crate::init::prelude::TSyntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatchAltView;
}
