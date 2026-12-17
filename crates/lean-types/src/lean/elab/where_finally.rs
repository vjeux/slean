//! Lean module `Lean.Elab.WhereFinally`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.WhereFinallyView")]
#[derive(LeanInhabited)]
#[lean(default = <WhereFinallyView as WhereFinallyViewApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing())))]
pub struct WhereFinallyView {
    r#ref: crate::init::prelude::Syntax,
    tactic: crate::init::prelude::TSyntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct WhereFinallyView;
}
