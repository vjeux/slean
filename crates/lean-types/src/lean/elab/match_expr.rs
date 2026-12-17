//! Lean module `Lean.Elab.MatchExpr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.MatchExpr.Alt")]
pub struct Alt {
    #[lean("var?")]
    var_q: crate::Option<crate::init::prelude::TSyntax>,
    fun_name: crate::init::prelude::TSyntax,
    pvars: crate::List<crate::Option<crate::init::prelude::TSyntax>>,
    rhs: crate::init::prelude::Syntax,
    k: crate::init::prelude::TSyntax,
    actuals: crate::List<crate::init::prelude::TSyntax>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.MatchExpr.ElseAlt", trivial)]
pub struct ElseAlt {
    rhs: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alt;
    pub struct ElseAlt;
}
