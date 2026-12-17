//! Lean module `Lean.Elab.Tactic.RCases`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.RCases.RCasesPatt")]
#[derive(LeanRepr)]
pub enum RCasesPatt {
    Paren {
        r#ref: crate::init::prelude::Syntax,
        #[lean("a._@._internal._hyg.0")]
        a1: RCasesPatt,
    },
    One {
        r#ref: crate::init::prelude::Syntax,
        #[lean("a._@._internal._hyg.0")]
        a1: crate::init::prelude::Name,
    },
    Clear {
        r#ref: crate::init::prelude::Syntax,
    },
    Explicit {
        r#ref: crate::init::prelude::Syntax,
        #[lean("a._@._internal._hyg.0")]
        a1: RCasesPatt,
    },
    Typed {
        r#ref: crate::init::prelude::Syntax,
        #[lean("a._@._internal._hyg.0")]
        a1: RCasesPatt,
        #[lean("a._@._internal._hyg.0")]
        a2: crate::init::prelude::TSyntax,
    },
    Tuple {
        r#ref: crate::init::prelude::Syntax,
        #[lean("a._@._internal._hyg.0")]
        a1: crate::List<RCasesPatt>,
    },
    Alts {
        r#ref: crate::init::prelude::Syntax,
        #[lean("a._@._internal._hyg.0")]
        a1: crate::List<RCasesPatt>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RCasesPatt;
}
