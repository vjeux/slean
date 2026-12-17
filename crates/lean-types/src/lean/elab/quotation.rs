//! Lean module `Lean.Elab.Quotation`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Term.Quotation.HeadCheck")]
pub enum HeadCheck {
    Unconditional,
    Shape {
        k: crate::List<crate::init::prelude::Name>,
        arity: crate::Option<lean_obj::Nat>,
    },
    Slice {
        num_prefix: lean_obj::Nat,
        num_suffix: lean_obj::Nat,
    },
    Other {
        pat: crate::init::prelude::Syntax,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Term.Quotation.MatchResult")]
pub enum MatchResult {
    Covered { f: lean_obj::Obj, exhaustive: bool },
    Uncovered,
    Undecided,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HeadCheck;
    pub struct MatchResult;
}

pub mod precheck;
pub mod util;
