//! Lean module `Lean.Meta.Tactic.Grind.Filter`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Grind.Filter")]
pub enum Filter {
    True,
    Const {
        decl_name: crate::init::prelude::Name,
    },
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
    },
    #[lean(fn = r#gen)]
    Gen {
        pred: lean_obj::Obj,
    },
    Or {
        a: Filter,
        b: Filter,
    },
    And {
        a: Filter,
        b: Filter,
    },
    Not {
        a: Filter,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Filter;
}
