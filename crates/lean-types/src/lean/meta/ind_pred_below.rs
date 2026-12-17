//! Lean module `Lean.Meta.IndPredBelow`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.IndPredBelow.RecursionContext")]
pub struct RecursionContext {
    belows: lean_obj::Obj,
    motives: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.Context")]
pub struct Context {
    level_params: crate::List<crate::init::prelude::Name>,
    large_elim: bool,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    motives: lean_obj::LArray<crate::lean::expr::Expr>,
    motive_to_idx: lean_obj::Obj,
    minors: lean_obj::LArray<crate::lean::expr::Expr>,
    rec_names: lean_obj::LArray<crate::init::prelude::Name>,
    below_names: lean_obj::LArray<crate::init::prelude::Name>,
    brec_on_names: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_enum("_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.NewDecl")]
pub enum NewDecl {
    Below {
        decl: crate::lean::local_context::LocalDecl,
        ind_name: crate::init::prelude::Name,
        vars: lean_obj::LArray<crate::lean::expr::FVarId>,
    },
    Motive {
        decl: crate::lean::local_context::LocalDecl,
        motive_idx: lean_obj::Nat,
        vars: lean_obj::LArray<crate::lean::expr::FVarId>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RecursionContext;
    pub struct Context;
    pub struct NewDecl;
}
