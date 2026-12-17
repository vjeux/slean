//! Lean module `Lean.Meta.SizeOf`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.SizeOfSpecNested.Context")]
pub struct Context {
    ind_info: crate::lean::declaration::InductiveVal,
    size_of_fns: lean_obj::LArray<crate::init::prelude::Name>,
    ctor_name: crate::init::prelude::Name,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    local_insts: lean_obj::LArray<crate::lean::expr::Expr>,
    rec_map: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
}
