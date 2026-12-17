//! Lean module `Lean.Compiler.LCNF.LambdaLifting`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.LambdaLifting.Context")]
pub struct Context {
    lift_inst_param_only: bool,
    suffix: crate::init::prelude::Name,
    main_decl: crate::lean::compiler::lcnf::basic::Decl,
    inherit_inline_attrs: bool,
    min_size: lean_obj::Nat,
    allow_eta_contraction: bool,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.LambdaLifting.State")]
pub struct State {
    decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    next_idx: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}
