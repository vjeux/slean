//! Lean module `Lean.PrettyPrinter.Delaborator.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PrettyPrinter.Delaborator.Context")]
pub struct Context {
    options_per_pos: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::lean::data::options::Options,
    >,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    in_pattern: bool,
    sub_expr: crate::lean::sub_expr::SubExpr,
    depth: lean_obj::Nat,
    lctx_init_indices: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.PrettyPrinter.Delaborator.OmissionReason")]
pub enum OmissionReason {
    Deep,
    Proof,
    MaxSteps,
    String { s: lean_obj::LString },
}

#[lean_obj::lean_struct("Lean.PrettyPrinter.Delaborator.State")]
pub struct State {
    steps: lean_obj::Nat,
    infos: lean_obj::Obj,
    hole_iter: crate::lean::pretty_printer::delaborator::sub_expr::HoleIterator,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct OmissionReason;
    pub struct State;
}
