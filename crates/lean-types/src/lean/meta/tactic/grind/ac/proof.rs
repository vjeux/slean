//! Lean module `Lean.Meta.Tactic.Grind.AC.Proof`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.ProofM.Context", trivial)]
pub struct Context {
    ctx: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.AC.ProofM.State")]
pub struct State {
    cache:
        crate::lean_std::data::hash_map::basic::HashMap<crate::Boxed<u64>, crate::lean::expr::Expr>,
    var_decls:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::lean::expr::Expr>,
    expr_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ac::Expr,
        crate::lean::expr::Expr,
    >,
    seq_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ac::Seq,
        crate::lean::expr::Expr,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}
