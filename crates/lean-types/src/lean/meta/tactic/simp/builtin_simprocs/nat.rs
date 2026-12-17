//! Lean module `Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.0.Nat.EqResult")]
pub enum EqResult {
    Decide {
        b: bool,
    },
    False {
        p: crate::lean::expr::Expr,
    },
    Eq {
        x: crate::lean::expr::Expr,
        y: crate::lean::expr::Expr,
        p: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_enum("_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.0.Nat.NatOffset")]
pub enum NatOffset {
    Const {
        n: lean_obj::Nat,
    },
    Offset {
        e: crate::lean::expr::Expr,
        o: crate::lean::expr::Expr,
        n: lean_obj::Nat,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EqResult;
    pub struct NatOffset;
}
