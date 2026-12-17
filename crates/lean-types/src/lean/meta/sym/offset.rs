//! Lean module `Lean.Meta.Sym.Offset`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Sym.Offset")]
#[derive(LeanInhabited)]
#[lean(default = <Offset as OffsetApi>::num(lean_obj::Nat::from_u64(0)))]
pub enum Offset {
    Num {
        k: lean_obj::Nat,
    },
    Add {
        e: crate::lean::expr::Expr,
        k: lean_obj::Nat,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Offset;
}
