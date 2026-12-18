//! Lean module `Init.Grind.ToInt`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Grind.IntInterval")]
#[derive(LeanInhabited, LeanBEq)]
#[lean(default = <crate::init::grind::to_int::IntInterval as crate::init::grind::to_int::IntIntervalApi>::co(lean_obj::Int::from_i64(0), lean_obj::Int::from_i64(0)))]
pub enum IntInterval {
    Co {
        lo: lean_obj::Int,
        hi: lean_obj::Int,
    },
    Ci {
        lo: lean_obj::Int,
    },
    Io {
        hi: lean_obj::Int,
    },
    Ii,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct IntInterval;
}
