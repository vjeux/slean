//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.Search`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.Bound")]
pub struct Bound {
    val: crate::init::data::rat::basic::Rat,
    c: crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstr,
    #[lean("val₀")]
    val0: crate::init::data::rat::basic::Rat,
    #[lean("c₀")]
    c0: crate::lean::meta::tactic::grind::arith::cutsat::types::LeCnstr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.Cutsat.DvdSolution")]
pub struct DvdSolution {
    d: lean_obj::Int,
    b: lean_obj::Int,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.DvdSolutionResult")]
#[lean(skip(Elim))]
pub enum DvdSolutionResult {
    Found { s: DvdSolution },
    Unsat,
    Skip,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.Arith.Cutsat.FindIntValResult")]
#[derive(LeanInhabited)]
#[lean(default = <FindIntValResult as FindIntValResultApi>::found(lean_obj::Int::from_i64(0)))]
pub enum FindIntValResult {
    Found {
        val: lean_obj::Int,
    },
    Diseq {
        c: crate::lean::meta::tactic::grind::arith::cutsat::types::DiseqCnstr,
    },
    Dvd,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Bound;
    pub struct DvdSolution;
    pub struct DvdSolutionResult;
    pub struct FindIntValResult;
}
