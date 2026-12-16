//! `Init.Grind.Ring.*`: the commutative ring solver's polynomials.

pub mod comm_semiring_adapter;
pub mod comm_solver;
// spec 036 FR2: `Init.Grind.Ring.FieldSolver` was added in Lean v4.36.0.
slean_version::if_ge_4_36! {
    pub mod field_solver;
}
