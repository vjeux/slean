//! `Lean.Meta.Tactic.Grind.Arith.*`.

pub mod comm_ring;
// spec 036 FR4: cutsat was reworked in v4.37 (ports-compat.txt holds every port): its Rust is left out
// of v4.37 builds, and the one function other modules call directly reaches the compiled original.
slean_version::if_lt_4_37! {
    pub mod cutsat;
}
slean_version::if_ge_4_37! {
    pub mod cutsat {
        pub mod util {
            /// `isCutsatType α` on v4.37: its compiled original.
            pub fn is_cutsat_type(
                g: &mut lean_types::monad::GoalM<'_>,
                ty: lean_types::lean::expr::Expr,
            ) -> Result<bool, lean_types::lean::exception::Exception> {
                lean_calls::lean::meta::tactic::grind::arith::cutsat::util::is_cutsat_type(g, ty) // lean-calls: spec 036 FR4 (v4.37 held)
            }
        }
    }
}
pub mod field_norm_num;
pub mod is_relevant;
pub mod linear;
pub mod main;
pub mod model_util;
pub mod propagate;
pub mod simproc;
pub mod util;
