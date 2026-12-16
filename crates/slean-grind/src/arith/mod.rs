//! `Lean.Meta.Tactic.Grind.Arith.*`.

pub mod comm_ring;
// spec 036 FR4: cutsat was reworked in v4.37 (ports-compat.txt holds every port): its Rust is left out
// of v4.37 builds, and the functions other modules call directly reach the compiled originals.
slean_version::if_lt_4_37! {
    pub mod cutsat;
}
slean_version::if_ge_4_37! {
    pub mod cutsat {
        use lean_types::init::data::rat::basic::Rat;
        use lean_types::lean::exception::Exception;
        use lean_types::lean::expr::Expr;
        use lean_types::lean::message::MessageData;
        use lean_types::lean::meta::tactic::grind::types::Goal;
        use lean_types::monad::{GoalM, MetaM};
        use lean_types::{Option as LOption, Prod};

        lean_obj::import! {
            fn propagate_le_c(m: &mut GoalM<'_>, e0: Expr, eq_true1: bool) -> core::result::Result<lean_obj::Obj, Exception> = "l_Lean_Meta_Grind_Arith_Cutsat_propagateLe"(e0, eq_true1, m..10);
            fn nat_to_int_c(m: &mut GoalM<'_>, a0: Expr) -> core::result::Result<Prod<Expr, Expr>, Exception> = "l_Lean_Meta_Grind_Arith_Cutsat_natToInt"(a0, m..10);
            fn is_supported_type_c(m: &mut GoalM<'_>, type0: Expr) -> core::result::Result<bool, Exception> = "l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType"(type0, m..10);
            fn mk_model_c(m: &mut MetaM<'_>, goal0: &Goal) -> core::result::Result<lean_obj::LArray<Prod<Expr, Rat>>, Exception> = "l_Lean_Meta_Grind_Arith_Cutsat_mkModel"(goal0, m..4);
            fn pp_q_c(m: &mut MetaM<'_>, goal0: &Goal) -> core::result::Result<LOption<MessageData>, Exception> = "l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f"(goal0, m..4);
        }

        /// `Arith.Cutsat.pp? goal` on v4.37: its compiled original.
        pub fn pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Result<LOption<MessageData>, Exception> {
            pp_q_c(m, goal)
        }

        pub mod util {
            /// `isCutsatType α` on v4.37: its compiled original.
            pub fn is_cutsat_type(
                g: &mut lean_types::monad::GoalM<'_>,
                ty: lean_types::lean::expr::Expr,
            ) -> Result<bool, lean_types::lean::exception::Exception> {
                lean_calls::lean::meta::tactic::grind::arith::cutsat::util::is_cutsat_type(g, ty) // lean-calls: spec 036 FR4 (v4.37 held)
            }

            /// `isSupportedType α` on v4.37: its compiled original.
            pub fn is_supported_type(
                g: &mut lean_types::monad::GoalM<'_>,
                ty: lean_types::lean::expr::Expr,
            ) -> Result<bool, lean_types::lean::exception::Exception> {
                super::is_supported_type_c(g, ty)
            }
        }

        pub mod le_cnstr {
            /// `propagateLe e eqTrue` on v4.37: its compiled original.
            pub fn propagate_le(
                g: &mut lean_types::monad::GoalM<'_>,
                e: lean_types::lean::expr::Expr,
                eq_true: bool,
            ) -> Result<(), lean_types::lean::exception::Exception> {
                super::propagate_le_c(g, e, eq_true).map(drop)
            }
        }

        pub mod nat {
            /// `natToInt a` on v4.37: its compiled original.
            pub fn nat_to_int(
                g: &mut lean_types::monad::GoalM<'_>,
                a: lean_types::lean::expr::Expr,
            ) -> Result<
                lean_types::Prod<lean_types::lean::expr::Expr, lean_types::lean::expr::Expr>,
                lean_types::lean::exception::Exception,
            > {
                super::nat_to_int_c(g, a)
            }
        }

        pub mod model {
            /// `mkModel goal` on v4.37: its compiled original.
            pub fn entry_mk_model(
                m: &mut lean_types::monad::MetaM<'_>,
                goal: &lean_types::lean::meta::tactic::grind::types::Goal,
            ) -> Result<
                lean_obj::LArray<lean_types::Prod<lean_types::lean::expr::Expr, super::Rat>>,
                lean_types::lean::exception::Exception,
            > {
                super::mk_model_c(m, goal)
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
