//! `Lean.Elab.Tactic.VCGen.FrameProc` (`Lean/Elab/Tactic/VCGen/FrameProc.lean`): the frame
//! inference procedure protocol.
//!
//! Stays compiled: the structures, `FrameProcs.insert` (over a `Std.HashMap`), and the
//! procedures and constants built from closures (`FrameDecision.ofFrame`,
//! `defaultFrameInferenceProc`, `meetFrameProc`).

use super::wp_app::pred;
use crate::name;
use lean_obj::LArray;
use lean_types::Option as LOption;
use lean_types::lean::elab::tactic::vc_gen::wp_app::WPApp;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_meta::imports::MetaResult;

name! { MEET = "Lean.Order.meet" }

/// `meetOp info`: the lattice meet operator over the goal's assertion type.
pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
    lean_calls::lean::meta::app_builder::mk_app_opt_m(
        m,
        MEET.get().clone(),
        LArray::from_vec(vec![LOption::some(pred(info)), LOption::none()]),
    )
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
        super::meet_op(m, info)
    }
}
