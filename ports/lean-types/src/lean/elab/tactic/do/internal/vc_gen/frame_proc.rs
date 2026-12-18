//! Lean module `Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameBackwardRule")]
pub struct FrameBackwardRule {
    rule: crate::lean::meta::sym::apply::BackwardRule,
    #[lean("splitVCIdx")]
    split_vc_idx: lean_obj::Nat,
    frame_idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameInferenceInfo")]
pub struct FrameInferenceInfo {
    #[lean("toWPApp")]
    to_wp_app: crate::lean::elab::tactic::r#do::internal::vc_gen::wp_app::WPApp,
    goal: crate::lean::expr::MVarId,
    #[lean("providedFrame?")]
    provided_frame_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("spec?")]
    spec_q: crate::Option<crate::init::prelude::Name>,
    spec_rule: crate::lean::meta::sym::apply::BackwardRule,
    mk_op_app: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc")]
pub struct FrameProc {
    prog: crate::init::prelude::Name,
    op_head: crate::init::prelude::Name,
    mk_op_app_m: lean_obj::Obj,
    mk_resource_ty: lean_obj::Obj,
    proc: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcs", trivial)]
pub struct FrameProcs {
    by_prog: crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, FrameProc>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.FrameSplit")]
pub struct FrameSplit {
    frame: crate::lean::expr::Expr,
    residual_pre: crate::lean::expr::MVarId,
    #[lean("splitVCProof")]
    split_vc_proof: crate::lean::expr::Expr,
    subgoals: crate::List<crate::lean::expr::MVarId>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.LatticeOp")]
pub struct LatticeOp {
    head: crate::init::prelude::Name,
    num_const: lean_obj::Nat,
    rewrites: lean_obj::LArray<crate::init::prelude::Name>,
    #[lean("terminal?")]
    terminal_q: crate::Option<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LatticeOp;
    pub struct FrameBackwardRule;
    pub struct FrameInferenceInfo;
    pub struct FrameProc;
    pub struct FrameProcs;
    pub struct FrameSplit;
}
