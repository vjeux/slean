//! Lean module `Lean.Elab.Tactic.VCGen.FrameProc`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameBackwardRule")]
pub struct FrameBackwardRule {
    rule: crate::lean::meta::sym::apply::BackwardRule,
    #[lean("splitVCIdx")]
    split_vc_idx: lean_obj::Nat,
    frame_idx: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.VCGen.FrameDecision")]
pub enum FrameDecision {
    Decline,
    Commit {
        excess_states: lean_obj::LArray<crate::lean::expr::Expr>,
        k: lean_obj::Obj,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameGoal")]
pub struct FrameGoal {
    frame: crate::lean::expr::MVarId,
    footprint: crate::lean::expr::MVarId,
    framed_app: crate::lean::elab::tactic::vc_gen::wp_app::WPApp,
    spec_pre: crate::lean::expr::Expr,
    #[lean("preVC")]
    pre_vc: crate::lean::expr::MVarId,
    spec_proof: crate::lean::expr::Expr,
    #[lean("splitLatticeOp?")]
    split_lattice_op_q: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameInferenceInfo")]
pub struct FrameInferenceInfo {
    pre: crate::lean::expr::Expr,
    le: crate::lean::expr::Expr,
    unframed_app: crate::lean::elab::tactic::vc_gen::wp_app::WPApp,
    #[lean("providedFrame?")]
    provided_frame_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("spec?")]
    spec_q: crate::Option<crate::init::prelude::Name>,
    mk_op_app: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameProc")]
pub struct FrameProc {
    prog: crate::init::prelude::Name,
    op_head: crate::init::prelude::Name,
    mk_op_app_m: lean_obj::Obj,
    mk_resource_ty: lean_obj::Obj,
    proc: lean_obj::Obj,
    #[lean("framesThm?")]
    frames_thm_q: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameProcs", trivial)]
pub struct FrameProcs {
    by_prog: crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, FrameProc>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameSplit")]
pub struct FrameSplit {
    #[lean("splitVCProof")]
    split_vc_proof: crate::lean::expr::Expr,
    subgoals: crate::List<crate::lean::expr::MVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FrameBackwardRule;
    pub struct FrameDecision;
    pub struct FrameGoal;
    pub struct FrameInferenceInfo;
    pub struct FrameProc;
    pub struct FrameProcs;
    pub struct FrameSplit;
}
