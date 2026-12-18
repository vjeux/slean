//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/Pass.lean` (Copyright (c) 2026 Lean
//! FRO, LLC, Apache 2.0): the preprocessing pass that detects an EPR problem among the
//! hypotheses and encodes it into bit vectors.

use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{Pass, PassApi};
use lean_types::monad::PreProcessM;

type Res<T> = Result<T, Exception>;

/// `eprDetectPass.run'`: the EPR problem detected among the hypotheses (from the target's
/// context) and encoded into bit vectors, its remaining hypotheses and ground facts kept; never
/// closes the goal.
pub fn epr_detect_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    let _ = m;
    todo!("bv_decide's EPR mode (`epr := true`): EPR detection, EPR/Pass.lean")
}

/// `eprDetectPass._lam_0`: the pass's `run'`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.EPR.eprDetectPass._lam_0", boxed)]
pub fn entry_epr_detect_run(m: &mut PreProcessM<'_>) -> Res<bool> {
    epr_detect_run(m)
}

lean_obj::import! {
    /// `eprDetectPass._lam_0` (`_boxed`: `PreProcessM`'s eleven context arguments and the world).
    pap fn epr_detect_run_pap() -> Closure =
        "l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass___lam__0___boxed" / 12;
}

/// `eprDetectPass`: the pass named `eprDetectPass`, its `run'` the exported body (a closure over
/// it, as the compiled constant holds it).
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.EPR.eprDetectPass",
    module = "Lean.Meta.Tactic.BVDecide.EPR.Pass"
)]
pub fn epr_detect_pass() -> Pass {
    Pass::mk(
        Name::str(Name::anonymous(), lean_obj::LString::new("eprDetectPass")),
        epr_detect_run_pap().into_obj(),
    )
}
