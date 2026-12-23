//! Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): trimming an LRAT proof, by slean-sat (spec 028 FR4).

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Except, ExceptApi};
pub use slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::IntAction;
use slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::{Actions, each_step};
use slean_sat::lrat::{Proof, Reject, Sink};

/// `trim proof` into `sink`: how many steps, or Lean's error. Its code's panics are told as Lean's are.
pub fn trim(proof: &Proof, sink: &mut impl Sink) -> Result<usize, String> {
    match proof.trim(sink, &mut |what| crate::sym::sym_m::lean_panic(what)) {
        Ok(steps) => Ok(steps),
        Err(Reject::Lean(e)) => Err(e),
        Err(Reject::Unsupported(u)) => slean_sat_lean::lrat::give_up(u.0),
    }
}

/// `trim proof`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LRAT.trim", boxed)]
pub fn entry_trim(proof: &LArray<IntAction>) -> Except<LString, LArray<IntAction>> {
    let mut flat = Proof::default();
    flat.numbers = each_step(proof, &mut flat).expect("a proof takes every step");
    let mut trimmed = Actions::default();
    match trim(&flat, &mut trimmed) {
        Ok(_) => Except::ok(LArray::from_vec(trimmed.0)),
        Err(e) => Except::error(LString::new(&e)),
    }
}
