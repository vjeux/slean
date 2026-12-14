//! Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0;
//! spec 002 FR29): the hand-written instances of bv_decide's bitvector expressions. The derived
//! ones (`Hashable`, `DecidableEq`, `Inhabited`) come from lean-derive (spec 002 FR17).

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::FinApi;
use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, BVBitApi};

/// `instance : ToString BVBit where toString b := s!"x{b.var}[{b.idx.val}]"`: its function.
pub fn inst_to_string_bv_bit_lam_0(b: Obj) -> Obj {
    let b = BVBit::from_obj(b);
    LString::new(&format!("x{}[{}]", b.var(), b.idx().val())).into_obj()
}
