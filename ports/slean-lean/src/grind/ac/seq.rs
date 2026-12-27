//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/Seq.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): what a
//! program can call of it by name. The operations themselves are [`slean_base::ac::Seq`]'s.

use lean_types::init::grind::ac::Seq;
use slean_init::tactics::init::grind::ac::block;
use std::cmp::Ordering;

/// `Seq.compare s₁ s₂`, as compiled code passes an `Ordering`: `lt`, `eq`, `gt` = 0, 1, 2.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.compare", boxed, ret_repr = u8)]
pub fn compare(s1: &Seq, s2: &Seq) -> u8 {
    match block(s1).compare(&block(s2)) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `a` (private, `AC/Seq.lean`): `1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.a",
    module = "Lean.Meta.Tactic.Grind.AC.Seq"
)]
pub fn a() -> lean_obj::Nat {
    lean_obj::Nat::small(1)
}

mod seq_paps {
    lean_obj::import! {
        pub pap fn seq_compare() -> lean_obj::closure::Closure = "l_Lean_Grind_AC_Seq_compare___boxed" / 2;
    }
}
