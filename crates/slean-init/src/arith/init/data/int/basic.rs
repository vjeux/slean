//! `Init.Data.Int.Basic` (src/Init/Data/Int/Basic.lean, Lean v4.36.0): the numerals of the
//! integers and their natural powers.

use crate::arith::num::int_pow;
use lean_obj::{Int, Nat, Value};
use lean_types::init::prelude::OfNat;

/// `instOfNat : OfNat Int n`: `⟨Int.ofNat n⟩`, a one-field structure, so the integer itself.
#[lean_obj::lean_export("instOfNat")]
pub fn inst_of_nat(n: Nat) -> OfNat<Int> {
    OfNat::from_obj(Int::of_nat(&n).into_obj())
}

/// `Int.pow m n`: `ofNat (m ^ n)` for `m ≥ 0`; for `m < 0`, `|m| ^ n`, negated when `n` is odd.
#[lean_obj::lean_export("Int.pow", boxed)]
pub fn pow(m: &Int, n: &Nat) -> Int {
    int_pow(m, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::{int, nat};

    /// spec 002 FR29: integer powers are exact, with the sign of an odd power of a negative base.
    #[test]
    fn integer_powers_are_exact() {
        for m in -7i64..=7 {
            for n in 0u32..=9 {
                assert_eq!(
                    pow(&int(m), &nat(u64::from(n))).to_i64(),
                    Some(m.pow(n)),
                    "{m}^{n}"
                );
            }
        }
        let big = pow(&int(-2), &nat(101));
        assert_eq!(big, Int::of_nat(&nat(1).shiftl(&nat(101))).neg());
        assert_eq!(
            Int::from_obj(inst_of_nat(nat(5)).into_obj()).to_i64(),
            Some(5)
        );
    }
}

// ---- Instance lambdas (Init/Data/Int/Basic.lean), ported for a pure-Rust link (spec 002 FR28;
// frontend, at the coordinator's request). ----

/// `Int.instMax`'s `max` (`_lam_0`): `if x ≤ y then y else x`.
#[lean_obj::lean_export("Int.instMax._lam_0", boxed)]
pub fn int_inst_max_lam(x: &lean_obj::Obj, y: &lean_obj::Obj) -> lean_obj::Obj {
    if Int::cast_ref(x) <= Int::cast_ref(y) {
        y.clone()
    } else {
        x.clone()
    }
}

/// `Int.instMin`'s `min` (`_lam_0`): `if x ≤ y then x else y`.
#[lean_obj::lean_export("Int.instMin._lam_0", boxed)]
pub fn int_inst_min_lam(x: &lean_obj::Obj, y: &lean_obj::Obj) -> lean_obj::Obj {
    if Int::cast_ref(x) <= Int::cast_ref(y) {
        x.clone()
    } else {
        y.clone()
    }
}

/// `instIntCastInt`'s `intCast n` (`_lam_0`): `n`.
#[lean_obj::lean_export("instIntCastInt._lam_0", boxed)]
pub fn inst_int_cast_int_lam(n: &lean_obj::Obj) -> lean_obj::Obj {
    n.clone()
}
