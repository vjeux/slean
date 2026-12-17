//! Init/Data/String/OrderInstances.lean (Lean 4, Apache 2.0) (spec 002 FR28): the `min`/`max` of
//! `String.Pos.Raw`'s `LinearOrderPackage` (byte indices compared).

use lean_obj::{Nat, Obj, Value};

/// `min a b` (`_lam_0`): `if a ≤ b then a else b`.
#[lean_obj::lean_export("String.Pos.Raw.instLinearOrderPackage._lam_0", boxed)]
pub fn pos_raw_linear_order_min_lam(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(a) <= Nat::cast_ref(b) {
        a.clone()
    } else {
        b.clone()
    }
}

/// `max a b` (`_lam_1`): `if b ≤ a then a else b`.
#[lean_obj::lean_export("String.Pos.Raw.instLinearOrderPackage._lam_1", boxed)]
pub fn pos_raw_linear_order_max_lam(a: &Obj, b: &Obj) -> Obj {
    if Nat::cast_ref(b) <= Nat::cast_ref(a) {
        a.clone()
    } else {
        b.clone()
    }
}
