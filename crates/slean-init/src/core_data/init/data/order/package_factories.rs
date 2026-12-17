//! Init/Data/Order/PackageFactories.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambda
//! of the `Ord` instance built from a decidable `≤`.

use lean_obj::{Obj, Value};

/// `instOrdOfDecidableLE`'s `compare a b` (`_redArg._lam_0`): `if a ≤ b then (if b ≤ a then .eq
/// else .lt) else .gt` (`Ordering`'s index).
#[lean_obj::lean_export("Std.FactoryInstances.instOrdOfDecidableLE._redArg._lam_0", boxed)]
pub fn inst_ord_of_decidable_le_lam(le: Obj, a: Obj, b: Obj) -> u8 {
    let le = lean_obj::closure::Closure::cast_ref(&le);
    if le.apply2(a.clone(), b.clone()).unbox() != Some(1) {
        2
    } else if le.apply2(b, a).unbox() == Some(1) {
        1
    } else {
        0
    }
}
