//! Init/GrindInstances/Ring/Int.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambda
//! `Lean.Grind.instCommRingInt` closes over.

use lean_obj::{Int, Nat, Obj, Value};

/// `instCommRingInt`'s `nsmul n i` (`_lam_0`): `(n : Int) * i`.
#[lean_obj::lean_export("Lean.Grind.instCommRingInt._lam_0", boxed)]
pub fn inst_comm_ring_int_lam(n: Obj, i: &Obj) -> Obj {
    let n = Int::of_nat(&Nat::from_obj(n));
    n.mul(Int::cast_ref(i)).into_obj()
}
