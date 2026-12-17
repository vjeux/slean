//! Init/Data/Hashable.lean (Lean 4, Apache 2.0): the compiled lambda of `Hashable (α × β)`
//! (spec 002 FR29), untyped as compiled lambdas are.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};

/// `instHashableProd`'s `hash (a, b)` (`_redArg._lam_0`): `mixHash (hash a) (hash b)`.
#[lean_obj::lean_export("instHashableProd._redArg._lam_0", boxed)]
pub fn inst_hashable_prod_lam(h1: Obj, h2: Obj, p: Obj) -> u64 {
    let p = Prod::<Obj, Obj>::from_obj(p);
    let a = Boxed::<u64>::from_obj(Closure::cast_ref(&h1).apply1(p.fst().clone())).get();
    let b = Boxed::<u64>::from_obj(Closure::cast_ref(&h2).apply1(p.snd().clone())).get();
    slean_hash::mix_hash(a, b)
}

/// `instHashableBool`'s `hash` (`_lam_0`): `true` hashes to 11, `false` to 13.
#[lean_obj::lean_export("instHashableBool._lam_0", boxed)]
pub fn inst_hashable_bool_lam(b: u8) -> u64 {
    if b == 0 { 13 } else { 11 }
}

/// `UInt64.ofNat n`: `n` modulo `2^64` (its lowest limb when big).
fn uint64_of_nat(n: &lean_obj::Nat) -> u64 {
    n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0]))
}

/// `instHashableInt`'s `hash` (`_lam_0`): `UInt64.ofNat (2 * n)` for `Int.ofNat n`,
/// `UInt64.ofNat (2 * n + 1)` for `Int.negSucc n`.
#[lean_obj::lean_export("instHashableInt._lam_0", boxed)]
pub fn inst_hashable_int_lam(i: &Obj) -> u64 {
    use lean_obj::{Int, Nat};
    let i = Int::cast_ref(i);
    let two = Nat::small(2);
    if *i < Int::from_i64(0) {
        // `negSucc n` is `-(n + 1)`: `n = natAbs i - 1`.
        let n = i.nat_abs().sub(&Nat::small(1));
        uint64_of_nat(&two.mul(&n).add(&Nat::small(1)))
    } else {
        uint64_of_nat(&two.mul(&i.nat_abs()))
    }
}

/// `instHashablePEmpty`'s `hash` (`_lam_0`): `nomatch x`, never called (`PEmpty` has no value).
#[lean_obj::lean_export("instHashablePEmpty._lam_0", boxed)]
pub fn inst_hashable_pempty_lam(_x: u8) -> u64 {
    unreachable!("instHashablePEmpty: PEmpty has no value")
}

/// `instHashablePUnit`'s `hash` (`_lam_0`): 11.
#[lean_obj::lean_export("instHashablePUnit._lam_0", boxed)]
pub fn inst_hashable_punit_lam(_u: Obj) -> u64 {
    11
}

/// `instHashableUInt64`'s `hash` (`_lam_0`): the number itself (`UInt64.toUInt64`).
#[lean_obj::lean_export("instHashableUInt64._lam_0", boxed)]
pub fn inst_hashable_uint64_lam(n: u64) -> u64 {
    n
}
