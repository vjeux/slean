//! Keys: Lean values with Lean's `Hashable` and `BEq` instances.

use lean_obj::{HashEq, Lean, Obj, Value};

/// A key with Lean's `Hashable` and `BEq` instances: every handle whose kind implements
/// lean-obj's `HashEq` (generated from Lean's instances, or hand-written for Name, Level, Expr
/// and ExprPtr in lean-types).
pub trait Key: Value {
    /// `hash k`.
    fn key_hash(&self) -> u64;
    /// `self == other`, with `self` on the left as in Lean's call.
    fn key_eq(&self, other: &Self) -> bool;
}

impl<K: HashEq> Key for Lean<K> {
    fn key_hash(&self) -> u64 {
        K::lean_hash(self.obj())
    }
    fn key_eq(&self, other: &Self) -> bool {
        K::lean_beq(self.obj(), other.obj())
    }
}

/// `instance : Hashable Nat := ⟨fun n => UInt64.ofNat n⟩` (the low 64 bits) and `Nat.beq`.
impl Key for lean_obj::Nat {
    fn key_hash(&self) -> u64 {
        low_bits(self)
    }
    fn key_eq(&self, other: &Self) -> bool {
        self == other
    }
}

/// The low 64 bits of a natural number (`UInt64.ofNat`).
fn low_bits(n: &lean_obj::Nat) -> u64 {
    match n.to_u64() {
        Some(n) => n,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `instance : Hashable Int` (Init/Data/Hashable.lean): `ofNat n ↦ UInt64.ofNat (2 * n)`,
/// `negSucc n ↦ UInt64.ofNat (2 * n + 1)`; equality by value.
impl Key for lean_obj::Int {
    fn key_hash(&self) -> u64 {
        let low = low_bits(&self.nat_abs());
        if *self < lean_obj::Int::from_i64(0) {
            // `negSucc n` with `n = |x| - 1`.
            (low.wrapping_sub(1) << 1) | 1
        } else {
            low << 1
        }
    }
    fn key_eq(&self, other: &Self) -> bool {
        self == other
    }
}

/// `hash k` of a key stored as an object.
pub(crate) fn hash<K: Key>(k: &Obj) -> u64 {
    K::cast_ref(k).key_hash()
}

/// `a == b` of keys stored as objects.
pub(crate) fn eq<K: Key>(a: &Obj, b: &Obj) -> bool {
    K::cast_ref(a).key_eq(K::cast_ref(b))
}
