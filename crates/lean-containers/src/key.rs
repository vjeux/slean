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

/// `hash k` of a key stored as an object.
pub(crate) fn hash<K: Key>(k: &Obj) -> u64 {
    K::cast_ref(k).key_hash()
}

/// `a == b` of keys stored as objects.
pub(crate) fn eq<K: Key>(a: &Obj, b: &Obj) -> bool {
    K::cast_ref(a).key_eq(K::cast_ref(b))
}
