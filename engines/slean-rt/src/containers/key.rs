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

/// `instance : Hashable String` (`lean_string_hash`) and `String.beq`.
impl Key for lean_obj::LString {
    fn key_hash(&self) -> u64 {
        crate::string::hash(self)
    }
    fn key_eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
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

/// How a container's keys hash and compare: statically, by a [`Key`] type ([`Static`]), or
/// through the `Hashable` and `BEq` instances a generic Lean function receives ([`Instances`]).
pub trait KeyOps {
    /// `hash k`.
    fn hash(&self, k: &Obj) -> u64;
    /// `a == b`, `a` on the left as in Lean's call.
    fn eq(&self, a: &Obj, b: &Obj) -> bool;
}

/// The operations of the [`Key`] type `K`.
pub struct Static<K>(std::marker::PhantomData<fn() -> K>);

impl<K> Static<K> {
    pub const OPS: Static<K> = Static(std::marker::PhantomData);
}

impl<K: Key> KeyOps for Static<K> {
    fn hash(&self, k: &Obj) -> u64 {
        hash::<K>(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        eq::<K>(a, b)
    }
}

/// Lean's `BEq α` and `Hashable α` instances as a generic function receives them: each a
/// one-field structure, compiled as its function (`α → α → Bool`, `α → UInt64`).
pub struct Instances<'a> {
    pub beq: &'a Obj,
    pub hash: &'a Obj,
}

impl KeyOps for Instances<'_> {
    fn hash(&self, k: &Obj) -> u64 {
        let r = lean_obj::closure::Closure::cast_ref(self.hash).apply1(k.clone());
        use lean_types::containers::BoxedApi;
        lean_types::containers::Boxed::<u64>::cast_ref(&r).get()
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        let r = lean_obj::closure::Closure::cast_ref(self.beq).apply2(a.clone(), b.clone());
        r.unbox() == Some(1)
    }
}
