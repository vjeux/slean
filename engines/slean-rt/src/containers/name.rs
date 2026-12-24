//! Orders on `Lean.Name` (Lean/Data/Name.lean), for the tree maps keyed by names
//! (`NameMap α := Std.TreeMap Name α Name.quickCmp`, `NameSet`).

use lean_obj::{LString, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{FVarId, FVarIdApi as _, MVarId, MVarIdApi as _};
use std::cmp::Ordering;

/// `Name.quickCmpAux`: component by component from the last one; anonymous first, numbers
/// before strings (numbers by value, strings by their bytes, which is code point order). A loop
/// over the constructors' fields, read directly: `str` (tag 1) and `num` (tag 2) hold the prefix
/// and the component; `anonymous` is `box(0)`. The same object (a shared prefix) is equal.
pub fn quick_cmp_aux(a: &Name, b: &Name) -> Ordering {
    let (mut a, mut b) = (a.obj(), b.obj());
    loop {
        if a.ptr_eq(b) {
            return Ordering::Equal;
        }
        let (ca, cb) = match (a.ctor(), b.ctor()) {
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (Some(ca), Some(cb)) => (ca, cb),
        };
        let (x, y) = (ca.field(1), cb.field(1));
        let o = match (ca.tag(), cb.tag()) {
            (2, 2) => match (x.unbox(), y.unbox()) {
                (Some(i), Some(j)) => i.cmp(&j),
                // A big number is an mpz object: compared as a `Nat`.
                _ => Nat::cast_ref(x).cmp(Nat::cast_ref(y)),
            },
            (2, _) => return Ordering::Less,
            (_, 2) => return Ordering::Greater,
            _ => LString::cast_ref(x)
                .as_bytes()
                .cmp(LString::cast_ref(y).as_bytes()),
        };
        if o != Ordering::Equal {
            return o;
        }
        a = ca.field(0);
        b = cb.field(0);
    }
}

/// `Name.hash` of a name object: the hash `str` and `num` store as their first scalar (what
/// the generated `NameApi::hash` reads), or the one of `anonymous` (`box(0)`). One checked header
/// read, no call.
#[inline]
pub fn hash_of(o: &lean_obj::Obj) -> u64 {
    match o.ctor() {
        Some(c) => c.u64(0),
        None => slean_base::names::ANONYMOUS_HASH,
    }
}

fn hash(n: &Name) -> u64 {
    hash_of(n.obj())
}

/// `Name.quickCmp` (its implementation `quickCmpImpl`): the same object is equal, then by hash,
/// then `quickCmpAux`.
#[inline]
pub fn quick_cmp(a: &Name, b: &Name) -> Ordering {
    if a.obj().ptr_eq(b.obj()) {
        return Ordering::Equal;
    }
    match hash(a).cmp(&hash(b)) {
        Ordering::Equal => quick_cmp_aux(a, b),
        o => o,
    }
}

/// `FVarIdSet`'s and `FVarIdMap`'s order: `Name.quickCmp` of the names.
#[inline]
pub fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    quick_cmp(a.name(), b.name())
}

/// `MVarIdSet`'s and `MVarIdMap`'s, the same.
#[inline]
pub fn mvar_cmp(a: &MVarId, b: &MVarId) -> Ordering {
    quick_cmp(a.name(), b.name())
}

/// `Name.quickCmp key k2` for a lookup whose key's hash `hk` is read once ([`hash_of`]): the
/// same order as [`quick_cmp`], with one hash read per comparison instead of two.
#[inline]
pub fn quick_cmp_hashed(key: &Name, hk: u64, k2: &lean_obj::Obj) -> Ordering {
    if key.obj().ptr_eq(k2) {
        return Ordering::Equal;
    }
    match hk.cmp(&hash_of(k2)) {
        Ordering::Equal => quick_cmp_aux(key, Name::cast_ref(k2)),
        o => o,
    }
}
