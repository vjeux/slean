//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Types.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `Key.hash` and the derived `BEq Key`, which every lookup
//! in a tree runs. The module's other declarations (the eliminators, `Repr`, `Inhabited`) are
//! Lean's, forwarded by the generated exports.

#![forbid(unsafe_code)]

use lean_obj::{HashEq, Lean, Nat, Value};
use lean_types::init::prelude::NameApi;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};

/// The derived `BEq Key`: the same constructor and equal fields.
pub fn key_beq(a: &Key, b: &Key) -> bool {
    match (a.view(), b.view()) {
        (KeyView::Star, KeyView::Star)
        | (KeyView::Other, KeyView::Other)
        | (KeyView::Arrow, KeyView::Arrow) => true,
        (KeyView::Lit { a0: x }, KeyView::Lit { a0: y }) => x == y,
        (KeyView::Fvar { a0: x, a1: i }, KeyView::Fvar { a0: y, a1: j }) => x == y && i == j,
        (KeyView::Const { a0: x, a1: i }, KeyView::Const { a0: y, a1: j }) => x == y && i == j,
        (
            KeyView::Proj {
                a0: s,
                a1: i,
                a2: n,
            },
            KeyView::Proj {
                a0: s2,
                a1: i2,
                a2: n2,
            },
        ) => s == s2 && i == i2 && n == n2,
        _ => false,
    }
}

/// `mixHash` (`lean_uint64_mix_hash`, lean.h).
fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    k = k.wrapping_mul(m);
    k ^= k >> 47;
    k ^= m;
    h ^= k;
    h.wrapping_mul(m)
}

/// `hash n` for a natural number: `UInt64.ofNat n`, its value modulo 2⁶⁴.
fn nat_hash(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

/// `Key.hash`.
pub fn key_hash(k: &Key) -> u64 {
    match k.view() {
        KeyView::Const { a0, a1 } => mix_hash(5237, mix_hash(a0.hash(), nat_hash(a1))),
        KeyView::Fvar { a0, a1 } => mix_hash(3541, mix_hash(lean_hash(a0), nat_hash(a1))),
        KeyView::Lit { a0 } => mix_hash(1879, lean_hash(a0)),
        KeyView::Star => 7883,
        KeyView::Other => 2411,
        KeyView::Arrow => 17,
        KeyView::Proj { a0, a1, a2 } => mix_hash(nat_hash(a2), mix_hash(a0.hash(), nat_hash(a1))),
        _ => unreachable!("Key: a constructor"),
    }
}

/// `hash x` by the type's own `Hashable` instance (lean-types' HashEq).
fn lean_hash<K: HashEq>(x: &Lean<K>) -> u64 {
    K::lean_hash(x.as_obj())
}

/// The ported declarations with the signatures of their compiled code, for the generated exports
/// (`ports.txt`, `gen/exports.rs`).
pub mod exports {
    use super::*;

    /// `Key.hash k`.
    pub fn hash(k: &Key) -> u64 {
        key_hash(k)
    }

    /// `instBEqKey.beq a b`.
    pub fn beq(a: &Key, b: &Key) -> bool {
        key_beq(a, b)
    }
}
