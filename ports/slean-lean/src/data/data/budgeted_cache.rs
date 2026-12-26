//! Port of `Lean.Data.BudgetedCache` (src/Lean/Data/BudgetedCache.lean, new in Lean v4.37;
//! Copyright Lean FRO, LLC, Apache 2.0): a persistent cache holding one candidate per full hash.
//! Insertion replaces the key and the value stored for that hash. Lookup verifies the candidate
//! with a budgeted equality (`BudgetedBEq`) and evicts it when the budget runs out. The backing
//! `PersistentHashMap` compares keys by their hashes alone, so structural key equality is never
//! computed by the map.
//!
//! Typed Rust API: [`empty`], [`insert`] and [`find`] over a key with a [`Key`] (`Hashable`)
//! instance and a [`BudgetedBEq`] implementation, such as Meta.Basic's `InferTypeCache`
//! (`BudgetedCache ExprConfigCacheKey Expr`). The compiled generic declarations are exported in
//! [`entries`].

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::data::budgeted_cache::BudgetedCache;
use lean_types::lean::data::l_bool::LBool;
use lean_types::lean::meta::basic::ExprConfigCacheKey;
use slean_rt::containers::key::{Key, KeyOps};
use slean_rt::containers::phash_map::raw;

/// `class BudgetedBEq α` (`beq : α → α → USize → BaseIO LBool`): equality with a work budget,
/// `undef` when the comparison exhausted it. A definite answer agrees with the key's intended
/// equality; the comparison may depend on pointer sharing.
pub trait BudgetedBEq {
    /// `BudgetedBEq.beq self other budget`.
    fn budgeted_beq(&self, other: &Self, budget: usize) -> LBool;
}

/// `find?`'s default budget (`budget : USize := 64`).
pub const DEFAULT_BUDGET: usize = 64;

/// The backing map's `Hashable` and `BEq`: `hash k`, and keys equal when their hashes are
/// (`⟨fun a b => hash a == hash b⟩`), so the map holds one candidate per full hash.
struct ByHash<H: Fn(&Obj) -> u64>(H);

impl<H: Fn(&Obj) -> u64> KeyOps for ByHash<H> {
    fn hash(&self, k: &Obj) -> u64 {
        (self.0)(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        (self.0)(a) == (self.0)(b)
    }
}

fn key_hash<K: Key>(k: &Obj) -> u64 {
    K::cast_ref(k).key_hash()
}

/// `{}` (`default`: `{ map := PersistentHashMap.empty }`).
pub fn empty<K: Value, V: Value>() -> BudgetedCache<K, V> {
    BudgetedCache::from_obj(raw::mk_empty_entries())
}

/// `c.insert key value` on a map whose keys hash by `hash`.
fn insert_obj(hash: impl Fn(&Obj) -> u64, c: Obj, key: Obj, value: Obj) -> Obj {
    let h = hash(&key);
    raw::insert_aux(&ByHash(hash), c, h, 1, key, value)
}

/// `c.insert key value`: `{ map := c.map.insert key value }`, the key and the value replacing
/// any entry of the same hash.
pub fn insert<K: Key, V: Value>(c: BudgetedCache<K, V>, key: K, value: V) -> BudgetedCache<K, V> {
    BudgetedCache::from_obj(insert_obj(
        key_hash::<K>,
        c.into_obj(),
        key.into_obj(),
        value.into_obj(),
    ))
}

/// Whether `c` has an entry of `key`'s hash, which [`insert`] replaces.
pub fn has_hash<K: Key, V: Value>(c: &BudgetedCache<K, V>, key: &K) -> bool {
    let ops = ByHash(key_hash::<K>);
    raw::find_entry_aux(&ops, c.as_obj(), key.key_hash(), key.as_obj()).is_some()
}

/// What [`find`] found.
pub enum Found<V, C> {
    /// The candidate of the key's hash is equal to the key: its value.
    Hit(V),
    /// No candidate for the key's hash, or one definitely different from the key.
    Miss,
    /// The comparison with the candidate exhausted the budget: a miss, and the cache without the
    /// candidate, which the caller must keep (`find?`'s `onEvict`).
    Evicted(C),
}

/// `c.find? key onEvict budget`: the candidate stored for the key's hash, verified with
/// `BudgetedBEq.beq key stored budget`.
pub fn find<K: Key + BudgetedBEq, V: Value + Clone>(
    c: &BudgetedCache<K, V>,
    key: &K,
    budget: usize,
) -> Found<V, BudgetedCache<K, V>> {
    let ops = ByHash(key_hash::<K>);
    let h = key.key_hash();
    let Some((stored, value)) = raw::find_entry_aux(&ops, c.as_obj(), h, key.as_obj()) else {
        return Found::Miss;
    };
    match key.budgeted_beq(K::cast_ref(stored), budget) {
        LBool::True => Found::Hit(V::cast_ref(value).clone()),
        LBool::False => Found::Miss,
        LBool::Undef => Found::Evicted(BudgetedCache::from_obj(raw::erase_aux(
            &ops,
            c.as_obj().clone(),
            h,
            key.as_obj(),
        ))),
    }
}

/// `instance : BudgetedBEq ExprConfigCacheKey` (src/Lean/Meta/Basic.lean): `.false` when the
/// configuration keys differ, else `a.expr.equalBudgeted b.expr budget`.
impl BudgetedBEq for ExprConfigCacheKey {
    fn budgeted_beq(&self, other: &Self, budget: usize) -> LBool {
        use lean_types::lean::meta::basic::ExprConfigCacheKeyApi as _;
        if self.config_key() != other.config_key() {
            return LBool::False;
        }
        lbool_of(slean_leanobj::expr_eq_budgeted::expr_equal_budgeted(
            self.expr(),
            other.expr(),
            budget,
        ))
    }
}

/// The `LBool` of its constructor index (`false` 0, `true` 1, `undef` 2).
fn lbool_of(i: u8) -> LBool {
    match i {
        0 => LBool::False,
        1 => LBool::True,
        _ => LBool::Undef,
    }
}

/// The compiled declarations of `Lean.Data.BudgetedCache`, generic in their key and value types:
/// the instances arrive as objects (`Hashable α` and `BudgetedBEq α` are one-field classes,
/// compiled as their functions).
pub mod entries {
    use super::*;
    use lean_types::init::prelude::Monad;
    use lean_types::prelude::*;

    fn erased() -> Obj {
        Obj::boxed(0)
    }

    /// `hash k` through a `Hashable` instance (its function `α → UInt64`, the result boxed).
    fn inst_hash(inst: &Obj, k: &Obj) -> u64 {
        use lean_types::containers::BoxedApi as _;
        let r = Closure::cast_ref(inst).apply(vec![k.clone()]);
        lean_types::containers::Boxed::<u64>::cast_ref(&r).get()
    }

    /// `default` (`instInhabitedBudgetedCache.default`): the empty cache.
    #[lean_obj::lean_export(
        "Lean.instInhabitedBudgetedCache.default",
        erased = [0, 1],
        boxed,
        red_arg(void),
        red_arg_boxed
    )]
    pub fn inst_inhabited_default(_inst: &Obj) -> BudgetedCache<Obj, Obj> {
        empty()
    }

    /// `instance : Inhabited (BudgetedCache α β)`: `⟨default⟩`, a one-field class compiled as its
    /// value.
    #[lean_obj::lean_export(
        "Lean.instInhabitedBudgetedCache",
        erased = [0, 1],
        boxed,
        red_arg(void),
        red_arg_boxed
    )]
    pub fn inst_inhabited(_inst: &Obj) -> BudgetedCache<Obj, Obj> {
        empty()
    }

    /// `instance : EmptyCollection (BudgetedCache α β) := ⟨default⟩`, compiled as its value.
    #[lean_obj::lean_export(
        "Lean.BudgetedCache.instEmptyCollection",
        erased = [0, 1],
        boxed,
        red_arg(void),
        red_arg_boxed
    )]
    pub fn inst_empty_collection(_inst: &Obj) -> BudgetedCache<Obj, Obj> {
        empty()
    }

    /// `BudgetedCache.insert c key value`, hashing through the `Hashable` instance.
    #[lean_obj::lean_export("Lean.BudgetedCache.insert", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn insert(
        inst: Obj,
        c: BudgetedCache<Obj, Obj>,
        key: Obj,
        value: Obj,
    ) -> BudgetedCache<Obj, Obj> {
        BudgetedCache::from_obj(insert_obj(
            |k: &Obj| inst_hash(&inst, k),
            c.into_obj(),
            key,
            value,
        ))
    }

    /// `BudgetedCache.find? c key onEvict budget` in a monad `m` with `MonadLiftT BaseIO m`:
    /// `pure none` without a candidate; else `BudgetedBEq.beq key stored budget`, lifted, and on
    /// `.true` the value, on `.false` none, on `.undef` `onEvict` of the cache without the
    /// candidate, then none.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "Lean.BudgetedCache.find?",
        erased = [0, 2, 4],
        boxed,
        red_arg(x1, x3, x5, x6, x7, x8, x9, x10),
        red_arg_boxed
    )]
    pub fn find(
        inst_hashable: Obj,
        inst_beq: Obj,
        mon: Monad<Obj>,
        lift: Obj,
        c: BudgetedCache<Obj, Obj>,
        key: Obj,
        on_evict: Obj,
        budget: usize,
    ) -> Obj {
        let pure = |a: Obj| {
            Closure::cast_ref(mon.to_applicative().to_pure().pure()).apply(vec![erased(), a])
        };
        let hash = {
            let inst = inst_hashable.clone();
            move |k: &Obj| inst_hash(&inst, k)
        };
        let h = hash(&key);
        let ops = ByHash(hash);
        let Some((stored, value)) = raw::find_entry_aux(&ops, c.as_obj(), h, &key) else {
            return pure(lean_types::Option::<Obj>::none().into_obj());
        };
        let (stored, value) = (stored.clone(), value.clone());
        // `← BudgetedBEq.beq key stored budget`: the `BaseIO LBool` action, lifted into `m`
        let action = Closure::cast_ref(&inst_beq).apply(vec![
            key.clone(),
            stored,
            lean_types::Boxed::<usize>::new(budget).into_obj(),
        ]);
        let lifted = Closure::cast_ref(&lift).apply(vec![erased(), action]);
        let evicted = raw::erase_aux(&ops, c.into_obj(), h, &key);
        let held = (mon.clone(), value, on_evict, evicted);
        let k = Closure::over(held, 1, |(mon, value, on_evict, evicted), mut args| {
            let r = args.pop().expect("one argument");
            fn pure(mon: &Monad<Obj>, a: lean_types::Option<Obj>) -> Obj {
                Closure::cast_ref(mon.to_applicative().to_pure().pure())
                    .apply(vec![erased(), a.into_obj()])
            }
            match r.unbox() {
                Some(1) => pure(&mon, lean_types::Option::some(value)),
                Some(0) => pure(&mon, lean_types::Option::none()),
                _ => {
                    let evict = Closure::cast_ref(&on_evict).apply(vec![evicted]);
                    let then = Closure::over(mon.clone(), 1, |mon, _| {
                        pure(&mon, lean_types::Option::none())
                    });
                    Closure::cast_ref(mon.to_bind().bind()).apply(vec![
                        erased(),
                        erased(),
                        evict,
                        then.into_obj(),
                    ])
                }
            }
        });
        Closure::cast_ref(mon.to_bind().bind()).apply(vec![
            erased(),
            erased(),
            lifted,
            k.into_obj(),
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::Nat;

    /// The test keys' budgeted equality: exhausted with no budget, else `Nat` equality.
    impl BudgetedBEq for Nat {
        fn budgeted_beq(&self, other: &Self, budget: usize) -> LBool {
            if budget == 0 {
                LBool::Undef
            } else if self == other {
                LBool::True
            } else {
                LBool::False
            }
        }
    }

    /// spec 016 FR6: `find` answers as v4.37's `BudgetedCache.find?`: a hit on `.true`; a miss
    /// without a candidate or on `.false`; on `.undef` a miss plus the cache without the
    /// candidate. `insert` replaces the entry of the same full hash. A `Nat` key hashes as its
    /// low 64 bits, so 1 and 2^64 + 1 compete for one slot.
    #[test]
    fn find_verifies_the_candidate_and_evicts_on_exhaustion() {
        let (one, two, big) = (Nat::from_u64(1), Nat::from_u64(2), Nat::from_limbs(&[1, 1]));
        let (ten, twenty) = (Nat::from_u64(10), Nat::from_u64(20));
        let c = insert(empty::<Nat, Nat>(), one.clone(), ten.clone());
        assert!(matches!(find(&c, &one, 64), Found::Hit(v) if v == ten));
        assert!(matches!(find(&c, &two, 64), Found::Miss));
        // the same hash, another key: the candidate is compared and differs
        assert!(matches!(find(&c, &big, 64), Found::Miss));
        // insertion replaces the candidate of that hash
        let c2 = insert(c.clone(), big.clone(), twenty.clone());
        assert!(matches!(find(&c2, &one, 64), Found::Miss));
        assert!(matches!(find(&c2, &big, 64), Found::Hit(v) if v == twenty));
        // exhaustion: a miss, and the cache without the candidate
        match find(&c, &one, 0) {
            Found::Evicted(c3) => assert!(matches!(find(&c3, &one, 64), Found::Miss)),
            _ => panic!("an exhausted comparison evicts the candidate"),
        }
    }
}
