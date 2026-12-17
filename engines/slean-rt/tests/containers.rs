//! Tests of the safe container twins on slean-rt alone: random insertions and erasures against a
//! model, with a key whose hash forces collision nodes and deep tries; persistence (a shared map
//! is copied, never changed) and in-place updates of exclusive maps.

use lean_obj::{HashEq, Kind, LString, Lean, Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use slean_rt::containers::{HashMapExt, HashSetExt, PersistentHashMapExt, PersistentHashSetExt};
use std::collections::BTreeMap;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

/// Keys are boxed scalars; their hash keeps only a few distinct values among small numbers, so
/// distinct keys collide on every bit (collision nodes) or share long prefixes (deep tries).
struct TestKey;

impl Kind for TestKey {
    type View<'a> = usize;
    fn view(o: &Obj) -> usize {
        o.unbox().expect("a test key")
    }
    fn matches(o: &Obj) -> bool {
        o.unbox().is_some()
    }
}

fn test_hash(n: usize) -> u64 {
    match n % 5 {
        // Equal hashes: collision nodes below depth 7.
        0 => 7,
        // Hashes sharing their low 30 bits: tries 6 levels deep.
        1 => ((n as u64) << 30) | 0x2aaa_aaaa,
        _ => (n as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15),
    }
}

impl HashEq for TestKey {
    fn lean_hash(o: &Obj) -> u64 {
        test_hash(o.unbox().expect("a test key"))
    }
    fn lean_beq(a: &Obj, b: &Obj) -> bool {
        a.unbox() == b.unbox()
    }
}

type K = Lean<TestKey>;

fn key(n: usize) -> K {
    K::from_obj(Obj::boxed(n))
}

fn val(n: usize) -> LString {
    LString::new(&format!("v{n}"))
}

/// A deterministic stream of operations: (insert?, key, value).
fn ops(seed: u64, n: usize, keys: usize) -> Vec<(bool, usize, usize)> {
    let mut x = seed;
    (0..n)
        .map(|i| {
            x = x
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let k = ((x >> 33) as usize) % keys;
            ((x >> 20) % 4 != 0, k, i)
        })
        .collect()
}

fn phash_contents(m: &PersistentHashMap<K, LString>) -> Vec<(usize, String)> {
    let mut v = m.foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.obj().unbox().unwrap(), v.as_str().to_string()));
        acc
    });
    let n = v.len();
    v.sort();
    v.dedup_by_key(|p| p.0);
    assert_eq!(v.len(), n, "foldl visits each key once");
    v
}

/// spec 017 FR3: the PersistentHashMap twin finds, inserts and erases as a map does, through
/// collision nodes and deep tries.
#[test]
fn persistent_hash_map_matches_a_model() {
    for seed in 1..6 {
        let mut m = PersistentHashMap::<K, LString>::empty();
        let mut model = BTreeMap::new();
        for (ins, k, v) in ops(seed, 3000, 400) {
            if ins {
                m = m.insert(key(k), val(v));
                model.insert(k, format!("v{v}"));
            } else {
                m = m.erase(&key(k));
                model.remove(&k);
            }
        }
        for k in 0..400 {
            assert_eq!(
                m.find(&key(k)).map(|v| v.as_str().to_string()),
                model.get(&k).cloned(),
                "key {k}"
            );
            assert_eq!(m.contains(&key(k)), model.contains_key(&k));
        }
        let want: Vec<(usize, String)> = model.into_iter().collect();
        assert_eq!(phash_contents(&m), want);
        for (k, _) in &want {
            let (stored, _) = m.find_entry(&key(*k)).expect("present");
            assert_eq!(stored.obj().unbox(), Some(*k));
        }
        let emptied = want.iter().fold(m, |m, (k, _)| m.erase(&key(*k)));
        assert!(emptied.is_empty());
    }
}

/// spec 003 FR4: an update of a shared map leaves the other holder's map unchanged; an exclusive
/// map is updated in place (the same root object).
#[test]
fn persistent_hash_map_updates_copy_shared_and_reuse_exclusive() {
    let mut m = PersistentHashMap::<K, LString>::empty();
    for k in 0..200 {
        m = m.insert(key(k), val(k));
    }
    let before = phash_contents(&m);
    let shared = m.clone();
    let m2 = m
        .insert(key(3), val(1000))
        .erase(&key(10))
        .insert(key(500), val(500));
    assert_eq!(phash_contents(&shared), before);
    assert_eq!(m2.find(&key(3)).unwrap().as_str(), "v1000");
    assert!(!m2.contains(&key(10)) && m2.contains(&key(500)));
    drop(shared);
    let addr = m2.obj().addr();
    let m3 = m2.insert(key(4), val(4000));
    assert_eq!(m3.obj().addr(), addr);
}

/// spec 017 FR3: the PersistentHashSet twin is the map with unit values; `find` returns the
/// stored representative.
#[test]
fn persistent_hash_set_matches_a_model() {
    let mut s = PersistentHashSet::<K>::empty();
    let mut model = std::collections::BTreeSet::new();
    for (ins, k, _) in ops(9, 2000, 300) {
        if ins {
            s = s.insert(key(k));
            model.insert(k);
        } else {
            s = s.erase(&key(k));
            model.remove(&k);
        }
    }
    for k in 0..300 {
        assert_eq!(s.contains(&key(k)), model.contains(&k));
        assert_eq!(
            s.find(&key(k)).and_then(|r| r.obj().unbox()),
            model.contains(&k).then_some(k)
        );
    }
    let mut got = s.fold(Vec::new(), |mut acc, k| {
        acc.push(k.obj().unbox().unwrap());
        acc
    });
    got.sort();
    assert_eq!(got, model.into_iter().collect::<Vec<_>>());
}

/// spec 017 FR3, FR6: the Std.HashMap twin finds, inserts and erases as a map does; `{}` has 16
/// buckets and the buckets double when the size passes three quarters of their count.
#[test]
fn hash_map_matches_a_model() {
    let mut m = HashMap::<K, LString>::empty();
    let buckets =
        |m: &HashMap<K, LString>| m.obj().ctor().unwrap().field(1).clone().into_array_len();
    assert_eq!(buckets(&m), 16);
    for k in 0..12 {
        m = m.insert(key(k), val(k));
    }
    assert_eq!(buckets(&m), 16);
    m = m.insert(key(12), val(12));
    assert_eq!((m.size(), buckets(&m)), (13, 32));
    let mut model: BTreeMap<usize, String> = (0..13).map(|k| (k, format!("v{k}"))).collect();
    for (ins, k, v) in ops(4, 3000, 500) {
        if ins {
            m = m.insert(key(k), val(v));
            model.insert(k, format!("v{v}"));
        } else {
            m = m.erase(&key(k));
            model.remove(&k);
        }
        assert_eq!(m.size(), model.len());
    }
    for k in 0..500 {
        assert_eq!(
            m.get(&key(k)).map(|v| v.as_str().to_string()),
            model.get(&k).cloned()
        );
        assert_eq!(
            m.get_key(&key(k)).and_then(|s| s.obj().unbox()),
            model.contains_key(&k).then_some(k)
        );
    }
    let mut got = m.fold(Vec::new(), |mut acc, k, v| {
        acc.push((k.obj().unbox().unwrap(), v.as_str().to_string()));
        acc
    });
    got.sort();
    assert_eq!(got, model.into_iter().collect::<Vec<_>>());
    // `insertIfNew` keeps the existing value.
    let m = m.insert(key(1), val(1)).insert_if_new(key(1), val(2));
    assert_eq!(m.get(&key(1)).unwrap().as_str(), "v1");
}

/// spec 017 FR3: the Std.HashSet twin; `insert` keeps an existing equal key (`insertIfNew`).
#[test]
fn hash_set_matches_a_model() {
    let mut s = HashSet::<K>::with_capacity(100);
    let mut model = std::collections::BTreeSet::new();
    for (ins, k, _) in ops(5, 2000, 300) {
        if ins {
            s = s.insert(key(k));
            model.insert(k);
        } else {
            s = s.erase(&key(k));
            model.remove(&k);
        }
    }
    assert_eq!(s.size(), model.len());
    for k in 0..300 {
        assert_eq!(s.contains(&key(k)), model.contains(&k));
    }
    let n = s.fold(0, |n, _| n + 1);
    assert_eq!(n, model.len());
}

trait ArrayLen {
    fn into_array_len(self) -> usize;
}

impl ArrayLen for Obj {
    fn into_array_len(self) -> usize {
        lean_obj::LArray::<Obj>::from_obj(self).len()
    }
}

/// spec 017 FR3: `ExprPtr` keys (Lean/Meta/Sym/ExprPtr.lean) are pointers: the same object is
/// found, a structurally equal copy is another key.
#[test]
fn expr_ptr_keys_are_pointers() {
    use lean_types::lean::meta::sym::expr_ptr::ExprPtr;
    let e = |n: usize| ExprPtr::from_obj(Obj::new_ctor(9, [Obj::boxed(n)], 8).finish());
    let a = e(1);
    let b = e(1);
    let m = PersistentHashMap::<ExprPtr, LString>::empty().insert(a.clone(), val(1));
    assert!(m.contains(&a) && !m.contains(&b));
    let h = HashMap::<ExprPtr, LString>::empty().insert(b.clone(), val(2));
    assert_eq!(h.get(&b).unwrap().as_str(), "v2");
    assert!(h.get(&a).is_none());
    assert_eq!(
        <lean_types::lean::meta::sym::expr_ptr::kinds::ExprPtr as HashEq>::lean_hash(a.obj()),
        (a.obj().addr() >> 3) as u64
    );
}

fn by_value(a: &K, b: &K) -> std::cmp::Ordering {
    a.obj().unbox().cmp(&b.obj().unbox())
}

/// Every node's size is its subtree's count and the weight balance (`delta` 3) holds.
fn check_balanced(t: &Obj) -> usize {
    if t.unbox() == Some(1) {
        return 0;
    }
    let c = t.ctor().expect("a tree node");
    let (l, r) = (check_balanced(c.field(3)), check_balanced(c.field(4)));
    assert_eq!(
        lean_obj::Nat::cast_ref(c.field(0)).to_small(),
        Some(1 + l + r)
    );
    assert!(
        l + r <= 1 || (l <= 3 * r && r <= 3 * l),
        "balanced: {l} vs {r}"
    );
    1 + l + r
}

/// spec 017 FR3: the Std.TreeMap twin finds, inserts and erases as an ordered map does, stays
/// weight-balanced, and folds in key order; TreeSet inserts keep an existing key.
#[test]
fn tree_map_matches_a_model() {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use slean_rt::containers::{TreeMapExt, TreeSetExt};
    let mut m = TreeMap::<K, LString>::empty();
    let mut s = TreeSet::<K>::empty();
    let mut model = BTreeMap::new();
    for (ins, k, v) in ops(11, 4000, 600) {
        if ins {
            m = m.insert(by_value, key(k), val(v));
            s = s.insert(by_value, key(k));
            model.insert(k, format!("v{v}"));
        } else {
            m = m.erase(by_value, &key(k));
            s = s.erase(by_value, &key(k));
            model.remove(&k);
        }
        assert_eq!(m.size(), model.len());
    }
    check_balanced(m.obj());
    check_balanced(s.obj());
    for k in 0..600 {
        assert_eq!(
            m.get(by_value, &key(k)).map(|v| v.as_str().to_string()),
            model.get(&k).cloned()
        );
        assert_eq!(s.contains(by_value, &key(k)), model.contains_key(&k));
    }
    let got = m.foldl(Vec::new(), |mut acc, k, v| {
        acc.push((k.obj().unbox().unwrap(), v.as_str().to_string()));
        acc
    });
    assert_eq!(got, model.into_iter().collect::<Vec<_>>());
    let shared = m.clone();
    let n = shared.size();
    let m2 = m.insert(by_value, key(100_000), val(0));
    assert_eq!((shared.size(), m2.size()), (n, n + 1));
}

/// spec 003 FR8: an update of a multi-threaded tree map through its only reference (an
/// `IO.Ref`'s map, taken out of the reference) reuses its nodes in place, which become
/// single-threaded with the value inserted; a shared map is copied, the other holder's unchanged.
#[test]
fn tree_map_updates_a_multi_threaded_map_held_once_in_place() {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let mut m = TreeMap::<K, LString>::empty();
    for k in 0..200 {
        m = m.insert(by_value, key(k), val(k));
    }
    let m = TreeMap::<K, LString>::from_obj(lean_obj::Shared::new(m.into_obj()).into_inner());
    assert_eq!(m.obj().rc(), -1);
    let root = m.obj().addr();
    let v = val(1000);
    let probe = v.clone();
    // an existing key: the path's nodes are rebuilt with no rebalancing, the root in place
    let m = m.insert(by_value, key(3), v);
    assert_eq!(m.obj().addr(), root, "the root is updated in place");
    assert_eq!(m.obj().rc(), 1, "the updated root is single-threaded");
    assert!(
        probe.as_obj().rc() > 0,
        "an inserted value stays single-threaded"
    );
    let shared = m.clone();
    let m2 = m.insert(by_value, key(4), val(4000));
    assert_ne!(
        m2.obj().addr(),
        root,
        "a shared multi-threaded map is copied"
    );
    assert_eq!(shared.get(by_value, &key(4)).unwrap().as_str(), "v4");
    assert_eq!(m2.get(by_value, &key(4)).unwrap().as_str(), "v4000");
    assert_eq!(m2.get(by_value, &key(3)).unwrap().as_str(), "v1000");
}

/// spec 017 FR3: `Nat` keys hash as Lean's `UInt64.ofNat` (the low 64 bits, big numbers
/// included) and compare by value.
#[test]
fn nat_keys() {
    use lean_obj::Nat;
    use slean_rt::containers::Key;
    let big = Nat::from_limbs(&[5, 1]);
    assert_eq!(big.key_hash(), 5);
    assert_eq!(Nat::small(42).key_hash(), 42);
    let mut m = HashMap::<Nat, Nat>::empty();
    for i in 0..100 {
        m = m.insert(Nat::small(i), Nat::small(i * 2));
    }
    m = m.insert(big.clone(), Nat::small(7));
    assert_eq!(m.get(&Nat::small(21)).and_then(|v| v.to_small()), Some(42));
    assert_eq!(
        m.get(&Nat::from_limbs(&[5, 1])).and_then(|v| v.to_small()),
        Some(7)
    );
    assert_eq!(m.size(), 101);
}

/// spec 017 FR3: `Int` keys hash as Lean's instance (`ofNat n ↦ 2n`, `negSucc n ↦ 2n + 1`,
/// modulo 2^64).
#[test]
fn int_keys() {
    use lean_obj::Int;
    use slean_rt::containers::Key;
    for (x, h) in [(0i64, 0u64), (3, 6), (-1, 1), (-3, 5), (i64::MIN, u64::MAX)] {
        assert_eq!(Int::from_i64(x).key_hash(), h, "hash of {x}");
    }
    let mut m = HashMap::<Int, LString>::empty();
    for x in -50..50 {
        m = m.insert(Int::from_i64(x), val((x + 50) as usize));
    }
    assert_eq!(m.get(&Int::from_i64(-7)).unwrap().as_str(), "v43");
    assert_eq!(m.size(), 100);
}

/// spec 017 FR3: the SMap twin: stage-1 insertions go to the hash map, stage-2 ones to the
/// persistent map; `find` prefers the stage-2 value, `find_prime` the stage-1 one.
#[test]
fn smap_stages() {
    use lean_types::lean::data::s_map::SMap;
    use slean_rt::containers::SMapExt;
    let mut m = SMap::<K, LString>::empty();
    assert!(m.stage1());
    for k in 0..50 {
        m = m.insert(key(k), val(k));
    }
    let m = m.switch();
    assert!(!m.stage1());
    let m = m.insert(key(3), val(300)).insert(key(70), val(70));
    assert_eq!(m.find(&key(3)).unwrap().as_str(), "v300");
    assert_eq!(m.find_prime(&key(3)).unwrap().as_str(), "v3");
    assert!(m.contains(&key(70)) && m.contains(&key(10)) && !m.contains(&key(99)));
    assert!(!m.switch().stage1());
}

/// spec 017 FR3: the PersistentArray twin pushes through the tail into a trie three levels deep
/// and reads every element back, in order.
#[test]
fn persistent_array_push_get_fold() {
    use lean_types::lean::data::persistent_array::PersistentArray;
    use slean_rt::containers::PersistentArrayExt;
    let mut a = PersistentArray::<Obj>::empty();
    let n = 40_000;
    for i in 0..n {
        a = a.push(Obj::boxed(i));
    }
    assert_eq!(a.size(), n);
    for i in [0, 1, 31, 32, 33, 1023, 1024, 1025, 32767, 32768, n - 1] {
        assert_eq!(a.get(i).and_then(|o| o.unbox()), Some(i), "element {i}");
    }
    assert!(a.get(n).is_none());
    let mut next = 0;
    a.foldl((), |(), x| {
        assert_eq!(x.unbox(), Some(next));
        next += 1;
    });
    assert_eq!(next, n);
    let shared = a.clone();
    let b = a.push(Obj::boxed(n));
    assert_eq!((shared.size(), b.size()), (n, n + 1));
}

/// The red-black invariants: no red node has a red child, every path has the same number of
/// black nodes; returns that number.
fn check_red_black(t: &Obj) -> usize {
    if t.unbox() == Some(0) {
        return 1;
    }
    let c = t.ctor().expect("a node");
    let red = c.u8(0) == 0;
    for child in [c.field(0), c.field(3)] {
        if red && child.unbox().is_none() {
            assert_ne!(
                child.ctor().unwrap().u8(0),
                0,
                "a red node with a red child"
            );
        }
    }
    let (l, r) = (check_red_black(c.field(0)), check_red_black(c.field(3)));
    assert_eq!(l, r, "black heights");
    l + usize::from(!red)
}

/// spec 017 FR3: the RBMap twin finds, inserts and erases as an ordered map does and keeps the
/// red-black invariants.
#[test]
fn rbmap_matches_a_model() {
    use lean_types::lean::data::rb_map::RBNode;
    use slean_rt::containers::RBMapExt;
    let mut m = RBNode::<K, LString>::empty();
    let mut model = BTreeMap::new();
    for (ins, k, v) in ops(13, 4000, 500) {
        if ins {
            m = m.insert(by_value, key(k), val(v));
            model.insert(k, format!("v{v}"));
        } else {
            m = m.erase(by_value, &key(k));
            model.remove(&k);
        }
    }
    check_red_black(m.obj());
    for k in 0..500 {
        assert_eq!(
            m.find(by_value, &key(k)).map(|v| v.as_str().to_string()),
            model.get(&k).cloned()
        );
    }
    let got = m.fold(Vec::new(), |mut acc, k, v| {
        acc.push((k.obj().unbox().unwrap(), v.as_str().to_string()));
        acc
    });
    assert_eq!(got, model.into_iter().collect::<Vec<_>>());
}

/// spec 017 FR3: `alter` removes, updates and inserts as a map does (its node shapes are checked
/// against Lean's compiled `PersistentHashMap.alter` by core-selftest).
#[test]
fn persistent_hash_map_alter() {
    let mut m = PersistentHashMap::<K, LString>::empty();
    let mut model = BTreeMap::new();
    for (i, (_, k, v)) in ops(17, 3000, 300).into_iter().enumerate() {
        match i % 4 {
            0 => {
                m = m.alter(key(k), |_| None);
                model.remove(&k);
            }
            1 => {
                m = m.alter(key(k), |o| Some(val(o.map_or(v, |s| s.as_str().len() + v))));
                let new = model.get(&k).map_or(v, |s: &String| s.len() + v);
                model.insert(k, format!("v{new}"));
            }
            2 => m = m.alter(key(k), |o| o),
            _ => {
                let present = model.contains_key(&k);
                m = m.alter(key(k), |o| match o {
                    None => Some(val(v)),
                    Some(_) => None,
                });
                if present {
                    model.remove(&k);
                } else {
                    model.insert(k, format!("v{v}"));
                }
            }
        }
    }
    for k in 0..300 {
        assert_eq!(
            m.find(&key(k)).map(|v| v.as_str().to_string()),
            model.get(&k).cloned(),
            "key {k}"
        );
    }
}

/// spec 031 FR90: the state diff of an insertion into a large `Std.TreeMap` that rotates the
/// root (the rebalancing moves the old root's whole left subtree one level down) stays small: the
/// moved subtrees are references to their place in the state before (32,768 entries: within
/// 4,096 objects, where digesting the moved subtrees whole took 65,536).
/// It is versioned by content: the same insertion into an equal map gives the same digest,
/// another insertion another digest.
#[test]
fn tree_map_rotation_diffs_reference_moved_subtrees() {
    use lean_obj::graph::Walk;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    type Map = TreeMap<Obj, Obj>;
    let cmp = |a: &Obj, b: &Obj| a.unbox().cmp(&b.unbox());
    let root_key = |m: &Map| m.obj().ctor().expect("an inner node").field(1).unbox();
    // Ascending insertions from 20,000 entries until one rotates the root: `(before, after)`.
    let rotation = || {
        let mut m = (0..20_000usize).fold(Map::empty(), |m, i| {
            m.insert(cmp, Obj::boxed(i), Obj::boxed(0))
        });
        for k in 20_000usize.. {
            let after = m.clone().insert(cmp, Obj::boxed(k), Obj::boxed(0));
            if root_key(&after) != root_key(&m) {
                return (m, after, k);
            }
            m = after;
        }
        unreachable!()
    };
    let (before, after, k) = rotation();
    let (twin_before, twin_after, _) = rotation();
    let diff = |after: &Map, before: &Map| {
        Walk::new(4_096)
            .closures()
            .diff(after.obj(), before.obj())
            .expect("within the budget")
            .expect("a change")
    };
    let d = diff(&after, &before);
    assert_eq!(d, diff(&twin_after, &twin_before));
    let other = before.clone().insert(cmp, Obj::boxed(k), Obj::boxed(1));
    assert_ne!(d, diff(&other, &before));
}

/// spec 031 FR90: a state that grows by consing onto a long list (an attribute's handler list, a
/// scope stack) is a small diff: the old list is the before-state's node, referenced, instead of
/// the list compared element by element with its own tail.
#[test]
fn list_push_diffs_reference_the_old_list() {
    use lean_obj::graph::Walk;
    let cons = |h: Obj, t: Obj| Obj::new_ctor(1, [h, t], 0).finish();
    let before = (0..10_000usize).fold(Obj::boxed(0), |l, i| {
        cons(LString::new(&format!("handler {i}")).into_obj(), l)
    });
    let push = |s: &str| cons(LString::new(s).into_obj(), before.clone());
    let d = |after: &Obj| {
        Walk::new(100)
            .closures()
            .diff(after, &before)
            .expect("within the budget")
            .expect("a change")
    };
    assert_eq!(d(&push("new")), d(&push("new")));
    assert_ne!(d(&push("new")), d(&push("other")));
}

/// spec 002 FR21: the empty `Std.TreeMap` is `box(1)` (`Impl.leaf`, constructor 1), the value
/// Lean's `mkNameMap`/`{}` returns; a map built by hand as `box(0)` (which compiled code reads as
/// an `inner` node, a segfault once the module is switched back to compiled) is refused, not
/// read as empty.
#[test]
fn the_empty_tree_map_is_box_1() {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let m = TreeMap::<K, LString>::empty();
    assert_eq!(m.obj().unbox(), Some(1));
    assert_eq!(m.size(), 0);
    let bad = std::panic::catch_unwind(|| TreeMap::<K, LString>::from_obj(Obj::boxed(0)).size());
    assert!(bad.is_err(), "box(0) read as a tree");
}

/// spec 002 FR21: `Lean.RBMap`'s empty tree is `box(0)` (`RBNode.leaf`, constructor 0); another
/// scalar is refused.
#[test]
fn the_empty_rb_map_is_box_0() {
    use lean_types::lean::data::rb_map::RBNode;
    use slean_rt::containers::RBMapExt;
    let m = RBNode::<K, LString>::empty();
    assert_eq!(m.obj().unbox(), Some(0));
    let bad = std::panic::catch_unwind(|| {
        RBNode::<K, LString>::from_obj(Obj::boxed(1)).contains(by_value, &key(3))
    });
    assert!(bad.is_err(), "box(1) read as an RB tree");
}

/// The tree's shape as `(size key left right)`, `.` for a leaf (the keys boxed scalars).
fn tree_shape(t: &Obj) -> String {
    match t.ctor() {
        None => ".".to_string(),
        Some(c) => format!(
            "({} {} {} {})",
            c.field(0).unbox().expect("a size"),
            c.field(1).unbox().expect("a key"),
            tree_shape(c.field(3)),
            tree_shape(c.field(4))
        ),
    }
}

/// spec 002 FR29, spec 017 FR3: `Impl.filter` keeps the bindings its predicate holds for in the
/// tree Lean v4.36.0 builds (`link`/`link2` of the filtered subtrees): the shapes below are
/// stock Lean's for `TreeMap.ofList ((List.range 20).map fun i => ((i * 7) % 20, i))` and its
/// `filter`s (`lean --run`, the tree printed as `(size key left right)`).
#[test]
fn tree_map_filter_links_as_lean() {
    use slean_rt::containers::tree_map::raw;
    let cmp = |a: &Obj, b: &Obj| a.unbox().cmp(&b.unbox());
    let m = (0..20usize).fold(raw::empty(), |m, i| {
        raw::insert(&cmp, m, Obj::boxed((i * 7) % 20), Obj::boxed(i))
    });
    assert_eq!(
        tree_shape(&m),
        "(20 7 (7 3 (3 1 (1 0 . .) (1 2 . .)) (3 5 (1 4 . .) (1 6 . .))) (12 14 (6 11 (3 9 \
         (1 8 . .) (1 10 . .)) (2 12 . (1 13 . .))) (5 16 (1 15 . .) (3 18 (1 17 . .) \
         (1 19 . .)))))"
    );
    let filter = |keep: fn(usize) -> bool| {
        tree_shape(&raw::filter(m.clone(), |k, _| keep(k.unbox().unwrap())))
    };
    assert_eq!(
        filter(|k| k % 3 != 0),
        "(13 7 (4 2 (1 1 . .) (2 4 . (1 5 . .))) (8 14 (4 11 (2 8 . (1 10 . .)) (1 13 . .)) \
         (3 17 (1 16 . .) (1 19 . .))))"
    );
    assert_eq!(
        filter(|k| k < 4 || k > 15),
        "(8 3 (3 1 (1 0 . .) (1 2 . .)) (4 18 (2 17 (1 16 . .) .) (1 19 . .)))"
    );
    assert_eq!(filter(|k| k == 10), "(1 10 . .)");
    assert_eq!(filter(|_| false), ".");
    // The map itself is shared, so unchanged.
    assert_eq!(raw::size(&m), 20);
}
