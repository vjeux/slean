//! Tests of the safe container twins on slean-rt alone: random insertions and erasures against a
//! model, with a key whose hash forces collision nodes and deep tries; persistence (a shared map
//! is copied, never changed) and in-place updates of exclusive maps.

use lean_containers::{HashMapExt, HashSetExt, PersistentHashMapExt, PersistentHashSetExt};
use lean_obj::{HashEq, Kind, LString, Lean, Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use std::collections::BTreeMap;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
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
