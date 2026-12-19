//! Tests of the identity memo (`slean_rt::containers::id_memo`) on slean-rt alone.

use lean_obj::Obj;
use slean_rt::containers::id_memo::{IdMemo, id_memoized, id_memoized_read, release_thread_memos};
use std::cell::RefCell;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    slean_rt_core::lean::lean_box(0)
}

thread_local! {
    static MEMO: RefCell<IdMemo<Obj>> = const { RefCell::new(IdMemo::new()) };
}

/// A memoized read: the lookup runs on a miss only, the read sees the held value, and a read
/// that looks up through the same memo bypasses it instead of failing on its borrow.
#[test]
fn memoized_reads_hit_and_reentrant_reads_bypass_the_memo() {
    let (map, key) = (Obj::boxed(1), Obj::boxed(2));
    let unbox = |v: &Obj| v.unbox();
    assert_eq!(
        id_memoized_read(&MEMO, &map, &key, || Obj::boxed(7), unbox),
        Some(7)
    );
    let hit = id_memoized_read(&MEMO, &map, &key, || panic!("a hit runs no lookup"), unbox);
    assert_eq!(hit, Some(7));
    let nested = id_memoized_read(
        &MEMO,
        &map,
        &key,
        || panic!("a hit"),
        |_| id_memoized_read(&MEMO, &map, &Obj::boxed(40), || Obj::boxed(9), unbox),
    );
    assert_eq!(nested, Some(9));
    // The bypassed lookup was not memoized: it runs again. (Keys 2 and 40 use different slots:
    // a slot holds one key.)
    let again = id_memoized_read(&MEMO, &map, &Obj::boxed(40), || Obj::boxed(11), unbox);
    assert_eq!(again, Some(11));
    assert_eq!(
        id_memoized(&MEMO, &map, &key, || panic!("a hit")).unbox(),
        Some(7)
    );
    // Another map version answers for itself.
    let other = id_memoized(&MEMO, &Obj::boxed(5), &key, || Obj::boxed(13));
    assert_eq!(other.unbox(), Some(13));
}

thread_local! {
    static VERSIONS: RefCell<IdMemo<Obj>> = const { RefCell::new(IdMemo::new()) };
}

/// A third map version takes over the way used least recently: what that way answered for the
/// old version (its other slots too) is a miss for the new one, and the old version is a miss
/// once its way is gone.
#[test]
fn a_new_map_version_never_hits_an_older_versions_entries() {
    let (a, b, c) = (Obj::boxed(100), Obj::boxed(200), Obj::boxed(300));
    let (k1, k2) = (Obj::boxed(2), Obj::boxed(40));
    let run =
        |map: &Obj, key: &Obj, v: usize| id_memoized(&VERSIONS, map, key, || Obj::boxed(v)).unbox();
    assert_eq!(run(&a, &k1, 1), Some(1));
    assert_eq!(run(&a, &k2, 2), Some(2));
    assert_eq!(run(&b, &k1, 3), Some(3));
    // `c` replaces `a`'s way (the least recent): neither of `a`'s keys hits for `c`.
    assert_eq!(run(&c, &k1, 4), Some(4));
    assert_eq!(run(&c, &k2, 5), Some(5));
    assert_eq!(run(&c, &k1, 0), Some(4));
    assert_eq!(run(&b, &k1, 0), Some(3));
    // `a` is gone: it misses, and replaces `c` (now the least recent).
    assert_eq!(run(&a, &k2, 6), Some(6));
    assert_eq!(run(&b, &k1, 0), Some(3));
}

thread_local! {
    static RELEASED: RefCell<IdMemo<Obj>> = const { RefCell::new(IdMemo::new()) };
}

/// spec 010 FR24: `release_thread_memos` (run when a task manager worker goes idle and when a
/// thread ends its Lean code) lets go of what this thread's memos hold: the map version, the key
/// and the value. A later lookup fills the memo again, and a release lets go again.
#[test]
fn released_memos_hold_nothing() {
    let heap = |n: usize| Obj::new_ctor(0, [Obj::boxed(n)], 0).finish();
    let (map, key, value) = (heap(1), heap(2), heap(3));
    for _ in 0..2 {
        drop(id_memoized(&RELEASED, &map, &key, || value.clone()));
        assert!(!map.is_exclusive() && !key.is_exclusive() && !value.is_exclusive());
        release_thread_memos();
        assert!(map.is_exclusive() && key.is_exclusive() && value.is_exclusive());
    }
}

/// spec 017 FR29: a key's slot depends on all of its address, not only on bits 4 to 11 (the
/// low bits of `(addr >> 4) * φ`, which the slot used to be): keys 4 KiB apart all used one slot
/// and evicted each other; now nearly all of them stay memoized.
#[test]
fn keys_4_kib_apart_stay_memoized() {
    thread_local! {
        static SPREAD: RefCell<IdMemo<usize>> = const { RefCell::new(IdMemo::new()) };
    }
    let map = Obj::boxed(1);
    // A boxed scalar's address is `n << 1 | 1`: these are 4 KiB apart, bits 4 to 11 alike.
    let keys: Vec<Obj> = (1..=64).map(|i| Obj::boxed(i * 2048)).collect();
    for (i, k) in keys.iter().enumerate() {
        id_memoized(&SPREAD, &map, k, || i);
    }
    let hits = keys
        .iter()
        .enumerate()
        .filter(|(i, k)| id_memoized(&SPREAD, &map, k, || usize::MAX) == *i)
        .count();
    assert!(hits >= 48, "{hits} of 64 keys 4 KiB apart stayed memoized");
}
