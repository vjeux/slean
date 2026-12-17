//! Unit tests of `slean_lean::server::snapshot_rpc::store`, moved from `src/server/snapshot_rpc/store.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use slean_lean::server::snapshot_rpc::store::*;
use std::collections::{BTreeMap, HashMap};

mod tests {
    use super::*;

    /// spec 032 FR5: ids are fresh, opaque strings with the store's prefix, never reused.
    #[test]
    fn snapshot_store_ids_are_fresh_and_never_reused() {
        let mut s = SnapshotStore::new(8, "p-");
        let a = s.insert(1);
        let b = s.insert(2);
        assert_ne!(a, b);
        assert!(a.starts_with("p-") && b.starts_with("p-"));
        assert_eq!(s.release([a.as_str()]), 1);
        let c = s.insert(3);
        assert_ne!(c, a, "a released id is not handed out again");
        assert_eq!(s.get(&a), None);
        assert_eq!(s.get(&c), Some(3));
    }

    /// spec 032 FR5: a full table evicts its least recently used entry, a lookup counting as a
    /// use.
    #[test]
    fn snapshot_store_evicts_least_recently_used() {
        let mut s = SnapshotStore::new(2, "s");
        let a = s.insert("a");
        let b = s.insert("b");
        assert_eq!(s.get(&a), Some("a"));
        let c = s.insert("c");
        assert_eq!(s.len(), 2);
        assert_eq!(s.get(&b), None, "b was the least recently used");
        assert_eq!(s.get(&a), Some("a"));
        assert_eq!(s.get(&c), Some("c"));
        assert_eq!(s.evicted(), 1);
    }

    /// spec 032 FR5: release frees exactly the listed ids, clear frees everything, unknown ids
    /// are ignored.
    #[test]
    fn snapshot_store_release_and_clear() {
        let mut s = SnapshotStore::new(10, "x");
        let ids: Vec<String> = (0..5).map(|i| s.insert(i)).collect();
        assert_eq!(s.release([ids[1].as_str(), ids[3].as_str(), "nope"]), 2);
        assert_eq!(s.len(), 3);
        assert_eq!(s.release([ids[1].as_str()]), 0, "released twice");
        assert_eq!(s.clear(), 3);
        assert!(s.is_empty());
        assert_eq!(s.get(&ids[0]), None);
    }

    /// spec 032 FR5: many inserts into a small table keep it at its capacity.
    #[test]
    fn snapshot_store_stays_bounded() {
        let mut s = SnapshotStore::new(16, "b");
        let mut last = String::new();
        for i in 0..10_000u32 {
            last = s.insert(i);
        }
        assert_eq!(s.len(), 16);
        assert_eq!(s.evicted(), 10_000 - 16);
        assert_eq!(s.get(&last), Some(9_999));
    }

    /// spec 032 FR5: the capacity comes from `SLEAN_TUNE=snapshot-capacity` when it is a positive
    /// number.
    #[test]
    fn snapshot_store_capacity_from_env() {
        assert_eq!(capacity_from_env(None), DEFAULT_CAPACITY);
        assert_eq!(capacity_from_env(Some("64")), 64);
        assert_eq!(capacity_from_env(Some(" 7 ")), 7);
        assert_eq!(capacity_from_env(Some("0")), DEFAULT_CAPACITY);
        assert_eq!(capacity_from_env(Some("lots")), DEFAULT_CAPACITY);
    }
}
