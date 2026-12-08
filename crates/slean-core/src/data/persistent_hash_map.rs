//! `Lean.PersistentHashMap` (Lean/Data/PersistentHashMap.lean): the kernel track's
//! allocation-exact implementation in slean-leanobj (`containers::phash_map`) is the twin; this
//! module names it for slean-core's users. A map is its root `Node`: `entries` (constructor 0,
//! an array of 32 `Entry`s: `entry k v` = constructor 0, `ref node` = constructor 1,
//! `null` = box(2)) or `collision` (constructor 1: keys, values).

pub use slean_leanobj::containers::phash_map::{
    REUSE, Shape, contains, erase, find, insert, to_list,
};
pub use slean_leanobj::containers::{KeyOps, NAME, NAT};
