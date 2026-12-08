//! `Std.HashMap`/`Std.DHashMap` (Std/Data/DHashMap/Internal/Defs.lean): the kernel track's
//! allocation-exact implementation in slean-leanobj (`containers::hash_map`) is the twin; this
//! module names it for slean-core's users. A map is its `Raw`: constructor 0 with fields size and
//! buckets (an array of `AssocList`s: `nil` = box(0), `cons k v tail` = constructor 1).

pub use slean_leanobj::containers::hash_map::{
    contains, expand, get_opt, insert, insert_if_new, keys,
};
pub use slean_leanobj::containers::{KeyOps, NAME, NAT};
