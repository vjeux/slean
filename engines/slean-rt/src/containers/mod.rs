//! Lean's containers as safe Rust over Lean's own objects (SAFETY.md tier 3).
//!
//! Maps and sets that compiled Lean code builds and reads, updated from Rust into exactly the
//! structure Lean's own operations build from the same inputs (spec 017 FR3): the same nodes,
//! buckets, keys and values, in the same order. Updates take their container by value and reuse
//! every exclusive cell on the path (`make_mut`), which is Lean's reset/reuse.
//!
//! - [`PersistentHashMapExt`], [`PersistentHashSetExt`]: `Lean.PersistentHashMap`/`PersistentHashSet`
//!   (Lean/Data/PersistentHashMap.lean, Lean/Data/PersistentHashSet.lean).
//! - [`SMapExt`]: `Lean.SMap` (Lean/Data/SMap.lean); [`PersistentArrayExt`]: `Lean.PersistentArray`
//!   (Lean/Data/PersistentArray.lean).
//! - [`TreeMapExt`], [`TreeSetExt`]: `Std.TreeMap`/`Std.TreeSet` (Std/Data/DTreeMap/Internal), with
//!   `NameMap`/`NameSet` ordered by [`name::quick_cmp`].
//! - [`RBMapExt`]: `Lean.RBMap` (Lean/Data/RBMap.lean), on its `RBNode`.
//! - [`HashMapExt`], [`HashSetExt`]: `Std.HashMap`/`Std.HashSet`
//!   (Std/Data/DHashMap/Internal/Defs.lean, Std/Data/DHashMap/Internal/AssocList/Basic.lean).
//!
//! Keys hash and compare through Lean's own `Hashable` and `BEq` instances ([`Key`], from
//! lean-obj's `HashEq`), so a key lands where Lean puts it.

#![forbid(unsafe_code)]

pub mod asked;
pub mod const_map;
pub mod const_trie;
pub mod hash_map;
pub mod hash_set;
pub mod id_memo;
pub mod key;
pub mod name;
pub mod persistent_array;
pub mod phash_map;
pub mod phash_set;
pub mod rbmap;
pub mod regions;
pub mod smap;
pub mod sorted;
pub mod tree_map;
pub mod tree_set;
pub mod walked;

pub use hash_map::HashMapExt;
pub use hash_set::HashSetExt;
pub use key::Key;
pub use persistent_array::PersistentArrayExt;
pub use phash_map::PersistentHashMapExt;
pub use phash_set::PersistentHashSetExt;
pub use rbmap::RBMapExt;
pub use smap::SMapExt;
pub use tree_map::TreeMapExt;
pub use tree_set::TreeSetExt;
