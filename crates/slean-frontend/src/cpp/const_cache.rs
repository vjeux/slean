//! v4.37's imported-constant lookups (lean4 src/library/const_cache.cpp, v4.37.0-rc2; Copyright
//! Lean FRO, Apache 2.0): the C functions behind `ImportedConsts.findConstEntryCached?`,
//! `findExtraEntryCached?` and their module-index forms, over the trees of
//! [`lean_containers::const_trie`].
//!
//! Lean memoizes these lookups in a lock-free table (`LookupCache`, an external object owned by
//! an `ImportedConsts`, or a process-global one). The table is invisible to the results. A lookup
//! that misses runs the tree walk outside the heartbeat count, since whether it misses depends on
//! other threads, and its result object is marked multi-threaded, never exclusive. This port
//! keeps those two observable properties for every lookup and has no table yet: each lookup
//! walks the tree (perf/OPPORTUNITIES.md), and `LookupCache.new` returns an opaque object that
//! nothing reads.

use lean_obj::{Obj, Value};
use lean_types::init::prelude::Name;

/// `findEntry?` outside the heartbeat count, its result multi-threaded (`find_cached_miss`).
fn find_entry_uncounted(root: &Obj, n: &Name) -> Obj {
    let heartbeats = slean_rt::alloc::get_num_heartbeats();
    let r = lean_containers::const_trie::find_entry(root, n);
    slean_rt::alloc::set_heartbeats(heartbeats);
    lean_obj::Shared::new(r).into_inner()
}

/// `ImportedConsts.findConstEntryCachedImpl cache? t n : Option (ConstantInfo × Nat)`.
pub fn find_entry_cached(_cache: &Obj, root: &Obj, n: &Name) -> Obj {
    find_entry_uncounted(root, n)
}

/// `findConstModIdxCachedImpl cache? t n`: the module index plus one, zero when not found (the
/// walk allocates nothing).
pub fn find_mod_idx_cached(_cache: &Obj, root: &Obj, n: &Name) -> Obj {
    Obj::boxed(lean_containers::const_trie::find_mod_idx(root, n))
}

/// `LookupCache.new : BaseIO LookupCache`: an opaque object (a closure no code applies) standing
/// for the table.
pub fn cache_new() -> Obj {
    lean_obj::closure::Closure::from_fn_with(Vec::new(), 1, |_, _| Obj::boxed(0)).into_obj()
}

slean_version::if_ge_4_37! {
    lean_obj::export! {
        native fn lean_imported_consts_find_entry_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_entry_cached;
        native fn lean_imported_extra_consts_find_entry_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_entry_cached;
        native fn lean_imported_consts_find_mod_idx_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_mod_idx_cached;
        native fn lean_imported_extra_consts_find_mod_idx_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_mod_idx_cached;
        native fn lean_imported_consts_cache_new() -> Obj = crate::cpp::const_cache::cache_new;
    }
}
