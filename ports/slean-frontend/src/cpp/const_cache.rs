//! v4.37's imported-constant lookups (lean4 src/library/const_cache.cpp, v4.37.0-rc2; Copyright
//! Lean FRO, Apache 2.0): the C functions behind `ImportedConsts.findConstEntryCached?`,
//! `findExtraEntryCached?` and their module-index forms, over the trees of
//! [`slean_rt::containers::const_trie`], memoized in a [`LookupCache`]: the `ImportedConsts`' own
//! (its `cache?` field, an external object) or the process-global one.

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use slean_rt::containers::{asked, const_trie::LookupCache};

/// `ImportedConsts.findConstEntryCachedImpl cache? t n : Option (ConstantInfo × Nat)` (and
/// `findExtraEntryCachedImpl`'s `Option (Unit × Nat)`). A program asks it of the imports' constants, whichever way it came to them, or of what it made of a module's data (spec 043 FR34).
pub fn find_entry_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj {
    asked::name(n);
    LookupCache::of_option(cache).find_entry(root, n)
}

/// `findConstModIdxCachedImpl cache? t n`: the module index plus one, zero when not found.
pub fn find_mod_idx_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj {
    asked::name(n);
    Obj::boxed(LookupCache::of_option(cache).find_mod_idx(root, n))
}

/// `LookupCache.new : BaseIO LookupCache`: an empty cache in an external object.
pub fn cache_new() -> Obj {
    LookupCache::new_object()
}

lean_obj::export! {
    native fn lean_imported_consts_find_entry_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_entry_cached;
    native fn lean_imported_extra_consts_find_entry_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_entry_cached;
    native fn lean_imported_consts_find_mod_idx_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_mod_idx_cached;
    native fn lean_imported_extra_consts_find_mod_idx_cached(cache: &Obj, root: &Obj, n: &Name) -> Obj = crate::cpp::const_cache::find_mod_idx_cached;
    native fn lean_imported_consts_cache_new() -> Obj = crate::cpp::const_cache::cache_new;
}
