//! Lookups in v4.37's per-module constant prefix trees and their import-time merge (lean4
//! src/Lean/ConstTrie.lean, v4.37.0-rc2; Copyright Lean FRO, Apache 2.0), on the objects as
//! compiled code lays them out:
//!
//! ```text
//! ConstTrie α     leaf key val (0) | inner key children (1) | node key val children (2)
//! ImportedTree α  mod modIdx tree (0) | merged key entry? children (1)
//!                 | lazy key entry? (Thunk children) (2)
//! ImportedConsts  { cache? : Option LookupCache, tree : ImportedTree α }
//! ```
//!
//! A node's children are sorted by their keys' name hashes and found by binary search, the final
//! component telling apart equal hashes (`findChildIdx?`). A path is the looked-up name and its
//! prefixes, innermost first (`prefixesOf`); a walk starts at the root with `i = path.len()` and
//! steps to the child keyed `path[i - 1]`.

use super::name::hash_of;
use super::regions::Kept;
use lean_obj::{LArray, LString, LThunk, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use slean_base::const_trie::{Trees, tree_of};
use slean_base::hash::table::FxHashMap;
use slean_base::regions::reading;

/// `lastPartEq a b`: whether the final components agree (both prefixes known to be equal).
pub fn last_part_eq(a: &Obj, b: &Obj) -> bool {
    match (a.ctor(), b.ctor()) {
        (None, None) => true,
        (Some(ca), Some(cb)) if ca.tag() == cb.tag() => {
            let (x, y) = (ca.field(1), cb.field(1));
            if ca.tag() == 1 {
                LString::cast_ref(x).as_bytes() == LString::cast_ref(y).as_bytes()
            } else {
                Nat::cast_ref(x) == Nat::cast_ref(y)
            }
        }
        _ => false,
    }
}

/// `findChildIdx? cs keyOf k`: the index of the child keyed `k` among `cs`, sorted by key hash
/// (the first index whose key hash is at least `k`'s, then the run of equal hashes).
fn find_child_idx(cs: &LArray<Obj>, key_of: fn(&Obj) -> &Obj, k: &Obj) -> Option<usize> {
    let cs = cs.as_slice();
    let h = hash_of(k);
    let (mut lo, mut hi) = (0, cs.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if hash_of(key_of(&cs[mid])) < h {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    for j in lo..cs.len() {
        let c = key_of(&cs[j]);
        if hash_of(c) != h {
            return None;
        }
        if last_part_eq(c, k) {
            return Some(j);
        }
    }
    None
}

/// `prefixesOf n`: `n` and its prefixes, innermost first, without the anonymous root.
fn prefixes_of(n: &Name) -> Vec<&Obj> {
    let mut out = Vec::with_capacity(8);
    let mut n = n.obj();
    while let Some(c) = n.ctor() {
        out.push(n);
        n = c.field(0);
    }
    out
}

/// `ConstTrie.key`.
pub fn trie_key(t: &Obj) -> &Obj {
    t.ctor().expect("a ConstTrie").field(0)
}

/// A name as a hash map key: Lean's structural equality, its stored hash.
#[derive(Clone)]
pub struct Key(pub Obj);

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        use super::key::Key as _;
        Name::cast_ref(&self.0).key_eq(Name::cast_ref(&other.0))
    }
}

impl Eq for Key {}

impl std::hash::Hash for Key {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(hash_of(&self.0));
    }
}

/// `ConstTrie.mk key val? children`: the node of the shape its value and children make
/// (`children` sorted by key hash).
pub fn trie_mk(key: Obj, val: Option<Obj>, children: LArray<Obj>) -> Obj {
    match (val, children.is_empty()) {
        (Some(v), true) => leaf(key, v),
        (Some(v), false) => Obj::new_ctor(2, [key, v, children.into_obj()], 0).finish(),
        (None, _) => Obj::new_ctor(1, [key, children.into_obj()], 0).finish(),
    }
}

/// `ConstTrie.leaf key val`.
fn leaf(key: Obj, val: Obj) -> Obj {
    Obj::new_ctor(0, [key, val], 0).finish()
}

/// [`trie_mk`] of `children` that are in no array yet.
pub fn trie_of(key: Obj, val: Option<Obj>, children: &[Obj]) -> Obj {
    match val {
        Some(v) if children.is_empty() => leaf(key, v),
        val => trie_mk(key, val, LArray::from_slice(children)),
    }
}

/// `parentOf n`: its prefix (`anonymous`'s is itself).
pub fn parent_of(n: &Obj) -> Obj {
    n.ctor().map_or_else(|| n.clone(), |c| c.field(0).clone())
}

/// The names of a module that's saved, by their objects: equal ones can be several there.
#[derive(Default)]
struct ByObjects(FxHashMap<Key, u32>);

impl Trees for ByObjects {
    type Name = Key;
    type Val = Obj;
    type Tree = Obj;
    type Error = std::convert::Infallible;

    fn above(&self, name: &Key) -> Result<Option<Key>, Self::Error> {
        Ok(name.0.ctor().map(|_| Key(parent_of(&name.0))))
    }

    fn hash(&self, name: &Key, _: u64) -> Result<u64, Self::Error> {
        Ok(hash_of(&name.0))
    }

    fn place(&mut self, name: &Key) -> &mut u32 {
        self.0.entry(name.clone()).or_default()
    }

    fn make(&mut self, name: &Key, val: Option<Obj>, below: &[Obj]) -> Result<Obj, Self::Error> {
        Ok(trie_of(name.0.clone(), val, below))
    }
}

/// `ConstTrie.ofArrays names vals`, `ConstTrie.ofNames names` with `()` for each value.
fn of_objects(named: impl Iterator<Item = (Obj, Obj)>) -> Obj {
    let named = named.map(|(n, v)| (Key(n), v));
    let Ok(tree) = tree_of(&mut ByObjects::default(), Key(Obj::boxed(0)), named);
    tree
}

/// `ConstTrie.ofArrays names vals`: the tree mapping `names[i]` to `vals[i]`.
pub fn of_arrays(names: &[Obj], vals: &[Obj]) -> Obj {
    of_objects(names.iter().cloned().zip(vals.iter().cloned()))
}

/// `ConstTrie.ofNames names`: the tree holding `names` as keys (each value `()`).
pub fn of_names(names: &[Obj]) -> Obj {
    of_objects(names.iter().map(|n| (n.clone(), Obj::boxed(0))))
}

/// `ConstTrie.findAux t path i`: the value of `path[0]` below `t`, the node for `path[i]` (the
/// root when `i = path.len()`).
fn trie_find_aux<'a>(mut t: &'a Obj, path: &[&Obj], mut i: usize) -> Option<&'a Obj> {
    loop {
        let c = t.ctor().expect("a ConstTrie");
        let children = match c.tag() {
            // `leaf _ v`
            0 => return (i == 0).then(|| c.field(1)),
            // `inner _ cs`
            1 if i == 0 => return None,
            1 => c.field(1),
            // `node _ v cs`
            _ if i == 0 => return Some(c.field(1)),
            _ => c.field(2),
        };
        let cs = LArray::<Obj>::cast_ref(children);
        let j = find_child_idx(cs, trie_key, path[i - 1])?;
        t = &cs.as_slice()[j];
        i -= 1;
    }
}

/// `ImportedTree.key`.
fn tree_key(t: &Obj) -> &Obj {
    let c = t.ctor().expect("an ImportedTree");
    if c.tag() == 0 {
        trie_key(c.field(1))
    } else {
        c.field(0)
    }
}

/// Where a walk of an `ImportedTree` ends: in a module's own tree (its value and module index),
/// at a merged node's `entry? : Option (α × Nat)`, or nowhere.
pub enum Found<'a> {
    Module(&'a Obj, &'a Obj),
    Entry(&'a Obj),
    None,
}

/// `ImportedTree.findEntryAux t path i` as a [`Found`]: a `lazy` node's children are forced
/// (`Thunk.get`) when the walk passes through it.
fn tree_find<'a>(mut t: &'a Obj, path: &[&Obj], mut i: usize) -> Found<'a> {
    loop {
        let c = t.ctor().expect("an ImportedTree");
        let children = match c.tag() {
            // `mod modIdx tree`
            0 => {
                return match trie_find_aux(c.field(1), path, i) {
                    Some(v) => Found::Module(v, c.field(0)),
                    None => Found::None,
                };
            }
            // `merged _ e? cs` and `lazy _ e? cs`
            _ if i == 0 => return Found::Entry(c.field(1)),
            1 => LArray::<Obj>::cast_ref(c.field(2)),
            _ => LThunk::<LArray<Obj>>::cast_ref(c.field(2)).get(),
        };
        let Some(j) = find_child_idx(children, tree_key, path[i - 1]) else {
            return Found::None;
        };
        t = &children.as_slice()[j];
        i -= 1;
    }
}

/// `ImportedConsts.findEntry? t n` (the tree is object 1 of `t`), as a [`Found`] that allocates
/// nothing.
pub fn find<'a>(t: &'a Obj, n: &Name) -> Found<'a> {
    let tree = t.ctor().expect("an ImportedConsts").field(1);
    let path = prefixes_of(n);
    tree_find(tree, &path, path.len())
}

/// `ImportedConsts.findEntry? t n`: the value for `n` with the index of the first module declaring
/// it, `Option (α × Nat)`. An entry in a module's own tree is a new `(value, modIdx)` pair, as
/// the compiled `findEntryAux` builds it; a merged node's is its stored `entry?`.
pub fn find_entry(t: &Obj, n: &Name) -> Obj {
    match find(t, n) {
        Found::Module(v, idx) => {
            let pair = Obj::new_ctor(0, [v.clone(), idx.clone()], 0).finish();
            Obj::new_ctor(1, [pair], 0).finish()
        }
        Found::Entry(e) => e.clone(),
        Found::None => Obj::boxed(0),
    }
}

/// The module index of `ImportedConsts.findEntry? t n`, plus one, or zero when not found (the
/// `findConstModIdxCached?` scalar, which allocates nothing).
pub fn find_mod_idx(t: &Obj, n: &Name) -> usize {
    let idx = match find(t, n) {
        Found::Module(_, idx) => idx,
        // `some (v, idx)`
        Found::Entry(e) => match e.ctor() {
            Some(c) => c.field(0).ctor().expect("a pair").field(1),
            None => return 0,
        },
        Found::None => return 0,
    };
    idx.unbox().map_or(usize::MAX, |i| i + 1)
}

/// `ImportedConsts.find? t n`: the value for `n`, borrowed.
pub fn find_val<'a>(t: &'a Obj, n: &Name) -> Option<&'a Obj> {
    match find(t, n) {
        Found::Module(v, _) => Some(v),
        Found::Entry(e) => e
            .ctor()
            .map(|c| c.field(0).ctor().expect("a pair").field(0)),
        Found::None => None,
    }
}

/// v4.37's lookup cache (lean4 src/library/const_cache.cpp): memoized [`find_entry`] results,
/// misses included, keyed by the `ImportedConsts` looked up in (compared by address) and the name
/// (by hash and equality). An `ImportedConsts` of an environment that may be freed owns one, in an
/// external object of its `cache?` field ([`LookupCache::new_object`]); every other lookup uses
/// the process-global one ([`LookupCache::global`]), whose entries also pin their root, as
/// Lean's do: a freed root's address could otherwise be reused by another `ImportedConsts`.
///
/// Observable behavior is Lean's: a miss walks the tree outside the heartbeat count (whether it
/// misses depends on other threads), and every result is multi-threaded, never exclusive.
/// Lean's table is lock-free, open-addressed, never replaces an entry and drops an insertion whose
/// probe window is full; here shards of hash maps under read-write locks hold every entry (same
/// results: an entry is only ever the walk's result).
///
/// spec 003 FR17: what an entry holds may lie in a file that the program has freed since, so a shard forgets all it had once a region was
/// freed.
pub struct LookupCache {
    shards: Box<[slean_base::sync::RwLock<CacheShard>]>,
    /// The global cache pins the roots it was asked about.
    pins_roots: bool,
}

/// Results by [`LookupCache::entry_hash`].
type CacheShard = Kept<slean_base::hash::table::FxHashMap<u64, Vec<CacheEntry>>>;

/// One cached lookup: the root's address (and the root itself in the global cache), the name and
/// the `Option (α × Nat)` result, both multi-threaded.
struct CacheEntry {
    root: usize,
    _root_pin: Option<lean_obj::Shared<Obj>>,
    key: lean_obj::Shared<Name>,
    val: lean_obj::Shared<Obj>,
}

impl lean_obj::external::ExternalValue for LookupCache {
    const ONLY_REMEMBERS: bool = true;
}

const CACHE_SHARDS: usize = 64;

impl LookupCache {
    fn new(pins_roots: bool) -> LookupCache {
        LookupCache {
            shards: (0..CACHE_SHARDS).map(|_| Default::default()).collect(),
            pins_roots,
        }
    }

    /// The process-global cache (`g_global_cache`).
    pub fn global() -> &'static LookupCache {
        static GLOBAL: slean_base::sync::LazyLock<LookupCache> =
            slean_base::sync::LazyLock::new(|| LookupCache::new(true));
        &GLOBAL
    }

    fn class() -> lean_obj::external::ExternalClass<LookupCache> {
        static CLASS: slean_base::sync::OnceLock<lean_obj::external::ExternalClass<LookupCache>> =
            slean_base::sync::OnceLock::new();
        *CLASS.get_or_init(lean_obj::external::ExternalClass::of)
    }

    /// `LookupCache.new`: a new cache in an external object (which, as Lean's, cannot be
    /// compacted).
    pub fn new_object() -> Obj {
        Self::class().wrap(LookupCache::new(false))
    }

    /// The cache an `Option LookupCache` names: its own, or the global one for `none`.
    pub fn of_option(opt: &Obj) -> &LookupCache {
        match opt.ctor() {
            Some(c) => Self::class()
                .get(c.field(0))
                .expect("an Option LookupCache"),
            None => Self::global(),
        }
    }

    fn entry_hash(root: &Obj, n: &Name) -> u64 {
        hash_of(n.obj()) ^ ((root.addr() as u64) >> 4)
    }

    /// The cached result for `n` in `root`, if any (shared, multi-threaded). (A name that was asked for may be of another environment's file,
    /// which has its bytes until this is through: [`reading`].)
    fn lookup(&self, h: u64, root: &Obj, n: &Name) -> Option<Obj> {
        use crate::containers::key::Key as _;
        reading(|| {
            let shard = self.shards[(h as usize) % CACHE_SHARDS]
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            shard.current()?.get(&h)?.iter().find_map(|e| {
                (e.root == root.addr() && e.key.get().key_eq(n)).then(|| e.val.get().clone())
            })
        })
    }

    /// `findEntry?` for `n` in `root` through the cache (`find_cached_in`): a hit's stored result,
    /// or the walk's on a miss, outside the heartbeat count and multi-threaded, then stored.
    pub fn find_entry(&self, root: &Obj, n: &Name) -> Obj {
        let h = Self::entry_hash(root, n);
        if let Some(r) = self.lookup(h, root, n) {
            return r;
        }
        let heartbeats = slean_rt_core::alloc::get_num_heartbeats();
        let r = find_entry(root, n);
        slean_rt_core::alloc::set_heartbeats(heartbeats);
        let val = lean_obj::Shared::new(r);
        let r = val.get().clone();
        let entry = CacheEntry {
            root: root.addr(),
            _root_pin: self.pins_roots.then(|| lean_obj::Shared::new(root.clone())),
            key: lean_obj::Shared::new(n.clone()),
            val,
        };
        // A racing thread may have stored the same lookup meanwhile: one entry per key.
        reading(|| {
            use crate::containers::key::Key as _;
            let mut shard = self.shards[(h as usize) % CACHE_SHARDS]
                .write()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let map = shard.get_or_insert_with(Default::default);
            let entries = map.entry(h).or_default();
            let is_it = |e: &CacheEntry| e.root == entry.root && e.key.get().key_eq(n);
            if !entries.iter().any(is_it) {
                entries.push(entry);
            }
        });
        r
    }

    /// The module index of [`LookupCache::find_entry`]'s result plus one, zero for `none`
    /// (`mod_idx_of`).
    pub fn find_mod_idx(&self, root: &Obj, n: &Name) -> usize {
        let r = self.find_entry(root, n);
        match r.ctor() {
            None => 0,
            Some(c) => {
                let idx = c.field(0).ctor().expect("a pair").field(1);
                idx.unbox().map_or(usize::MAX, |i| i + 1)
            }
        }
    }
}

/// `ConstTrie.find? t n`: the value for `n` in one module's tree (an object of `ConstTrie α`),
/// borrowed.
pub fn trie_find<'a>(t: &'a Obj, n: &Name) -> Option<&'a Obj> {
    let path = prefixes_of(n);
    trie_find_aux(t, &path, path.len())
}

/// `ConstTrie.foldlM` at `Id` (Lean/ConstTrie.lean): a `leaf`'s and a `node`'s own value, then its
/// children in order.
fn trie_fold<S>(t: &Obj, s: S, f: &mut impl FnMut(S, &Name, &Obj) -> S) -> S {
    let c = t.ctor().expect("a ConstTrie");
    match c.tag() {
        // `leaf k v`
        0 => f(s, Name::cast_ref(c.field(0)), c.field(1)),
        // `inner k cs`
        1 => LArray::<Obj>::cast_ref(c.field(1))
            .iter()
            .fold(s, |s, ch| trie_fold(ch, s, f)),
        // `node k v cs`
        _ => {
            let s = f(s, Name::cast_ref(c.field(0)), c.field(1));
            LArray::<Obj>::cast_ref(c.field(2))
                .iter()
                .fold(s, |s, ch| trie_fold(ch, s, f))
        }
    }
}

/// `ImportedTree.foldlEntriesM` at `Id`: a module's tree with its index, a `merged` or `lazy`
/// node's `entry?` (its value and first module), then its children in order (a `lazy` node's
/// forced).
fn tree_fold<S>(t: &Obj, s: S, f: &mut impl FnMut(S, &Name, &Obj, &Obj) -> S) -> S {
    let c = t.ctor().expect("an ImportedTree");
    if c.tag() == 0 {
        let idx = c.field(0);
        return trie_fold(c.field(1), s, &mut |s, n, v| f(s, n, v, idx));
    }
    let mut s = s;
    if let Some(e) = c.field(1).ctor() {
        let pair = e.field(0).ctor().expect("a pair");
        s = f(s, Name::cast_ref(c.field(0)), pair.field(0), pair.field(1));
    }
    let children = if c.tag() == 1 {
        LArray::<Obj>::cast_ref(c.field(2))
    } else {
        LThunk::<LArray<Obj>>::cast_ref(c.field(2)).get()
    };
    children.iter().fold(s, |s, ch| tree_fold(ch, s, f))
}

/// Whether no search in `t` finds anything, because there's nothing in it: `ImportedConsts.empty`, as Lean makes it.
pub fn holds_nothing(t: &Obj) -> bool {
    let tree = t.ctor().expect("an ImportedConsts").field(1);
    let c = tree.ctor().expect("an ImportedTree");
    c.tag() == 1 && c.field(1).ctor().is_none() && LArray::<Obj>::cast_ref(c.field(2)).is_empty()
}

/// `ImportedConsts.foldl t f init`: every name and value in Lean's order (a name several modules
/// declare once, at its merged node).
pub fn fold<S>(t: &Obj, init: S, mut f: impl FnMut(S, &Name, &Obj) -> S) -> S {
    let tree = t.ctor().expect("an ImportedConsts").field(1);
    tree_fold(tree, init, &mut |s, n, v, _| f(s, n, v))
}

/// `ImportedConsts.foldlEntriesM t f init` at `Id`: [`fold`] with the index of the first module
/// declaring each name (a boxed `Nat`).
pub fn fold_entries<S>(t: &Obj, init: S, mut f: impl FnMut(S, &Name, &Obj, &Obj) -> S) -> S {
    let tree = t.ctor().expect("an ImportedConsts").field(1);
    tree_fold(tree, init, &mut f)
}
