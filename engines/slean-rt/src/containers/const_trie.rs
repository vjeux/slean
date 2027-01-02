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

/// The first of the `n` places whose hash, as `at` says it, is at least `h`: `n` where there's none. The hashes are sorted.
///
/// A search by halves looks at 12 of 4,000 children, each somewhere else in memory. Hashes are spread evenly, so `h` says about where it is. Every second step is a half, for hashes that somebody chose:
/// it takes twice as many steps then. (Whichever place a step looks at, the first one that's wanted stays between `lo` and `hi`: proofs/NamesOfAnImport.lean.)
pub fn first_at_least(n: usize, h: u64, at: impl Fn(usize) -> u64) -> usize {
    let (mut lo, mut hi) = (0, n);
    // (what's before `lo` is less than `least`, and what's from `hi` on isn't less than `most`)
    let (mut least, mut most) = (0, u64::MAX);
    let mut halves = false;
    while lo < hi {
        let by = match halves {
            true => (hi - lo) / 2,
            false => {
                let part = u128::from(h.saturating_sub(least)) * (hi - lo) as u128;
                let part = part / (u128::from(most.saturating_sub(least)) + 1);
                (part as usize).min(hi - lo - 1)
            }
        };
        let place = lo + by;
        let its = at(place);
        if its < h {
            (lo, least) = (place + 1, its);
        } else {
            (hi, most) = (place, its);
        }
        halves = !halves;
    }
    lo
}

/// `findChildIdx? cs keyOf k`: the index of the child keyed `k` among `cs`, sorted by key hash
/// (the first index whose key hash is at least `k`'s, then the run of equal hashes).
fn find_child_idx(cs: &LArray<Obj>, key_of: fn(&Obj) -> &Obj, k: &Obj) -> Option<usize> {
    let cs = cs.as_slice();
    let h = hash_of(k);
    let lo = first_at_least(cs.len(), h, |i| hash_of(key_of(&cs[i])));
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

/// `ConstTrie.val?`.
pub fn trie_val(t: &Obj) -> Option<&Obj> {
    let c = t.ctor().expect("a ConstTrie");
    matches!(c.tag(), 0 | 2).then(|| c.field(1))
}

/// A `ConstTrie`'s children, none for a `leaf`.
pub fn trie_children(t: &Obj) -> Option<&LArray<Obj>> {
    let c = t.ctor().expect("a ConstTrie");
    match c.tag() {
        0 => None,
        1 => Some(LArray::cast_ref(c.field(1))),
        _ => Some(LArray::cast_ref(c.field(2))),
    }
}

/// `ConstTrie.findAux t path i`: the value of `path[0]` below `t`, the node for `path[i]` (the
/// root when `i = path.len()`).
fn trie_find_aux<'a>(mut t: &'a Obj, path: &[&Obj], mut i: usize) -> Option<&'a Obj> {
    while i > 0 {
        let cs = trie_children(t)?;
        i -= 1;
        t = &cs.as_slice()[find_child_idx(cs, trie_key, path[i])?];
    }
    trie_val(t)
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

/// The children of `t`, a `merged` or a `lazy` `ImportedTree`: the latter's are forced (`Thunk.get`) when a walk passes through it.
fn tree_children(t: &Obj) -> &LArray<Obj> {
    let c = t.ctor().expect("an ImportedTree");
    match c.tag() {
        1 => LArray::cast_ref(c.field(2)),
        _ => LThunk::<LArray<Obj>>::cast_ref(c.field(2)).get(),
    }
}

/// `ImportedTree.findEntryAux t path i` as a [`Found`].
fn tree_find<'a>(mut t: &'a Obj, path: &[&Obj], mut i: usize) -> Found<'a> {
    loop {
        let c = t.ctor().expect("an ImportedTree");
        // `mod modIdx tree`
        if c.tag() == 0 {
            return match trie_find_aux(c.field(1), path, i) {
                Some(v) => Found::Module(v, c.field(0)),
                None => Found::None,
            };
        }
        if i == 0 {
            return Found::Entry(c.field(1));
        }
        let children = tree_children(t);
        i -= 1;
        match find_child_idx(children, tree_key, path[i]) {
            Some(j) => t = &children.as_slice()[j],
            None => return Found::None,
        }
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
    match LookupCache::of(t).files_of(t) {
        Some(files) => entry_in(files, n),
        None => entry_of(find(t, n)),
    }
}

fn entry_of(found: Found<'_>) -> Obj {
    match found {
        Found::Module(v, idx) => {
            let pair = Obj::new_ctor(0, [v.clone(), idx.clone()], 0).finish();
            Obj::new_ctor(1, [pair], 0).finish()
        }
        Found::Entry(e) => e.clone(),
        Found::None => Obj::boxed(0),
    }
}

/// `ImportedConsts.find? t n`: the value for `n`, borrowed.
pub fn find_val<'a>(t: &'a Obj, n: &Name) -> Option<&'a Obj> {
    val_of(find(t, n))
}

/// The pair in `some (v, modIdx)`, a merged node's `entry?`.
fn pair_of(e: &Obj) -> Option<lean_obj::obj::Ctor<'_>> {
    e.ctor().map(|c| c.field(0).ctor().expect("a pair"))
}

fn val_of(found: Found<'_>) -> Option<&Obj> {
    match found {
        Found::Module(v, _) => Some(v),
        Found::Entry(e) => pair_of(e).map(|pair| pair.field(0)),
        Found::None => None,
    }
}

/// The index plus one, 0 where nothing was found (`mod_idx_of`).
fn mod_idx_of(found: Found<'_>) -> usize {
    let idx = match found {
        Found::Module(_, idx) => Some(idx),
        Found::Entry(e) => pair_of(e).map(|pair| pair.field(1)),
        Found::None => None,
    };
    idx.map_or(0, |idx| idx.unbox().map_or(usize::MAX, |i| i + 1))
}

/// The node that a name has in an `ImportedConsts`: one of the merged tree, or of the tree of the one module that has something below
/// that name, with the module's index (an `ImportedTree.mod` is its tree's root).
#[derive(Clone)]
struct Node {
    node: lean_obj::Shared<Obj>,
    module: Option<lean_obj::Shared<Obj>>,
}

impl Node {
    /// What's in the object `t`, an `ImportedTree`.
    fn of(t: &Obj) -> Node {
        let c = t.ctor().expect("an ImportedTree");
        let shared = |o: &Obj| lean_obj::Shared::new(o.clone());
        match c.tag() {
            // `mod modIdx tree`
            0 => Node {
                node: shared(c.field(1)),
                module: Some(shared(c.field(0))),
            },
            _ => Node {
                node: shared(t),
                module: None,
            },
        }
    }

    /// The node of `n`, whose prefix this one has: one step of [`tree_find`], or of [`trie_find_aux`].
    fn below(&self, n: &Obj) -> Option<Node> {
        let node = self.node.get();
        if self.module.is_none() {
            let children = tree_children(node);
            let j = find_child_idx(children, tree_key, n)?;
            return Some(Node::of(&children.as_slice()[j]));
        }
        let children = trie_children(node)?;
        let j = find_child_idx(children, trie_key, n)?;
        Some(Node {
            node: lean_obj::Shared::new(children.as_slice()[j].clone()),
            module: self.module.clone(),
        })
    }

    /// What a search that ends here finds.
    fn found(&self) -> Found<'_> {
        let node = self.node.get();
        match &self.module {
            Some(module) => match trie_val(node) {
                Some(v) => Found::Module(v, module.get()),
                None => Found::None,
            },
            None => Found::Entry(node.ctor().expect("an ImportedTree").field(1)),
        }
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
/// An entry has the name's node, so a name whose prefix was asked for is found from there: one step, and not one for each of its parts (proofs/NamesOfAnImport.lean).
///
/// An import whose modules' files are asked by names ([`InFiles`]) has nobody go through its tree, and has nothing memoized here.
///
/// spec 003 FR17: what an entry holds may lie in a file that the program has freed since, so a shard forgets all it had once a region was
/// freed.
pub struct LookupCache {
    /// (made when somebody asks for a name in a tree that no files stand for)
    shards: slean_base::sync::OnceLock<Box<[slean_base::sync::RwLock<CacheShard>]>>,
    /// The global cache pins the roots it was asked about.
    pins_roots: bool,
    /// What lookups in this tree go by, where that's an import's whose files are asked.
    files: Option<OfFiles>,
}

/// An import's constants, or the names that its code has besides, as the files of its modules say them by their names (spec 012 FR45): of each name just what Lean's search finds in the tree
/// that the modules' own trees make.
pub trait InFiles: Send + Sync {
    /// What the tree has for `n`.
    fn value(&self, n: &Name) -> Option<Obj>;
    /// The index that the tree has beside it.
    fn module(&self, n: &Name) -> Option<usize>;
}

/// The files that stand for a tree: for that one alone, which this holds. (Whoever puts another tree into the `ImportedConsts` leaves the cache in it.)
struct OfFiles {
    tree: lean_obj::Shared<Obj>,
    its: Box<dyn InFiles>,
}

impl OfFiles {
    /// The files that stand for the tree of `t`, an `ImportedConsts`, if these do.
    #[inline]
    fn of(&self, t: &Obj) -> Option<&dyn InFiles> {
        let tree = t.ctor().expect("an ImportedConsts").field(1);
        tree.ptr_eq(self.tree.get()).then_some(&*self.its)
    }
}

/// The files of the imports that are never freed, whose `ImportedConsts` have no cache of their own, by these's addresses.
static LEAKED: slean_base::sync::RwLock<FxHashMap<usize, &'static OfFiles>> =
    slean_base::sync::RwLock::new(FxHashMap::with_hasher(
        slean_base::hash::table::FxBuildHasher,
    ));

/// How many there are.
static LEAKED_SO_FAR: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// The ones of [`LEAKED`] for `t`, an `ImportedConsts`.
#[inline]
fn leaked(t: &Obj) -> Option<&'static OfFiles> {
    use std::sync::atomic::Ordering::Acquire;
    /// What was found for an address, when there were so many.
    type Last = (usize, u64, Option<&'static OfFiles>);
    thread_local! {
        /// An environment has three of them, and a thread works in one environment after the other. (One that's found stays so; another one's address can be one of these later.)
        static LAST: std::cell::Cell<[Last; 4]> = const { std::cell::Cell::new([(0, 0, None); 4]) };
    }
    let (at, now) = (t.addr(), LEAKED_SO_FAR.load(Acquire));
    if now == 0 {
        return None;
    }
    let mut last = LAST.get();
    let place = &mut last[(at >> 4 ^ at >> 7) % 4];
    if place.0 == at && (place.2.is_some() || place.1 == now) {
        return place.2;
    }
    let all = LEAKED
        .read()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let found = all.get(&at).copied();
    *place = (at, now, found);
    LAST.set(last);
    found
}

/// `t`, an import's merged tree, as an `ImportedConsts` whose lookups go by `its`, the files of its modules: with a cache that has them, which goes with it, or `for_good`, without one.
pub fn in_files(tree: Obj, its: Box<dyn InFiles>, for_good: bool) -> Obj {
    let of = OfFiles {
        tree: lean_obj::Shared::new(tree.clone()),
        its,
    };
    if !for_good {
        let cache = LookupCache {
            files: Some(of),
            ..LookupCache::new(false)
        };
        let cache = Obj::new_ctor(1, [LookupCache::class().wrap(cache)], 0).finish();
        return Obj::new_ctor(0, [cache, tree], 0).finish();
    }
    let t = Obj::new_ctor(0, [Obj::boxed(0), tree], 0).finish();
    t.mark_persistent();
    slean_base::mem::for_the_process(|| {
        let mut all = LEAKED
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        all.insert(t.addr(), Box::leak(Box::new(of)));
    });
    LEAKED_SO_FAR.fetch_add(1, std::sync::atomic::Ordering::Release);
    t
}

/// Results by [`LookupCache::entry_hash`].
type CacheShard = Kept<slean_base::hash::table::FxHashMap<u64, CacheEntry>>;

/// One cached lookup: the root's address (and the root itself in the global cache), the name and its node, multi-threaded.
struct CacheEntry {
    root: usize,
    _root_pin: Option<lean_obj::Shared<Obj>>,
    key: lean_obj::Shared<Name>,
    /// None where neither this name nor one that begins with it is there.
    node: Option<Node>,
    /// `findEntry?`'s `Option (α × Nat)`, once somebody has asked for it.
    val: slean_base::sync::OnceLock<lean_obj::Shared<Obj>>,
    /// Another one of the same hash.
    next: Option<Box<CacheEntry>>,
}

impl CacheEntry {
    /// The one for `n` in `root`, this or one behind it.
    fn of(&self, root: &Obj, n: &Name) -> Option<&CacheEntry> {
        use crate::containers::key::Key as _;
        let mut all = std::iter::successors(Some(self), |e| e.next.as_deref());
        all.find(|e| e.root == root.addr() && e.key.get().key_eq(n))
    }

    fn found(&self) -> Found<'_> {
        self.node.as_ref().map_or(Found::None, Node::found)
    }
}

impl lean_obj::external::ExternalValue for LookupCache {
    const ONLY_REMEMBERS: bool = true;
}

const CACHE_SHARDS: usize = 64;

impl LookupCache {
    fn new(pins_roots: bool) -> LookupCache {
        LookupCache {
            shards: Default::default(),
            pins_roots,
            files: None,
        }
    }

    /// The files that lookups in `t`, an `ImportedConsts` whose cache this is, go by.
    #[inline]
    fn files_of(&self, t: &Obj) -> Option<&dyn InFiles> {
        let its = match self.pins_roots {
            true => leaked(t),
            false => self.files.as_ref(),
        };
        its.and_then(|its| its.of(t))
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

    /// The one that lookups in `t`, an `ImportedConsts`, go through.
    fn of(t: &Obj) -> &LookupCache {
        LookupCache::of_option(t.ctor().expect("an ImportedConsts").field(0))
    }

    fn entry_hash(root: &Obj, n: &Name) -> u64 {
        hash_of(n.obj()) ^ ((root.addr() as u64) >> 4)
    }

    fn shard(&self, h: u64) -> &slean_base::sync::RwLock<CacheShard> {
        let new = || (0..CACHE_SHARDS).map(|_| Default::default()).collect();
        &self.shards.get_or_init(new)[(h as usize) % CACHE_SHARDS]
    }

    /// What `take` takes of the entry for `n` in `root`, if there's one. (A name that was asked for may be of another environment's file,
    /// which has its bytes until this is through: [`reading`].)
    fn there<R>(&self, root: &Obj, n: &Name, take: impl Fn(&CacheEntry) -> R) -> Option<R> {
        let h = Self::entry_hash(root, n);
        reading(|| {
            let shard = (self.shard(h).read()).unwrap_or_else(std::sync::PoisonError::into_inner);
            shard.current()?.get(&h)?.of(root, n).map(take)
        })
    }

    /// Stores `entry`, for the name `n` in `root`, unless a racing thread has stored the same lookup meanwhile: one entry per key.
    fn put(&self, root: &Obj, n: &Name, entry: CacheEntry) {
        let h = Self::entry_hash(root, n);
        reading(|| {
            let mut shard =
                (self.shard(h).write()).unwrap_or_else(std::sync::PoisonError::into_inner);
            let map = shard.get_or_insert_with(Default::default);
            match map.entry(h) {
                std::collections::hash_map::Entry::Vacant(place) => {
                    place.insert(entry);
                }
                std::collections::hash_map::Entry::Occupied(mut there) => {
                    let first = there.get_mut();
                    if first.of(root, n).is_none() {
                        let next = first.next.take();
                        first.next = Some(Box::new(CacheEntry { next, ..entry }));
                    }
                }
            }
        });
    }

    /// What `take` takes of the entry for `n` in `root` (`find_cached_in`): of the one that's there, or on a miss of a new one, which is stored then, like one for each of the
    /// name's prefixes that has none yet. The walk goes on from the longest prefix that has one, outside the heartbeat count.
    fn take<R>(&self, root: &Obj, n: &Name, take: impl Fn(&CacheEntry) -> R) -> R {
        if let Some(there) = self.there(root, n, &take) {
            return there;
        }
        let heartbeats = slean_rt_core::alloc::get_num_heartbeats();
        let mut left = vec![n.obj()];
        let mut at = loop {
            let of = left[left.len() - 1].ctor().map(|c| c.field(0));
            match of.filter(|prefix| prefix.ctor().is_some()) {
                None => break Some(Node::of(root.ctor().expect("an ImportedConsts").field(1))),
                Some(prefix) => {
                    match self.there(root, Name::cast_ref(prefix), |e| e.node.clone()) {
                        Some(at) => break at,
                        None => left.push(prefix),
                    }
                }
            }
        };
        // (the anonymous name's own node is the root)
        while let Some(part) = left.pop() {
            if part.ctor().is_some() {
                at = at.and_then(|at| at.below(part));
            }
            let part = Name::cast_ref(part);
            let entry = CacheEntry {
                root: root.addr(),
                _root_pin: self.pins_roots.then(|| lean_obj::Shared::new(root.clone())),
                key: lean_obj::Shared::new(part.clone()),
                node: at.clone(),
                val: Default::default(),
                next: None,
            };
            if left.is_empty() {
                let taken = take(&entry);
                self.put(root, part, entry);
                slean_rt_core::alloc::set_heartbeats(heartbeats);
                return taken;
            }
            self.put(root, part, entry);
        }
        unreachable!("the name itself is the last one")
    }

    /// `findEntry?` for `n` in `root` through the cache: the stored result (shared, multi-threaded).
    pub fn find_entry(&self, root: &Obj, n: &Name) -> Obj {
        let heartbeats = slean_rt_core::alloc::get_num_heartbeats();
        if let Some(files) = self.files_of(root) {
            let found = lean_obj::Shared::new(entry_in(files, n)).into_inner();
            slean_rt_core::alloc::set_heartbeats(heartbeats);
            return found;
        }
        let found = self.take(root, n, |e| {
            let val = e
                .val
                .get_or_init(|| lean_obj::Shared::new(entry_of(e.found())));
            val.get().clone()
        });
        slean_rt_core::alloc::set_heartbeats(heartbeats);
        found
    }

    /// The module index of [`LookupCache::find_entry`]'s result plus one, zero for `none`
    /// (`mod_idx_of`).
    pub fn find_mod_idx(&self, root: &Obj, n: &Name) -> usize {
        match self.files_of(root) {
            Some(files) => files.module(n).map_or(0, |i| i + 1),
            None => self.take(root, n, |e| mod_idx_of(e.found())),
        }
    }
}

/// The module index of `ImportedConsts.findEntry? t n` plus one, or zero when not found, through `t`'s cache (the
/// `findConstModIdxCached?` scalar).
pub fn find_mod_idx(t: &Obj, n: &Name) -> usize {
    LookupCache::of(t).find_mod_idx(t, n)
}

/// `t.findConstCached? n`: the value for `n`, through `t`'s cache.
pub fn find_cached(t: &Obj, n: &Name) -> Option<Obj> {
    let cache = LookupCache::of(t);
    match cache.files_of(t) {
        Some(files) => files.value(n),
        None => cache.take(t, n, |e| val_of(e.found()).cloned()),
    }
}

/// What a tree that `files` stand for has for `n`, as [`entry_of`] has it.
fn entry_in(files: &dyn InFiles, n: &Name) -> Obj {
    let Some((value, module)) = files.value(n).zip(files.module(n)) else {
        return Obj::boxed(0);
    };
    let pair = Obj::new_ctor(0, [value, Nat::small(module).into_obj()], 0).finish();
    Obj::new_ctor(1, [pair], 0).finish()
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
