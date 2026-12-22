//! The concurrent [`Store`], its per-thread [`Builder`]s and its immutable form
//! [`Frozen`].

use crate::chunked::Chunked;
use crate::hash::lean_string_hash;
use crate::ids::*;
use crate::mdata::{self, KVMap, SyntaxNode};
use crate::node::*;
use crate::terms::{Env, Terms, TermsMut, big_nat_hash, levels_hash_flags};
use hashbrown::HashTable;
use num_bigint::BigUint;
use slean_base::sync::{Mutex, MutexGuard};
use std::sync::atomic::{AtomicU32, Ordering};

pub(crate) const K_NAME: usize = 0;
pub(crate) const K_STR: usize = 1;
pub(crate) const K_LEVEL: usize = 2;
pub(crate) const K_LIST: usize = 3;
pub(crate) const K_EXPR: usize = 4;
pub(crate) const K_NAT: usize = 5;
pub(crate) const K_MDATA: usize = 6;
pub(crate) const K_SYNTAX: usize = 7;
pub(crate) const KINDS: usize = 8;

const SHARD_BITS: u32 = 8;
pub(crate) const SHARDS: usize = 1 << SHARD_BITS;

/// Ids reserved by a builder at a time, per kind.
const BLOCK: [u32; KINDS] = [256, 256, 64, 16, 1024, 4, 4, 4];

#[inline(always)]
pub(crate) fn shard_of(hash: u64) -> usize {
    ((hash >> 32) as usize) & (SHARDS - 1)
}

/// spec 014 FR26: a new file of `dir` that no name reaches (`O_TMPFILE`: gone with its last
/// descriptor); `None` on another system than Linux, or when the directory refuses it.
fn unnamed_file(dir: &std::path::Path) -> Option<std::fs::File> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(libc::O_TMPFILE | libc::O_CLOEXEC)
            .mode(0o600)
            .open(dir)
            .ok()
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = dir;
        None
    }
}

#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct StrEntry {
    pub(crate) ptr: *const u8,
    pub(crate) len: u32,
    pub(crate) hash: u64,
}

impl Default for StrEntry {
    fn default() -> Self {
        StrEntry {
            ptr: std::ptr::null(),
            len: 0,
            hash: 0,
        }
    }
}

impl StrEntry {
    /// The string of the entry, which owns its bytes.
    #[inline(always)]
    pub(crate) fn as_str(&self) -> &str {
        if self.ptr.is_null() {
            return "";
        }
        // SAFETY: an owned `Box<str>` of `len` bytes.
        unsafe {
            std::str::from_utf8_unchecked(std::slice::from_raw_parts(self.ptr, self.len as usize))
        }
    }

    pub(crate) fn new(s: &str) -> StrEntry {
        let b: Box<str> = s.into();
        // Cut to 32 bits, two strings would be one.
        let len = u32::try_from(b.len()).expect("a string of less than 4 GiB");
        StrEntry {
            ptr: Box::into_raw(b) as *const u8,
            len,
            hash: lean_string_hash(s),
        }
    }

    /// # Safety
    /// The entry must own its allocation and must not be used afterwards.
    pub(crate) unsafe fn free(&self) {
        if !self.ptr.is_null() {
            let s = std::ptr::slice_from_raw_parts_mut(self.ptr as *mut u8, self.len as usize);
            // SAFETY: created by `Box::<str>::into_raw` in `new`.
            drop(unsafe { Box::from_raw(s as *mut str) });
        }
    }
}

#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct ListEntry {
    pub(crate) ptr: *const LevelId,
    pub(crate) len: u32,
    pub(crate) flags: u8,
    pub(crate) hash: u64,
}

impl Default for ListEntry {
    fn default() -> Self {
        ListEntry {
            ptr: std::ptr::null(),
            len: 0,
            flags: 0,
            hash: 0,
        }
    }
}

impl ListEntry {
    /// The levels of the entry, which owns them.
    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[LevelId] {
        if self.ptr.is_null() {
            return &[];
        }
        // SAFETY: an owned `Box<[LevelId]>` of `len` entries.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len as usize) }
    }

    pub(crate) fn new(ls: &[LevelId], hash: u64, flags: u8) -> ListEntry {
        let b: Box<[LevelId]> = ls.into();
        let len = u32::try_from(b.len()).expect("a list of fewer than 2^32 levels");
        ListEntry {
            ptr: Box::into_raw(b) as *const LevelId,
            len,
            flags,
            hash,
        }
    }

    /// # Safety
    /// The entry must own its allocation and must not be used afterwards.
    pub(crate) unsafe fn free(&self) {
        if !self.ptr.is_null() {
            let s = std::ptr::slice_from_raw_parts_mut(self.ptr as *mut LevelId, self.len as usize);
            // SAFETY: created by `Box::<[LevelId]>::into_raw` in `new`.
            drop(unsafe { Box::from_raw(s) });
        }
    }
}

pub(crate) struct BoxEntry<T> {
    pub(crate) ptr: *const T,
    pub(crate) hash: u64,
}

impl<T> Clone for BoxEntry<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for BoxEntry<T> {}

impl<T> Default for BoxEntry<T> {
    fn default() -> Self {
        BoxEntry {
            ptr: std::ptr::null(),
            hash: 0,
        }
    }
}

impl<T> BoxEntry<T> {
    pub(crate) fn new(v: T, hash: u64) -> Self {
        BoxEntry {
            ptr: Box::into_raw(Box::new(v)),
            hash,
        }
    }

    #[inline(always)]
    pub(crate) fn get(&self) -> &T {
        // SAFETY: points to a leaked `Box<T>` owned by the store.
        unsafe { &*self.ptr }
    }

    /// # Safety
    /// The entry must own its allocation and must not be used afterwards.
    pub(crate) unsafe fn free(&self) {
        if !self.ptr.is_null() {
            // SAFETY: created by `Box::into_raw` in `new`.
            drop(unsafe { Box::from_raw(self.ptr as *mut T) });
        }
    }
}

/// An entry that caches its own hash.
pub(crate) trait Hashed {
    fn stored_hash(&self) -> u64;
}

impl Hashed for NameNode {
    fn stored_hash(&self) -> u64 {
        self.hash
    }
}
impl Hashed for LevelNode {
    fn stored_hash(&self) -> u64 {
        self.hash
    }
}
impl Hashed for ExprNode {
    fn stored_hash(&self) -> u64 {
        self.hash()
    }
}
impl Hashed for StrEntry {
    fn stored_hash(&self) -> u64 {
        self.hash
    }
}
impl Hashed for ListEntry {
    fn stored_hash(&self) -> u64 {
        self.hash
    }
}
impl<T> Hashed for BoxEntry<T> {
    fn stored_hash(&self) -> u64 {
        self.hash
    }
}

/// The arrays of a store, shared by [`Store`] and [`Frozen`].
pub(crate) struct Data {
    pub(crate) names: Chunked<NameNode>,
    pub(crate) strs: Chunked<StrEntry>,
    pub(crate) levels: Chunked<LevelNode>,
    pub(crate) lists: Chunked<ListEntry>,
    pub(crate) exprs: Chunked<ExprNode>,
    /// The cold fields of the expressions interned one by one (spec 014 DEC-20), beside their
    /// nodes, frozen and thawed as they are.
    pub(crate) colds: Chunked<Cold>,
    /// The cold fields of the bulk load's expressions, by id, until the store is frozen.
    pub(crate) bulk_colds: slean_base::sync::RwLock<hashbrown::HashMap<u32, Cold>>,
    /// Whether a bulk load keeps binders' names and infos ([`Store::bulk_exprs`]): without them
    /// no cold field is a binder's, which [`Data::freeze_colds`] then knows without reading the
    /// nodes.
    pub(crate) bulk_binders: std::sync::atomic::AtomicBool,
    /// The cold fields of the bulk load's (or a pack's) expressions once frozen, by rank: kept
    /// through thaws, beside the cold fields of what is interned after.
    pub(crate) cold_table: Option<crate::cold::ColdTable>,
    pub(crate) nats: Chunked<BoxEntry<BigUint>>,
    pub(crate) mdatas: Chunked<BoxEntry<KVMap>>,
    pub(crate) syntaxes: Chunked<BoxEntry<SyntaxNode>>,
    /// Ids reserved so far, per kind.
    pub(crate) next: [AtomicU32; KINDS],
    /// Bulk loading: the expressions below this are written (`Store::bulk_publish_exprs`).
    pub(crate) bulk_written: AtomicU32,
    /// Bulk loading: the expressions below this are built (`Store::bulk_build_exprs`).
    pub(crate) bulk_built: AtomicU32,
    /// Bulk loading: the leaves built so far (the deferred index's entries, found as the
    /// builders pass rather than by a walk of every expression).
    pub(crate) bulk_leaves: slean_base::sync::Mutex<Vec<u32>>,
    /// spec 014 FR26: the expressions from this id on are kept in a file
    /// ([`Store::reserve_exprs_backing_from`]; `u32::MAX`: none), and the deferred index of the
    /// leaves ([`Store::freeze_deferring_expr_index`]) leaves theirs out: an overlay's equal leaf
    /// gets an id of its own, as its compound terms do (spec 014 DEC-15), and building the index
    /// reads no page of the file.
    pub(crate) file_from: AtomicU32,
    /// spec 014 FR26: the bulk load's ids from `file_from` below these are written and built
    /// (the others' are `bulk_written` and `bulk_built`): the two parts are written and built
    /// side by side, a chunk's part in the file once the held chunks up to it are built.
    pub(crate) bulk_written_file: AtomicU32,
    pub(crate) bulk_built_file: AtomicU32,
}

// SAFETY: the raw pointers in the entries point to heap objects owned by the store;
// they are only freed when the store is dropped.
unsafe impl Send for Data {}
unsafe impl Sync for Data {}

impl Data {
    fn new() -> Data {
        Data {
            names: Chunked::new(),
            strs: Chunked::new(),
            levels: Chunked::new(),
            lists: Chunked::new(),
            exprs: Chunked::new(),
            colds: Chunked::new(),
            bulk_colds: Default::default(),
            bulk_binders: std::sync::atomic::AtomicBool::new(true),
            cold_table: None,
            nats: Chunked::new(),
            mdatas: Chunked::new(),
            syntaxes: Chunked::new(),
            next: Default::default(),
            bulk_written: AtomicU32::new(0),
            bulk_built: AtomicU32::new(0),
            bulk_leaves: Default::default(),
            file_from: AtomicU32::new(u32::MAX),
            bulk_written_file: AtomicU32::new(0),
            bulk_built_file: AtomicU32::new(0),
        }
    }

    pub(crate) fn len(&self, kind: usize) -> u32 {
        self.next[kind].load(Ordering::Acquire)
    }

    /// The cold fields of expression `e` (none for a kind without them, and for a binder of the
    /// bulk load, which keeps no binder name or info).
    #[inline]
    pub(crate) fn cold(&self, e: u32) -> Cold {
        // An interned expression's (no expression with cold fields has them all zero: a binder
        // whose name is anonymous and info the default is the one exception, read again below).
        if let Some(&c) = self.colds.try_get(e)
            && c != Cold::default()
        {
            return c;
        }
        self.bulk_cold(e)
    }

    /// [`Data::cold`] of an expression of the bulk load (or of a pack), out of line: a view of a
    /// term reads cold fields at every binder, and stays small enough to be inlined.
    #[inline(never)]
    fn bulk_cold(&self, e: u32) -> Cold {
        match &self.cold_table {
            Some(t)
                if !t.binders
                    && matches!(self.exprs.get(e).kind(), ExprKind::Lam | ExprKind::Pi) =>
            {
                Cold::default()
            }
            Some(t) => t.get(e),
            None => self
                .bulk_colds
                .read()
                .unwrap_or_else(|p| p.into_inner())
                .get(&e)
                .copied()
                .unwrap_or_default(),
        }
    }

    /// Moves the bulk load's cold fields into a table by rank (ids below `n`), as a frozen store
    /// keeps them. The cold fields of interned expressions stay beside their nodes: a store frozen
    /// and thawed again and again (one declaration at a time) never walks them.
    fn freeze_colds(&mut self, n: u32) {
        let bulk = std::mem::take(&mut *self.bulk_colds.write().unwrap_or_else(|p| p.into_inner()));
        if bulk.is_empty() {
            return;
        }
        let mut all: Vec<(u32, Cold)> = bulk.into_iter().collect();
        let mut had_binders = false;
        if let Some(t) = self.cold_table.take() {
            had_binders = t.binders;
            all.extend(t.iter());
        }
        all.sort_unstable_by_key(|&(id, _)| id);
        let exprs = &self.exprs;
        // Reading every cold field's node faulted back in the pages a file holds of them (spec
        // 014 FR26: 0.7 GB of the arena Mathlib export's file, the peak of its read at -j 4).
        let binders = (had_binders || self.bulk_binders.load(Ordering::Relaxed))
            && all
                .iter()
                .any(|&(id, _)| matches!(exprs.get(id).kind(), ExprKind::Lam | ExprKind::Pi));
        self.cold_table = Some(crate::cold::ColdTable::from_sorted(n, binders, all));
    }
}

impl Drop for Data {
    fn drop(&mut self) {
        // SAFETY (every `free` below): the store owns every entry and nothing can use them any
        // more.
        let n = self.len(K_STR);
        self.strs.for_each_slot(n, |_, e| unsafe { e.free() });
        let n = self.len(K_LIST);
        // SAFETY: as above.
        self.lists.for_each_slot(n, |_, e| unsafe { e.free() });
        let n = self.len(K_NAT);
        // SAFETY: as above.
        self.nats.for_each_slot(n, |_, e| unsafe { e.free() });
        let n = self.len(K_MDATA);
        // SAFETY: as above.
        self.mdatas.for_each_slot(n, |_, e| unsafe { e.free() });
        let n = self.len(K_SYNTAX);
        // SAFETY: as above.
        self.syntaxes.for_each_slot(n, |_, e| unsafe { e.free() });
    }
}

impl Terms for Data {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        self.exprs.get(e.0)
    }
    #[inline]
    fn cold(&self, e: ExprId) -> Cold {
        Data::cold(self, e.0)
    }
    #[inline(always)]
    fn level(&self, l: LevelId) -> &LevelNode {
        self.levels.get(l.0)
    }
    #[inline(always)]
    fn name(&self, n: NameId) -> &NameNode {
        self.names.get(n.0)
    }
    #[inline(always)]
    fn str(&self, s: StrId) -> &str {
        self.strs.get(s.0).as_str()
    }
    #[inline(always)]
    fn levels(&self, ls: LevelsId) -> &[LevelId] {
        self.lists.get(ls.0).as_slice()
    }
    #[inline(always)]
    fn nat(&self, n: NatId) -> &BigUint {
        self.nats.get(n.0).get()
    }
    #[inline(always)]
    fn mdata(&self, m: MDataId) -> &KVMap {
        self.mdatas.get(m.0).get()
    }
    #[inline(always)]
    fn syntax(&self, s: SyntaxId) -> &SyntaxNode {
        self.syntaxes.get(s.0).get()
    }
    #[inline(always)]
    fn str_hash(&self, s: StrId) -> u64 {
        self.strs.get(s.0).hash
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        let e = self.lists.get(ls.0);
        (e.hash, e.flags)
    }
    #[inline(always)]
    fn nat_hash(&self, n: NatId) -> u64 {
        self.nats.get(n.0).hash
    }
    #[inline(always)]
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.mdatas.get(m.0).hash
    }
    #[inline(always)]
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        self.syntaxes.get(s.0).hash
    }
}

/// A shard of a hash index, on its own cache line: its table, which a mutable store's
/// interning reads and writes under the shard's lock ([`Shard::lock`]), and which a frozen
/// store's lookups read without it ([`Shard::frozen`]). Both states keep the same shards, so
/// that freezing and thawing a store move its index rather than rebuild it (spec 014 FR15: a
/// file's elaboration thaws and freezes its store around each of its kernel checks, 347 for
/// `Lean.Data.JsonRpc`, and rebuilding the 2,048 shards of the eight kinds cost 64 K
/// instructions a check).
#[repr(align(64))]
pub(crate) struct Shard {
    lock: Mutex<()>,
    table: std::cell::UnsafeCell<HashTable<u32>>,
}

// SAFETY: a shard's table is written only through `Shard::lock`, with the lock held, and only
// by a mutable `Store`; it is read without the lock only through `Shard::frozen`, which only a
// `Frozen` store calls, and nothing writes a frozen store's shards. `Store::freeze` and
// `Frozen::thaw` take the store by value, so a store's shards are never read as a frozen
// store's while a mutable store's borrow could still write them, nor the other way round.
unsafe impl Sync for Shard {}

/// A shard's table, its lock held ([`Shard::lock`]).
pub(crate) struct ShardGuard<'a> {
    _lock: MutexGuard<'a, ()>,
    table: &'a mut HashTable<u32>,
}

impl std::ops::Deref for ShardGuard<'_> {
    type Target = HashTable<u32>;
    fn deref(&self) -> &HashTable<u32> {
        self.table
    }
}

impl std::ops::DerefMut for ShardGuard<'_> {
    fn deref_mut(&mut self) -> &mut HashTable<u32> {
        self.table
    }
}

impl Shard {
    fn new() -> Shard {
        Shard {
            lock: Mutex::new(()),
            table: std::cell::UnsafeCell::new(HashTable::new()),
        }
    }

    /// The table, for a mutable store's interning.
    pub(crate) fn lock(&self) -> ShardGuard<'_> {
        let lock = self.lock.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: the guard holds the lock for as long as the reference lives, and every other
        // reference to a mutable store's table is made under the lock (see `impl Sync for
        // Shard`).
        let table = unsafe { &mut *self.table.get() };
        ShardGuard { _lock: lock, table }
    }

    /// The table, for a frozen store's lookups.
    #[inline(always)]
    pub(crate) fn frozen(&self) -> &HashTable<u32> {
        // SAFETY: only a frozen store calls this, and nothing writes a frozen store's shards
        // (see `impl Sync for Shard`).
        unsafe { &*self.table.get() }
    }
}

fn new_shards() -> Box<[Shard]> {
    (0..SHARDS).map(|_| Shard::new()).collect()
}

/// A concurrent, append-only store of interned names, levels and expressions.
///
/// All interning goes through [`Builder`]s (one per thread, see [`Store::builder`]);
/// reads go through the [`Terms`] trait and never take a lock. Ids are stable for the
/// life of the store. When no more objects will be added, [`Store::freeze`] turns the
/// store into a [`Frozen`] one whose lookups take no locks, the base of per-worker
/// [`crate::Local`] overlays.
pub struct Store {
    pub(crate) data: Data,
    pub(crate) index: [Box<[Shard]>; KINDS],
    /// [`Frozen::memo`], kept while the store is thawed: its ids stay what they were.
    pub(crate) memo: slean_base::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>,
}

impl Default for Store {
    fn default() -> Self {
        Store::new()
    }
}

impl Store {
    /// A store holding only `Name.anonymous`, `Level.zero`, the empty string and the
    /// empty level list.
    pub fn new() -> Store {
        let store = Store {
            data: Data::new(),
            index: std::array::from_fn(|_| new_shards()),
            memo: slean_base::sync::OnceLock::new(),
        };
        let d = &store.data;
        d.names.write(0, NameNode::ANONYMOUS);
        d.strs.write(0, StrEntry::new(""));
        d.levels.write(0, LevelNode::ZERO);
        let (h, f) = levels_hash_flags(d, &[]);
        d.lists.write(0, ListEntry::new(&[], h, f));
        for k in [K_NAME, K_STR, K_LEVEL, K_LIST] {
            d.next[k].store(1, Ordering::Release);
        }
        let ins = |kind: usize, hash: u64| {
            store.index[kind][shard_of(hash)]
                .lock()
                .insert_unique(hash, 0, |_| hash);
        };
        ins(K_NAME, d.names.get(0).hash);
        ins(K_STR, d.strs.get(0).hash);
        ins(K_LEVEL, d.levels.get(0).hash);
        ins(K_LIST, h);
        store
    }

    /// Reserves one contiguous block for the expressions with ids below `n`, so that the
    /// frozen store's [`crate::Frozen::expr_table`] can index them directly. Call it
    /// before creating expressions. `n` may over-estimate: the block's untouched pages
    /// cost no memory. Ids at or above it, and expressions created before the call, go to
    /// the usual chunks (and `expr_table` then falls back to the per-chunk table).
    pub fn reserve_exprs(&self, n: u32) {
        self.data.exprs.reserve_contiguous(n.min(LOCAL_BIT));
    }

    /// spec 014 FR26: [`Store::reserve_exprs`] for `n` expressions, those from `from` to go to a
    /// file of `dir` that no name reaches (gone with the store) once built
    /// ([`Store::move_exprs_to_file`]), so that [`Frozen::evict_exprs`] can drop them from memory
    /// once read. False if no file takes them (another system than Linux, a directory that
    /// refuses the file): the block is then the usual one.
    pub fn reserve_exprs_backing_from(&self, n: u32, from: u32, dir: &std::path::Path) -> bool {
        let n = n.min(LOCAL_BIT);
        self.data.exprs.reserve_contiguous(n);
        self.data.file_from.store(from, Ordering::Relaxed);
        self.data.bulk_written_file.store(from, Ordering::Relaxed);
        self.data.bulk_built_file.store(from, Ordering::Relaxed);
        match unnamed_file(dir) {
            Some(file) => self.data.exprs.attach_file(from, n, file),
            None => false,
        }
    }

    /// spec 014 FR26: renumbers the bulk load's expressions `0..n` (all built, none indexed yet,
    /// all in the block [`Store::reserve_exprs`] reserved) by `new_id`, which numbers `held` of
    /// them first (`0..held`) and the others after them (`held..n`), and gives the latter to a
    /// file of `dir` that no name reaches (gone with the store), whose pages
    /// [`Frozen::evict_exprs`] drops from memory: the terms an expression holds, its cold fields
    /// and the leaves the deferred index takes ([`Store::freeze_deferring_expr_index`], not those
    /// in the file) follow. The old block's pages are freed as the renumbering passes them, and
    /// the file's as it takes them. False, the store as it was, if no file takes them (another
    /// system than Linux, a directory that refuses the file).
    pub fn split_exprs_to_file(
        &mut self,
        n: u32,
        held: u32,
        new_id: &(impl Fn(u32) -> u32 + Sync),
        dir: &std::path::Path,
        threads: usize,
    ) -> bool {
        let d = &mut self.data;
        if held > n || d.exprs.contiguous(n).is_none() {
            return false;
        }
        let Some(file) = unnamed_file(dir) else {
            return false;
        };
        let fresh = Chunked::new();
        fresh.reserve_contiguous(n);
        if fresh.contiguous(n).is_none() || !fresh.attach_file(held, n, file) {
            return false;
        }
        let old = std::mem::replace(&mut d.exprs, fresh);
        let colds = std::mem::take(d.bulk_colds.get_mut().unwrap_or_else(|p| p.into_inner()));
        // Without binder names no binder has cold fields (spec 014 DEC-20).
        let binders = d.bulk_binders.load(Ordering::Relaxed);
        let Some(olds) = old.as_slice(n) else {
            d.exprs = old;
            return false;
        };
        let (fresh, old, colds) = (&d.exprs, &old, &colds);
        // The ranges of old ids the threads take in turn, each renumbered in order: the old
        // block's pages a range covers leave memory once it is done.
        const RANGE: u32 = 1 << 18;
        let next = std::sync::atomic::AtomicU32::new(0);
        let renumbered: Vec<(u32, Cold)> = slean_base::sync::scope(|sc| {
            let parts: Vec<_> = (0..threads.max(1))
                .map(|_| {
                    let next = &next;
                    sc.spawn(move || {
                        let mut out = Vec::new();
                        loop {
                            let lo = next.fetch_add(RANGE, Ordering::Relaxed);
                            if lo >= n {
                                break out;
                            }
                            let hi = lo.saturating_add(RANGE).min(n);
                            // A range's held expressions take consecutive ids, and so do its
                            // others: each part written as one run.
                            let (mut keep, mut cold) = (Vec::new(), Vec::new());
                            let (mut keep_at, mut cold_at) = (u32::MAX, u32::MAX);
                            for (i, node) in (lo..hi).zip(&olds[lo as usize..hi as usize]) {
                                let j = new_id(i);
                                let kind = node.kind();
                                if node.has_cold()
                                    && (binders || !matches!(kind, ExprKind::Lam | ExprKind::Pi))
                                    && let Some(&c) = colds.get(&i)
                                {
                                    out.push((j, c.renumbered(kind, new_id)));
                                }
                                let (run, at) = if j < held {
                                    (&mut keep, &mut keep_at)
                                } else {
                                    (&mut cold, &mut cold_at)
                                };
                                if run.is_empty() {
                                    *at = j;
                                }
                                run.push(node.renumbered(new_id));
                            }
                            if !keep.is_empty() {
                                fresh.write_run(keep_at, keep.into_iter());
                            }
                            if !cold.is_empty() {
                                fresh.write_run(cold_at, cold.into_iter());
                            }
                            old.discard(lo..hi);
                        }
                    })
                })
                .collect();
            parts
                .into_iter()
                .flat_map(|p| p.join().expect("a renumbering thread"))
                .collect()
        });
        if fresh.move_to_file(u32::MAX) {
            fresh.evict(held..n);
        }
        *d.bulk_colds.get_mut().unwrap_or_else(|p| p.into_inner()) =
            renumbered.into_iter().collect();
        let leaves = d.bulk_leaves.get_mut().unwrap_or_else(|p| p.into_inner());
        for id in leaves.iter_mut() {
            *id = new_id(*id);
        }
        leaves.retain(|&id| id < held);
        d.file_from.store(held, Ordering::Relaxed);
        d.bulk_written_file.store(n, Ordering::Release);
        d.bulk_built_file.store(n, Ordering::Release);
        true
    }

    /// spec 014 FR26: drops from memory the expressions of `range` the file holds
    /// ([`Store::move_exprs_to_file`]), whole pages of them: reading one later reads it again
    /// from the file.
    pub fn evict_exprs(&self, range: std::ops::Range<u32>) {
        self.data.exprs.evict(range);
    }

    /// spec 014 FR26: hands the file ([`Store::reserve_exprs_backing_from`]) the whole pages of
    /// expressions below `upto` (`u32::MAX`: all it takes) it does not hold yet: every one of
    /// them built, nothing writes them any more. Their memory is freed, and a read of one finds
    /// it in the file. False if the system refused: they stay in memory.
    pub fn move_exprs_to_file(&self, upto: u32) -> bool {
        self.data.exprs.move_to_file(upto)
    }

    /// Makes room in the index for about `names` names, `strs` strings and `exprs` expressions,
    /// spread over the shards, so that interning that many grows no table (an export's reader
    /// knows roughly how many from its size, a package merge from its module packs' rows).
    pub fn reserve_index(&self, names: usize, strs: usize, exprs: usize) {
        let d = &self.data;
        for shard in self.index[K_EXPR].iter() {
            shard
                .lock()
                .reserve(exprs / SHARDS + 1, |&id| d.exprs.get(id).hash());
        }
        for shard in self.index[K_NAME].iter() {
            shard
                .lock()
                .reserve(names / SHARDS + 1, |&id| d.names.get(id).hash);
        }
        for shard in self.index[K_STR].iter() {
            shard
                .lock()
                .reserve(strs / SHARDS + 1, |&id| d.strs.get(id).hash);
        }
    }

    /// A handle for interning from the current thread.
    pub fn builder(&self) -> Builder<'_> {
        Builder {
            store: self,
            blocks: Default::default(),
        }
    }

    /// The number of expression ids reserved so far (an upper bound on the ids in use;
    /// some slots below it may be unused).
    pub fn expr_capacity(&self) -> u32 {
        self.data.len(K_EXPR)
    }

    /// Makes the store immutable: lookups no longer take locks.
    pub fn freeze(self) -> Frozen {
        let Store {
            mut data,
            index,
            memo,
        } = self;
        // A builder reserves ids in blocks, so ids below a count may never have been written,
        // and a block's unused tail can reach chunks no write allocated. A frozen store
        // reads every id below its counts (spec 014 FR8): those chunks are allocated zeroed
        // here, and their entries read as unused slots (holes).
        data.names.allocate_chunks_below(data.len(K_NAME));
        data.strs.allocate_chunks_below(data.len(K_STR));
        data.levels.allocate_chunks_below(data.len(K_LEVEL));
        data.lists.allocate_chunks_below(data.len(K_LIST));
        data.exprs.allocate_chunks_below(data.len(K_EXPR));
        data.nats.allocate_chunks_below(data.len(K_NAT));
        data.mdatas.allocate_chunks_below(data.len(K_MDATA));
        data.syntaxes.allocate_chunks_below(data.len(K_SYNTAX));
        data.freeze_colds(data.len(K_EXPR));
        Frozen {
            data,
            index,
            deferred_exprs: None,
            memo,
        }
    }

    /// spec 017 DEC-9: this store (every name, level, string, level list, big natural, metadata
    /// map and syntax node of a pack, interned in id order, and no expression) frozen with the
    /// expressions `0..n` of the rows `backing[exprs]` (a pack's EXPR section: 16-byte rows and
    /// their cold table, [`crate::rows`], or the 24-byte rows of packs written before them,
    /// [`crate::rows_v2`]), each built from its row's fields once its children are (rows refer to
    /// earlier rows only: a row that does not, or of a kind no expression has, is refused; a
    /// row's cached data is the build's, not the row's), and every id they hold checked by
    /// [`Frozen::validate`] before the store is handed out (spec 003 FR14); their leaves are
    /// indexed when a lookup first needs it ([`Store::freeze_deferring_expr_index`]).
    pub fn freeze_over_expr_rows(
        self,
        backing: crate::mapped::Backing,
        exprs: std::ops::Range<usize>,
        n: u32,
        threads: usize,
    ) -> Result<Frozen, String> {
        use crate::rows_v2::{ROW_V2, row_view};
        let err = |m: &str| format!("expression rows: {m}");
        if self.data.len(K_EXPR) != 0 {
            return Err(err("the store holds expressions already"));
        }
        let rows: &[u8] = {
            let b: &[u8] = (*backing).as_ref();
            b.get(exprs)
                .ok_or_else(|| err("past the end of the bytes"))?
        };
        if n > LOCAL_BIT {
            return Err(err("too many expressions"));
        }
        // spec 017 DEC-11: the 16-byte rows and their cold table, or the 24-byte rows of packs
        // written before them, told apart by their length.
        let section = if rows.len() == n as usize * ROW_V2 {
            None
        } else {
            Some(crate::rows::ExprSection::parse(rows, n)?)
        };
        let row = |i: usize| -> &[u8] {
            match section {
                None => &rows[i * ROW_V2..(i + 1) * ROW_V2],
                Some(_) => &rows[i * crate::rows::ROW..(i + 1) * crate::rows::ROW],
            }
        };
        self.reserve_exprs(n);
        let mut colds = Vec::new();
        {
            let env = Env(&self.data);
            for i in 0..n as usize {
                if row(i).iter().all(|&x| x == 0) {
                    continue;
                }
                let v = match &section {
                    None => row_view(row(i).try_into().expect("a row")),
                    Some(s) => s.view(i as u32),
                }
                .ok_or_else(|| err(&format!("expression {i}: a row no expression has")))?;
                let later = |e: ExprId| e.0 as usize >= i;
                let bad = match v {
                    ExprView::App(f, a) => later(f) || later(a),
                    ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => later(t) || later(b),
                    ExprView::Let(_, t, x, b, _) => later(t) || later(x) || later(b),
                    ExprView::MData(_, x) | ExprView::Proj(_, _, x) => later(x),
                    _ => false,
                };
                if bad {
                    return Err(err(&format!(
                        "expression {i} refers to a missing object (a later row)"
                    )));
                }
                let (node, cold) = ExprNode::build(v, &env);
                self.data.exprs.write(i as u32, node);
                if node.has_cold() && cold != Cold::default() {
                    colds.push((i as u32, cold));
                }
            }
        }
        self.data.next[K_EXPR].store(n, Ordering::Release);
        let mut f = self.freeze_deferring_expr_index(n, threads);
        let binders = colds
            .iter()
            .any(|&(id, _)| matches!(f.data.exprs.get(id).kind(), ExprKind::Lam | ExprKind::Pi));
        f.data.cold_table = Some(crate::cold::ColdTable::from_sorted(n, binders, colds));
        f.validate()?;
        Ok(f)
    }

    /// [`Store::freeze`] for a store whose expressions `0..n` were published unindexed
    /// ([`Store::bulk_publish_exprs_unindexed`]): the leaves among them are indexed on
    /// `threads` threads when a lookup first needs it, or ahead of that by
    /// [`Frozen::build_deferred_index`], and their compound terms never are: an overlay gives
    /// its compound terms their own ids even where the store has the same term, so code that
    /// may hold both compares terms structurally where Lean does (spec 014 DEC-15).
    pub fn freeze_deferring_expr_index(self, n: u32, threads: usize) -> Frozen {
        // The bulk load's builders found the leaves when they built every expression.
        let built = self.bulk_built_all() == n;
        let mut ids = std::mem::take(
            &mut *self
                .data
                .bulk_leaves
                .lock()
                .unwrap_or_else(|p| p.into_inner()),
        );
        // In id order, as a walk would find them, whatever order the builders ran in: of two
        // equal leaves (an invalid export's) the index then always finds the first.
        ids.sort_unstable();
        let mut f = self.freeze();
        f.deferred_exprs = Some(DeferredIndex {
            n,
            threads: threads.max(1),
            leaf_ids: built.then_some(ids),
            leaves: slean_base::sync::OnceLock::new(),
        });
        f
    }

    #[inline]
    fn intern<T: Copy + Hashed>(
        &self,
        kind: usize,
        table: &Chunked<T>,
        block: &mut Block,
        hash: u64,
        eq: impl Fn(&T) -> bool,
        make: impl FnOnce() -> T,
    ) -> u32 {
        let mut t = self.index[kind][shard_of(hash)].lock();
        if let Some(&id) = t.find(hash, |&id| eq(table.get(id))) {
            return id;
        }
        let id = block.alloc(&self.data.next[kind], BLOCK[kind]);
        table.write(id, make());
        t.insert_unique(hash, id, |&id| table.get(id).stored_hash());
        id
    }
}

impl Terms for Store {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        self.data.expr(e)
    }
    #[inline]
    fn cold(&self, e: ExprId) -> Cold {
        self.data.cold(e.0)
    }
    #[inline(always)]
    fn level(&self, l: LevelId) -> &LevelNode {
        self.data.level(l)
    }
    #[inline(always)]
    fn name(&self, n: NameId) -> &NameNode {
        self.data.name(n)
    }
    #[inline(always)]
    fn str(&self, s: StrId) -> &str {
        self.data.str(s)
    }
    #[inline(always)]
    fn levels(&self, ls: LevelsId) -> &[LevelId] {
        self.data.levels(ls)
    }
    #[inline(always)]
    fn nat(&self, n: NatId) -> &BigUint {
        self.data.nat(n)
    }
    #[inline(always)]
    fn mdata(&self, m: MDataId) -> &KVMap {
        self.data.mdata(m)
    }
    #[inline(always)]
    fn syntax(&self, s: SyntaxId) -> &SyntaxNode {
        self.data.syntax(s)
    }
    #[inline(always)]
    fn str_hash(&self, s: StrId) -> u64 {
        self.data.str_hash(s)
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.data.levels_info(ls)
    }
    #[inline(always)]
    fn nat_hash(&self, n: NatId) -> u64 {
        self.data.nat_hash(n)
    }
    #[inline(always)]
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.data.mdata_hash(m)
    }
    #[inline(always)]
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        self.data.syntax_hash(s)
    }
}

#[derive(Default, Clone, Copy)]
struct Block {
    next: u32,
    end: u32,
}

impl Block {
    #[inline(always)]
    fn alloc(&mut self, counter: &AtomicU32, size: u32) -> u32 {
        if self.next == self.end {
            let start = counter.fetch_add(size, Ordering::AcqRel);
            assert!(
                u64::from(start) + u64::from(size) < u64::from(LOCAL_BIT),
                "slean-term store is full"
            );
            self.next = start;
            self.end = start + size;
        }
        let id = self.next;
        self.next += 1;
        id
    }
}

/// A per-thread interning handle on a [`Store`]. Cheap to create; holds a few blocks
/// of reserved ids.
pub struct Builder<'s> {
    store: &'s Store,
    blocks: [Block; KINDS],
}

impl<'s> Builder<'s> {
    /// The store this builder interns into.
    pub fn store(&self) -> &'s Store {
        self.store
    }

    /// Gives back the ids this builder reserved and did not use, for each kind whose last
    /// reservation is still the store's latest (no builder reserved after it): a builder made for a
    /// few terms otherwise leaves a block of holes (up to 1,023 expressions, 255 names, …) that the
    /// frozen store keeps zeroed slots for (spec 014 FR15: the `addDecl` bridge makes one per
    /// check of its thread's store).
    ///
    /// Only ids never handed out go back: a block hands its ids out in order and interning writes
    /// only the ids it hands out, so the block's unused tail was never written and no index holds
    /// one; a later reservation of this builder takes a new block. A kind another builder
    /// reserved after keeps its hole. Call it only where no reader walks the ids below the counts
    /// while builders intern (not during a bulk load, which publishes `next` itself): a store
    /// thawed by its single owner, as the bridge's.
    pub fn give_back(&mut self) {
        for (k, b) in self.blocks.iter_mut().enumerate() {
            if b.next < b.end
                && self.store.data.next[k]
                    .compare_exchange(b.end, b.next, Ordering::AcqRel, Ordering::Acquire)
                    .is_ok()
            {
                b.end = b.next;
            }
        }
    }
}

impl Terms for Builder<'_> {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        self.store.data.expr(e)
    }
    #[inline]
    fn cold(&self, e: ExprId) -> Cold {
        self.store.data.cold(e.0)
    }
    #[inline(always)]
    fn level(&self, l: LevelId) -> &LevelNode {
        self.store.data.level(l)
    }
    #[inline(always)]
    fn name(&self, n: NameId) -> &NameNode {
        self.store.data.name(n)
    }
    #[inline(always)]
    fn str(&self, s: StrId) -> &str {
        self.store.data.str(s)
    }
    #[inline(always)]
    fn levels(&self, ls: LevelsId) -> &[LevelId] {
        self.store.data.levels(ls)
    }
    #[inline(always)]
    fn nat(&self, n: NatId) -> &BigUint {
        self.store.data.nat(n)
    }
    #[inline(always)]
    fn mdata(&self, m: MDataId) -> &KVMap {
        self.store.data.mdata(m)
    }
    #[inline(always)]
    fn syntax(&self, s: SyntaxId) -> &SyntaxNode {
        self.store.data.syntax(s)
    }
    #[inline(always)]
    fn str_hash(&self, s: StrId) -> u64 {
        self.store.data.str_hash(s)
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.store.data.levels_info(ls)
    }
    #[inline(always)]
    fn nat_hash(&self, n: NatId) -> u64 {
        self.store.data.nat_hash(n)
    }
    #[inline(always)]
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.store.data.mdata_hash(m)
    }
    #[inline(always)]
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        self.store.data.syntax_hash(s)
    }
}

impl TermsMut for Builder<'_> {
    fn intern_str(&mut self, s: &str) -> StrId {
        let hash = lean_string_hash(s);
        let d = &self.store.data;
        StrId(self.store.intern(
            K_STR,
            &d.strs,
            &mut self.blocks[K_STR],
            hash,
            |e| e.as_str() == s,
            || StrEntry::new(s),
        ))
    }

    fn intern_name(&mut self, v: NameView) -> NameId {
        let d = &self.store.data;
        if v == NameView::Anonymous {
            return NameId::ANONYMOUS;
        }
        let node = NameNode::build(v, |p| d.name(p).hash, |s| d.str_hash(s));
        NameId(self.store.intern(
            K_NAME,
            &d.names,
            &mut self.blocks[K_NAME],
            node.hash,
            |e| e.same(&node),
            || node,
        ))
    }

    fn intern_level(&mut self, v: LevelView) -> LevelId {
        let d = &self.store.data;
        let node = LevelNode::build(
            v,
            |l| {
                let n = d.level(l);
                (n.hash, n.flags)
            },
            |n| d.name(n).hash,
        );
        LevelId(self.store.intern(
            K_LEVEL,
            &d.levels,
            &mut self.blocks[K_LEVEL],
            node.hash,
            |e| e.same(&node),
            || node,
        ))
    }

    fn intern_levels(&mut self, ls: &[LevelId]) -> LevelsId {
        let d = &self.store.data;
        let (hash, flags) = levels_hash_flags(d, ls);
        LevelsId(self.store.intern(
            K_LIST,
            &d.lists,
            &mut self.blocks[K_LIST],
            hash,
            |e| e.as_slice() == ls,
            || ListEntry::new(ls, hash, flags),
        ))
    }

    fn intern_expr(&mut self, v: ExprView) -> ExprId {
        let d = &self.store.data;
        let (node, cold) = ExprNode::build(v, &Env(d));
        let hash = node.hash_cold(|| cold);
        let mut t = self.store.index[K_EXPR][shard_of(hash)].lock();
        if let Some(&id) = t.find(hash, |&id| d.exprs.get(id).same(|| d.cold(id), &node, cold)) {
            return ExprId(id);
        }
        let id = self.blocks[K_EXPR].alloc(&d.next[K_EXPR], BLOCK[K_EXPR]);
        d.exprs.write(id, node);
        if node.has_cold() {
            d.colds.write(id, cold);
        }
        t.insert_unique(hash, id, |&id| d.exprs.get(id).hash_cold(|| d.cold(id)));
        ExprId(id)
    }

    fn intern_big_nat(&mut self, n: BigUint) -> NatId {
        let d = &self.store.data;
        let hash = big_nat_hash(&n);
        let mut owned = Some(n);
        let probe = owned.as_ref().expect("value").clone();
        NatId(self.store.intern(
            K_NAT,
            &d.nats,
            &mut self.blocks[K_NAT],
            hash,
            |e| *e.get() == probe,
            || BoxEntry::new(owned.take().expect("value"), hash),
        ))
    }

    fn intern_mdata(&mut self, m: KVMap) -> MDataId {
        let d = &self.store.data;
        let hash = mdata::kvmap_hash(&m, &Env(d));
        let probe = m.clone();
        MDataId(self.store.intern(
            K_MDATA,
            &d.mdatas,
            &mut self.blocks[K_MDATA],
            hash,
            |e| *e.get() == probe,
            || BoxEntry::new(m, hash),
        ))
    }

    fn intern_syntax(&mut self, s: SyntaxNode) -> SyntaxId {
        let d = &self.store.data;
        let hash = mdata::syntax_hash(&s, &Env(d));
        let probe = s.clone();
        SyntaxId(self.store.intern(
            K_SYNTAX,
            &d.syntaxes,
            &mut self.blocks[K_SYNTAX],
            hash,
            |e| *e.get() == probe,
            || BoxEntry::new(s, hash),
        ))
    }
}

/// An immutable store: every read and lookup is lock-free, and the store can be shared
/// by any number of threads, each with its own [`crate::Local`] overlay.
pub struct Frozen {
    pub(crate) data: Data,
    pub(crate) index: FrozenIndex,
    /// The expression index, when it is built after the store is frozen
    /// ([`Store::freeze_deferring_expr_index`]).
    pub(crate) deferred_exprs: Option<DeferredIndex>,
    /// [`Frozen::memo`].
    pub(crate) memo: slean_base::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>,
}

/// An expression index built on first use, or ahead of it by [`Frozen::build_deferred_index`].
pub(crate) struct DeferredIndex {
    /// The expressions `0..n` are the store's.
    pub(crate) n: u32,
    pub(crate) threads: usize,
    /// The leaves among them, when the bulk load's builders listed them.
    pub(crate) leaf_ids: Option<Vec<u32>>,
    /// The leaves among them (constants, sorts, bound variables, literals) by hash.
    pub(crate) leaves: slean_base::sync::OnceLock<HashTable<u32>>,
}

/// The expressions of a [`Frozen`] store by id, read without synchronization
/// ([`Frozen::expr_table`]): directly in the store's contiguous block when every
/// expression is in it ([`Store::bulk_reserve_exprs`]), else through a copy of the
/// chunk pointers. Per thread: it is neither `Send` nor `Sync`.
pub struct ExprTable<'a> {
    /// Null, or the store's contiguous block: a power-of-two number of entries, all
    /// the store's expressions first, then zeroed (unused) slots.
    flat: *const ExprNode,
    /// The block's length minus one.
    mask: u32,
    chunks: Box<[*const ExprNode]>,
    _store: std::marker::PhantomData<&'a Frozen>,
}

impl<'a> ExprTable<'a> {
    /// The expression `e`, which must be an expression of the store (as for
    /// [`Terms::expr`]; an id of a [`crate::Local`] overlay panics or, with a
    /// contiguous block, reads some slot of the block).
    #[inline(always)]
    pub fn get(&self, e: ExprId) -> &'a ExprNode {
        if !self.flat.is_null() {
            return read_flat(self.flat, self.mask, e);
        }
        self.get_chunked(e)
    }

    /// The table without the test of every read, when the store's expressions are in one
    /// contiguous block.
    pub fn flat(&self) -> Option<FlatExprTable<'a>> {
        (!self.flat.is_null()).then_some(FlatExprTable {
            flat: self.flat,
            mask: self.mask,
            _store: std::marker::PhantomData,
        })
    }

    #[inline(always)]
    fn get_chunked(&self, e: ExprId) -> &'a ExprNode {
        let c = self.chunks[(e.0 >> crate::chunked::CHUNK_BITS) as usize];
        debug_assert!(!c.is_null(), "read of an unallocated expression {}", e.0);
        // SAFETY: the chunk of an id the store handed out is allocated (as in
        // `Chunked::get`), and a frozen store's chunks live, unchanged, as long as the
        // store, which `'a` borrows.
        unsafe { &*c.add((e.0 as usize) & (crate::chunked::CHUNK_LEN - 1)) }
    }
}

/// The read of expression `e` from a store's contiguous block `flat` of `mask + 1` entries.
#[inline(always)]
fn read_flat<'a>(flat: *const ExprNode, mask: u32, e: ExprId) -> &'a ExprNode {
    // SAFETY: callers pass the block of a store that `'a` borrows: `mask + 1` entries, all
    // initialized (zeroed when unused), unchanged as long as the store; the index is masked
    // into it.
    unsafe { &*flat.add((e.0 & mask) as usize) }
}

/// An unused slot, the block of [`FlatExprTable::none`].
static HOLE: ExprNode = ExprNode::HOLE;

/// [`ExprTable`] of a store whose expressions are in one contiguous block
/// ([`ExprTable::flat`]): a read is a masked index, with no test of the table's layout.
#[derive(Clone, Copy)]
pub struct FlatExprTable<'a> {
    flat: *const ExprNode,
    mask: u32,
    _store: std::marker::PhantomData<&'a Frozen>,
}

impl<'a> FlatExprTable<'a> {
    /// A table of one unused slot (for code that reads a store through [`ExprTable`]).
    pub fn none() -> FlatExprTable<'static> {
        FlatExprTable {
            flat: &HOLE,
            mask: 0,
            _store: std::marker::PhantomData,
        }
    }

    /// The expression `e` of the store (as [`ExprTable::get`]).
    #[inline(always)]
    pub fn get(&self, e: ExprId) -> &'a ExprNode {
        read_flat(self.flat, self.mask, e)
    }
}

/// How a frozen store finds existing nodes: the shards of the store it came from, read without
/// their locks ([`Shard::frozen`]).
pub(crate) type FrozenIndex = [Box<[Shard]>; KINDS];

impl Frozen {
    /// spec 014 FR26: [`Store::evict_exprs`] once frozen: a checked declaration's proof.
    pub fn evict_exprs(&self, range: std::ops::Range<u32>) {
        self.data.exprs.evict(range);
    }

    /// A slot for one value a client computes from the store once, which the store itself never
    /// reads (the kernel's well-known names, spec 014 FR58). Thawing and freezing the store keep
    /// it, as they keep every id: a value made of ids stays valid, but one that says what the
    /// store does not hold may be out of date once the thawed store interned more.
    pub fn memo(&self) -> &slean_base::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>> {
        &self.memo
    }

    /// The store back from a frozen one built in memory ([`Store::freeze`]), to intern more
    /// terms into: every id stays what it was. A store whose expression index is deferred is given
    /// back as it is.
    pub fn thaw(self) -> Result<Store, Frozen> {
        if self.deferred_exprs.is_some() {
            return Err(self);
        }
        let Frozen {
            data, index, memo, ..
        } = self;
        Ok(Store { data, memo, index })
    }

    /// A fresh per-worker overlay on this store.
    pub fn local(&self) -> crate::Local<'_> {
        crate::Local::new(self)
    }

    /// Unsynchronized read access to this store's expressions, for hot readers (the NbE
    /// kernel): a frozen store never changes, so a copy of its chunk pointers can be
    /// indexed directly, without the atomic loads of [`Terms::expr`].
    pub fn expr_table(&self) -> ExprTable<'_> {
        let len = self.data.len(K_EXPR);
        match self.data.exprs.contiguous(len) {
            Some((flat, cap)) => ExprTable {
                flat,
                mask: (cap - 1) as u32,
                chunks: Box::new([]),
                _store: std::marker::PhantomData,
            },
            None => ExprTable {
                flat: std::ptr::null(),
                mask: 0,
                chunks: self.data.exprs.chunk_ptrs(len),
                _store: std::marker::PhantomData,
            },
        }
    }

    /// The number of expression ids in use (some slots below it may be unused).
    pub fn expr_capacity(&self) -> u32 {
        self.data.len(K_EXPR)
    }

    /// Calls `f` on every expression, in id order.
    pub fn for_each_expr(&self, mut f: impl FnMut(ExprId, &ExprNode)) {
        self.data
            .exprs
            .for_each_slot(self.data.len(K_EXPR), |i, n| {
                if !n.is_hole() {
                    f(ExprId(i), n)
                }
            });
    }

    /// Calls `f` on every name, in id order.
    pub fn for_each_name(&self, mut f: impl FnMut(NameId, &NameNode)) {
        self.data
            .names
            .for_each_slot(self.data.len(K_NAME), |i, n| {
                if !n.is_hole() {
                    f(NameId(i), n)
                }
            });
    }

    /// Builds the deferred index of leaves now, if there is one and it is not built yet
    /// ([`Store::freeze_deferring_expr_index`]); lookups that need it meanwhile wait.
    pub fn build_deferred_index(&self) {
        if let Some(d) = &self.deferred_exprs {
            d.leaves
                .get_or_init(|| crate::bulk::build_leaf_index(self, d));
        }
    }

    #[inline]
    fn find<T: Copy>(
        &self,
        kind: usize,
        table: &Chunked<T>,
        hash: u64,
        eq: impl Fn(&T) -> bool,
    ) -> Option<u32> {
        self.index[kind][shard_of(hash)]
            .frozen()
            .find(hash, |&id| eq(table.get(id)))
            .copied()
    }

    /// The id of the store's expression `node` with cold fields `cold`, `hash` its
    /// [`ExprNode::hash`], if the store holds it.
    #[inline]
    pub(crate) fn find_expr(&self, node: &ExprNode, cold: Cold, hash: u64) -> Option<ExprId> {
        if let Some(d) = &self.deferred_exprs {
            // The deferred index holds the leaves alone: an overlay's compound terms keep
            // their own ids even where the store has the same term (spec 014 DEC-15).
            if !node.kind().is_leaf() {
                return None;
            }
            let exprs = &self.data.exprs;
            let leaves = d
                .leaves
                .get_or_init(|| crate::bulk::build_leaf_index(self, d));
            return leaves
                .find(hash, |&id| exprs.get(id).same(Cold::default, node, cold))
                .copied()
                .map(ExprId);
        }
        let d = &self.data;
        self.index[K_EXPR][shard_of(hash)]
            .frozen()
            .find(hash, |&id| d.exprs.get(id).same(|| d.cold(id), node, cold))
            .copied()
            .map(ExprId)
    }

    #[inline]
    pub(crate) fn find_level(&self, node: &LevelNode) -> Option<LevelId> {
        self.find(K_LEVEL, &self.data.levels, node.hash, |e| e.same(node))
            .map(LevelId)
    }

    #[inline]
    pub(crate) fn find_name(&self, node: &NameNode) -> Option<NameId> {
        self.find(K_NAME, &self.data.names, node.hash, |e| e.same(node))
            .map(NameId)
    }

    #[inline]
    pub(crate) fn find_str(&self, s: &str, hash: u64) -> Option<StrId> {
        self.find(K_STR, &self.data.strs, hash, |e| e.as_str() == s)
            .map(StrId)
    }

    #[inline]
    pub(crate) fn find_levels(&self, ls: &[LevelId], hash: u64) -> Option<LevelsId> {
        self.find(K_LIST, &self.data.lists, hash, |e| e.as_slice() == ls)
            .map(LevelsId)
    }

    #[inline]
    pub(crate) fn find_nat(&self, n: &BigUint, hash: u64) -> Option<NatId> {
        self.find(K_NAT, &self.data.nats, hash, |e| e.get() == n)
            .map(NatId)
    }

    #[inline]
    pub(crate) fn find_mdata(&self, m: &KVMap, hash: u64) -> Option<MDataId> {
        self.find(K_MDATA, &self.data.mdatas, hash, |e| e.get() == m)
            .map(MDataId)
    }

    #[inline]
    pub(crate) fn find_syntax(&self, s: &SyntaxNode, hash: u64) -> Option<SyntaxId> {
        self.find(K_SYNTAX, &self.data.syntaxes, hash, |e| e.get() == s)
            .map(SyntaxId)
    }
}

impl Terms for Frozen {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        self.data.expr(e)
    }
    #[inline]
    fn cold(&self, e: ExprId) -> Cold {
        self.data.cold(e.0)
    }
    #[inline(always)]
    fn level(&self, l: LevelId) -> &LevelNode {
        self.data.level(l)
    }
    #[inline(always)]
    fn name(&self, n: NameId) -> &NameNode {
        self.data.name(n)
    }
    #[inline(always)]
    fn str(&self, s: StrId) -> &str {
        self.data.str(s)
    }
    #[inline(always)]
    fn levels(&self, ls: LevelsId) -> &[LevelId] {
        self.data.levels(ls)
    }
    #[inline(always)]
    fn nat(&self, n: NatId) -> &BigUint {
        self.data.nat(n)
    }
    #[inline(always)]
    fn mdata(&self, m: MDataId) -> &KVMap {
        self.data.mdata(m)
    }
    #[inline(always)]
    fn syntax(&self, s: SyntaxId) -> &SyntaxNode {
        self.data.syntax(s)
    }
    #[inline(always)]
    fn str_hash(&self, s: StrId) -> u64 {
        self.data.str_hash(s)
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.data.levels_info(ls)
    }
    #[inline(always)]
    fn nat_hash(&self, n: NatId) -> u64 {
        self.data.nat_hash(n)
    }
    #[inline(always)]
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.data.mdata_hash(m)
    }
    #[inline(always)]
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        self.data.syntax_hash(s)
    }
}

#[cfg(test)]
mod freeze_tests {
    use super::*;
    use crate::chunked::CHUNK_LEN;

    /// spec 014 FR8: every id below a frozen store's counts reads; ids reserved but never
    /// written (a builder's unused block, here reaching two chunks no write allocated) read
    /// as holes.
    #[test]
    fn frozen_store_reads_reserved_unwritten_ids() {
        let store = Store::new();
        store.data.next[K_EXPR].store(2 * CHUNK_LEN as u32 + 3, Ordering::Release);
        let frozen = store.freeze();
        let count = frozen.counts().exprs;
        assert_eq!(count, 2 * CHUNK_LEN as u32 + 3);
        for i in [0, CHUNK_LEN as u32, 2 * CHUNK_LEN as u32, count - 1] {
            assert!(Terms::expr(&frozen, ExprId(i)).is_hole(), "id {i}");
        }
    }
}

#[cfg(test)]
mod give_back_tests {
    use super::*;

    /// spec 014 FR15: a builder gives back the ids it reserved and did not use: after three
    /// expressions the store counts three, and the next builder's first id follows them.
    #[test]
    fn a_builder_gives_back_the_ids_it_did_not_use() {
        let store = Store::new();
        let mut b = store.builder();
        let ids: Vec<ExprId> = (0..3).map(|i| b.mk_bvar(i)).collect();
        b.give_back();
        assert_eq!(store.expr_capacity(), 3);
        drop(b);
        let mut c = store.builder();
        assert_eq!(c.mk_bvar(7), ExprId(3));
        assert_eq!(ids, [ExprId(0), ExprId(1), ExprId(2)]);
    }

    /// spec 014 FR15: once another builder reserved after it, a builder's unused ids stay
    /// reserved; the latest one's are given back.
    #[test]
    fn a_later_reservation_keeps_the_ids_reserved() {
        let store = Store::new();
        let mut a = store.builder();
        a.mk_bvar(0);
        let mut b = store.builder();
        b.mk_bvar(1);
        let before = store.expr_capacity();
        a.give_back();
        assert_eq!(store.expr_capacity(), before);
        b.give_back();
        assert_eq!(store.expr_capacity(), BLOCK[K_EXPR] + 1);
    }

    /// spec 014 FR15: a store frozen after its builder gave back reads a term at every id below
    /// its count.
    #[test]
    fn a_store_frozen_after_give_back_has_no_holes() {
        let store = Store::new();
        let mut b = store.builder();
        for i in 0..5 {
            b.mk_bvar(i);
        }
        b.give_back();
        drop(b);
        let frozen = store.freeze();
        assert_eq!(frozen.expr_capacity(), 5);
        for i in 0..5 {
            assert!(!Terms::expr(&frozen, ExprId(i)).is_hole(), "id {i}");
        }
    }
}
