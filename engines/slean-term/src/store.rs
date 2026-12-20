//! The concurrent [`Store`], its per-thread [`Builder`]s and its immutable form
//! [`Frozen`].

use crate::chunked::Chunked;
use crate::hash::{lean_byte_array_hash, lean_string_hash};
use crate::ids::*;
use crate::mdata::{self, KVMap, SyntaxNode};
use crate::node::*;
use crate::terms::{Env, Terms, TermsMut, big_nat_hash, levels_hash_flags};
use hashbrown::HashTable;
use num_bigint::BigUint;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Mutex, MutexGuard};

pub(crate) const K_NAME: usize = 0;
pub(crate) const K_STR: usize = 1;
pub(crate) const K_LEVEL: usize = 2;
pub(crate) const K_LIST: usize = 3;
pub(crate) const K_EXPR: usize = 4;
pub(crate) const K_NAT: usize = 5;
pub(crate) const K_MDATA: usize = 6;
pub(crate) const K_SYNTAX: usize = 7;
pub(crate) const K_BYTES: usize = 8;
pub(crate) const KINDS: usize = 9;

const SHARD_BITS: u32 = 8;
pub(crate) const SHARDS: usize = 1 << SHARD_BITS;

/// Ids reserved by a builder at a time, per kind.
const BLOCK: [u32; KINDS] = [256, 256, 64, 16, 1024, 4, 4, 4, 4];

#[inline(always)]
pub(crate) fn shard_of(hash: u64) -> usize {
    ((hash >> 32) as usize) & (SHARDS - 1)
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
    /// The string of an entry that owns its bytes.
    #[inline(always)]
    pub(crate) fn as_str(&self) -> &str {
        self.as_str_in(std::ptr::null())
    }

    /// The string, where `base` is null for an entry that owns its bytes, or the string arena
    /// of a mapped store, whose entries hold offsets into it.
    #[inline(always)]
    pub(crate) fn as_str_in(&self, base: *const u8) -> &str {
        let p = if base.is_null() {
            self.ptr
        } else {
            base.wrapping_add(self.ptr as usize)
        };
        if p.is_null() {
            return "";
        }
        // SAFETY: an owned `Box<str>` of `len` bytes, or `len` bytes of the arena (offsets are
        // written by `Frozen::to_bytes`; `Frozen::validate` checks them).
        unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, self.len as usize)) }
    }

    pub(crate) fn new(s: &str) -> StrEntry {
        let b: Box<str> = s.into();
        let len = b.len() as u32;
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
    /// The levels of an entry that owns them.
    #[inline(always)]
    pub(crate) fn as_slice(&self) -> &[LevelId] {
        self.as_slice_in(std::ptr::null())
    }

    /// The levels, where `base` is null for an entry that owns them, or the level arena of a
    /// mapped store, whose entries hold byte offsets into it.
    #[inline(always)]
    pub(crate) fn as_slice_in(&self, base: *const u8) -> &[LevelId] {
        let p = if base.is_null() {
            self.ptr
        } else {
            base.wrapping_add(self.ptr as usize) as *const LevelId
        };
        if p.is_null() {
            return &[];
        }
        // SAFETY: an owned `Box<[LevelId]>` of `len` entries, or `len` aligned entries of the
        // arena (see `StrEntry::as_str_in`).
        unsafe { std::slice::from_raw_parts(p, self.len as usize) }
    }

    pub(crate) fn new(ls: &[LevelId], hash: u64, flags: u8) -> ListEntry {
        let b: Box<[LevelId]> = ls.into();
        let len = b.len() as u32;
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
    pub(crate) nats: Chunked<BoxEntry<BigUint>>,
    pub(crate) mdatas: Chunked<BoxEntry<KVMap>>,
    pub(crate) syntaxes: Chunked<BoxEntry<SyntaxNode>>,
    pub(crate) bytes: Chunked<BoxEntry<Vec<u8>>>,
    /// Ids reserved so far, per kind.
    pub(crate) next: [AtomicU32; KINDS],
    /// Bulk loading: the expressions below this are written (`Store::bulk_publish_exprs`).
    pub(crate) bulk_written: AtomicU32,
    /// Bulk loading: the expressions below this are built (`Store::bulk_build_exprs`).
    pub(crate) bulk_built: AtomicU32,
    /// Null, or the string arena of a mapped file (see `crate::mapped`): string entries then
    /// hold offsets into it and are not freed with the store.
    pub(crate) str_base: *const u8,
    /// Null, or the level-list arena of a mapped file (byte offsets, as for strings).
    pub(crate) list_base: *const u8,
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
            nats: Chunked::new(),
            mdatas: Chunked::new(),
            syntaxes: Chunked::new(),
            bytes: Chunked::new(),
            next: Default::default(),
            bulk_written: AtomicU32::new(0),
            bulk_built: AtomicU32::new(0),
            str_base: std::ptr::null(),
            list_base: std::ptr::null(),
        }
    }

    pub(crate) fn len(&self, kind: usize) -> u32 {
        self.next[kind].load(Ordering::Acquire)
    }
}

impl Drop for Data {
    fn drop(&mut self) {
        // SAFETY (every `free` below): the store owns every entry (except borrowed
        // strings and level lists) and nothing can use them any more.
        if self.str_base.is_null() {
            let n = self.len(K_STR);
            self.strs.for_each_slot(n, |_, e| unsafe { e.free() });
        }
        if self.list_base.is_null() {
            let n = self.len(K_LIST);
            self.lists.for_each_slot(n, |_, e| unsafe { e.free() });
        }
        fn drop_boxed<T>(c: &Chunked<BoxEntry<T>>, n: u32) {
            // SAFETY: the store owns every boxed entry and nothing can use them any more.
            c.for_each_slot(n, |_, e| unsafe { e.free() });
        }
        drop_boxed(&self.nats, self.len(K_NAT));
        drop_boxed(&self.mdatas, self.len(K_MDATA));
        drop_boxed(&self.syntaxes, self.len(K_SYNTAX));
        drop_boxed(&self.bytes, self.len(K_BYTES));
    }
}

impl Terms for Data {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        self.exprs.get(e.0)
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
        self.strs.get(s.0).as_str_in(self.str_base)
    }
    #[inline(always)]
    fn levels(&self, ls: LevelsId) -> &[LevelId] {
        self.lists.get(ls.0).as_slice_in(self.list_base)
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
    fn bytes(&self, b: BytesId) -> &[u8] {
        self.bytes.get(b.0).get().as_slice()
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
    #[inline(always)]
    fn bytes_hash(&self, b: BytesId) -> u64 {
        self.bytes.get(b.0).hash
    }
}

/// A shard of a concurrent hash index, on its own cache line.
#[repr(align(64))]
pub(crate) struct Shard(Mutex<HashTable<u32>>);

impl Shard {
    pub(crate) fn lock(&self) -> MutexGuard<'_, HashTable<u32>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

fn new_shards() -> Box<[Shard]> {
    (0..SHARDS)
        .map(|_| Shard(Mutex::new(HashTable::new())))
        .collect()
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
        let Store { data, index } = self;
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
        data.bytes.allocate_chunks_below(data.len(K_BYTES));
        let index = index.map(|shards| {
            shards
                .into_vec()
                .into_iter()
                .map(|s| s.0.into_inner().unwrap_or_else(|e| e.into_inner()))
                .collect::<Box<[_]>>()
        });
        Frozen {
            data,
            index: FrozenIndex::Heap(index),
            backing: None,
            deferred_exprs: None,
        }
    }

    /// spec 017 DEC-9: this store (every name, level, string, level list, big natural, metadata
    /// map and syntax node of a pack, interned in id order, and no expression) frozen with the
    /// expressions `0..n` read in place from `backing[exprs]`: rows laid out as this crate's
    /// [`ExprNode`] (`#[repr(C)]`: a pack's EXPR section), never copied. Their kinds are checked
    /// before any row is read as a node, and every id they hold by [`Frozen::validate`], before
    /// the store is handed out (spec 003 FR14); their leaves are indexed when a lookup first
    /// needs it ([`Store::freeze_deferring_expr_index`]).
    pub fn freeze_over_expr_rows(
        self,
        backing: crate::mapped::Backing,
        exprs: std::ops::Range<usize>,
        n: u32,
        threads: usize,
    ) -> Result<Frozen, String> {
        let err = |m: &str| format!("expression rows: {m}");
        if self.data.len(K_EXPR) != 0 {
            return Err(err("the store holds expressions already"));
        }
        let rows: &[u8] = {
            let b: &[u8] = (*backing).as_ref();
            b.get(exprs)
                .ok_or_else(|| err("past the end of the bytes"))?
        };
        let size = std::mem::size_of::<ExprNode>();
        if rows.len() != n as usize * size {
            return Err(err("not as many rows as expressions"));
        }
        if rows.as_ptr() as usize % std::mem::align_of::<ExprNode>() != 0 {
            return Err(err("not aligned"));
        }
        // A node's kind is its first byte, an enum: a byte outside it is refused before any row is
        // read as a node.
        if !rows
            .chunks_exact(size)
            .all(|r| r[0] <= ExprKind::Proj as u8)
        {
            return Err(err("node kind out of range"));
        }
        let ptr = rows.as_ptr() as *const ExprNode;
        let mut f = self.freeze_deferring_expr_index(n, threads);
        f.data.exprs = Chunked::mapped(ptr, n);
        f.data.next[K_EXPR] = AtomicU32::new(n);
        f.backing = Some(backing);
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
        let mut f = self.freeze();
        f.deferred_exprs = Some(DeferredIndex {
            n,
            threads: threads.max(1),
            leaves: std::sync::OnceLock::new(),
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
    fn bytes(&self, b: BytesId) -> &[u8] {
        self.data.bytes(b)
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
    #[inline(always)]
    fn bytes_hash(&self, b: BytesId) -> u64 {
        self.data.bytes_hash(b)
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
    fn bytes(&self, b: BytesId) -> &[u8] {
        self.store.data.bytes(b)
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
    #[inline(always)]
    fn bytes_hash(&self, b: BytesId) -> u64 {
        self.store.data.bytes_hash(b)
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
        let node = ExprNode::build(v, &Env(d));
        ExprId(self.store.intern(
            K_EXPR,
            &d.exprs,
            &mut self.blocks[K_EXPR],
            node.hash(),
            |e| e.same(&node),
            || node,
        ))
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

    fn intern_bytes(&mut self, b: &[u8]) -> BytesId {
        let d = &self.store.data;
        let hash = lean_byte_array_hash(b);
        BytesId(self.store.intern(
            K_BYTES,
            &d.bytes,
            &mut self.blocks[K_BYTES],
            hash,
            |e| e.get().as_slice() == b,
            || BoxEntry::new(b.to_vec(), hash),
        ))
    }
}

/// An immutable store: every read and lookup is lock-free, and the store can be shared
/// by any number of threads, each with its own [`crate::Local`] overlay.
pub struct Frozen {
    pub(crate) data: Data,
    pub(crate) index: FrozenIndex,
    /// The mapped file the arrays point into, if any.
    pub(crate) backing: Option<crate::mapped::Backing>,
    /// The expression index, when it is built after the store is frozen
    /// ([`Store::freeze_deferring_expr_index`]).
    pub(crate) deferred_exprs: Option<DeferredIndex>,
}

/// An expression index built on first use, or ahead of it by [`Frozen::build_deferred_index`].
pub(crate) struct DeferredIndex {
    /// The expressions `0..n` are the store's.
    pub(crate) n: u32,
    pub(crate) threads: usize,
    /// The leaves among them (constants, sorts, bound variables, literals) by hash.
    pub(crate) leaves: std::sync::OnceLock<HashTable<u32>>,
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

/// How a frozen store finds existing nodes: the sharded tables of the store it came from, or
/// open-addressing tables in a mapped file.
pub(crate) enum FrozenIndex {
    Heap([Box<[HashTable<u32>]>; KINDS]),
    /// Per-kind tables, and the lengths of the string and level-list arenas.
    Flat([crate::mapped::FlatIndex; KINDS], [usize; 2]),
}

impl Frozen {
    /// The store back from a frozen one built in memory ([`Store::freeze`]), to intern more
    /// terms into: every id stays what it was. A mapped store, or one whose expression index is
    /// deferred, is given back as it is.
    pub fn thaw(self) -> Result<Store, Frozen> {
        if self.backing.is_some() || self.deferred_exprs.is_some() {
            return Err(self);
        }
        let Frozen { data, index, .. } = self;
        match index {
            FrozenIndex::Heap(index) => Ok(Store {
                data,
                index: index.map(|tables| {
                    tables
                        .into_vec()
                        .into_iter()
                        .map(|t| Shard(Mutex::new(t)))
                        .collect()
                }),
            }),
            index => Err(Frozen {
                data,
                index,
                backing: None,
                deferred_exprs: None,
            }),
        }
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
                .get_or_init(|| crate::bulk::build_leaf_index(self, d.n, d.threads));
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
        match &self.index {
            FrozenIndex::Heap(index) => index[kind][shard_of(hash)]
                .find(hash, |&id| eq(table.get(id)))
                .copied(),
            FrozenIndex::Flat(index, _) => index[kind].find(hash, |id| eq(table.get(id))),
        }
    }

    #[inline]
    pub(crate) fn find_expr(&self, node: &ExprNode) -> Option<ExprId> {
        if let Some(d) = &self.deferred_exprs {
            // The deferred index holds the leaves alone: an overlay's compound terms keep
            // their own ids even where the store has the same term (spec 014 DEC-15).
            if !node.kind().is_leaf() {
                return None;
            }
            let exprs = &self.data.exprs;
            let leaves = d
                .leaves
                .get_or_init(|| crate::bulk::build_leaf_index(self, d.n, d.threads));
            return leaves
                .find(node.hash(), |&id| exprs.get(id).same(node))
                .copied()
                .map(ExprId);
        }
        self.find(K_EXPR, &self.data.exprs, node.hash(), |e| e.same(node))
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
        let base = self.data.str_base;
        self.find(K_STR, &self.data.strs, hash, |e| e.as_str_in(base) == s)
            .map(StrId)
    }

    #[inline]
    pub(crate) fn find_levels(&self, ls: &[LevelId], hash: u64) -> Option<LevelsId> {
        let base = self.data.list_base;
        self.find(K_LIST, &self.data.lists, hash, |e| {
            e.as_slice_in(base) == ls
        })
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

    #[inline]
    pub(crate) fn find_bytes(&self, b: &[u8], hash: u64) -> Option<BytesId> {
        self.find(K_BYTES, &self.data.bytes, hash, |e| e.get().as_slice() == b)
            .map(BytesId)
    }
}

impl Terms for Frozen {
    #[inline(always)]
    fn expr(&self, e: ExprId) -> &ExprNode {
        self.data.expr(e)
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
    fn bytes(&self, b: BytesId) -> &[u8] {
        self.data.bytes(b)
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
    #[inline(always)]
    fn bytes_hash(&self, b: BytesId) -> u64 {
        self.data.bytes_hash(b)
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
