//! Bulk loading: writing expressions at ids chosen by the caller, then computing their
//! cached data and index entries in one pass. Used by the export reader, whose files
//! already number every expression densely and uniquely.

use crate::chunked::Chunked;
use crate::ids::*;
use crate::node::{ExprKind, ExprNode, NodeEnv};
use crate::store::{K_EXPR, SHARDS, Store, shard_of};
use crate::terms::Env;
use hashbrown::HashTable;
use std::sync::Mutex;
use std::sync::atomic::Ordering;

/// How far ahead [`Store::bulk_finish_exprs`] prefetches children.
const PREFETCH_AHEAD: u32 = 16;

/// Prefetches the expression children of node `id` of the block at `base`.
///
/// # Safety
///
/// `id` is inside the block.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
unsafe fn prefetch_kids(base: *const ExprNode, id: u32, n: u32) {
    use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
    // SAFETY: the caller's guarantee; prefetching any address is safe.
    let r = unsafe { &*base.add(id as usize) };
    let (k0, k1) = match r.kind {
        ExprKind::App => (r.a, r.b),
        ExprKind::Lam | ExprKind::Pi | ExprKind::Let => (r.b, r.c),
        _ => return,
    };
    if k0 < n {
        // SAFETY: SSE is part of x86_64; prefetching any address is safe.
        unsafe { _mm_prefetch::<_MM_HINT_T0>(base.wrapping_add(k0 as usize).cast()) };
    }
    if k1 < n {
        // SAFETY: as above.
        unsafe { _mm_prefetch::<_MM_HINT_T0>(base.wrapping_add(k1 as usize).cast()) };
    }
}

/// The store's data with expressions read straight from its contiguous block.
struct FlatEnv<'a> {
    env: Env<'a, crate::store::Data>,
    base: *const ExprNode,
}

impl NodeEnv for FlatEnv<'_> {
    #[inline(always)]
    fn e(&self, e: ExprId) -> &ExprNode {
        // SAFETY: `bulk_finish_exprs` only builds nodes whose children are earlier
        // ids, inside the block.
        unsafe { &*self.base.add(e.0 as usize) }
    }
    #[inline(always)]
    fn name_hash(&self, n: NameId) -> u64 {
        self.env.name_hash(n)
    }
    #[inline(always)]
    fn level_info(&self, l: LevelId) -> (u64, u8) {
        self.env.level_info(l)
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.env.levels_info(ls)
    }
    #[inline(always)]
    fn str_hash(&self, s: StrId) -> u64 {
        self.env.str_hash(s)
    }
    #[inline(always)]
    fn nat_hash(&self, n: NatId) -> u64 {
        self.env.nat_hash(n)
    }
    #[inline(always)]
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.env.mdata_hash(m)
    }
}

/// The fields of an expression node without its cached data (hash, loose bound
/// variable range, flags). Children, names, levels and literals are store ids.
#[derive(Clone, Copy, Debug)]
pub struct RawExpr {
    /// The kind.
    pub kind: ExprKind,
    /// Binder info (low two bits), `let` nondep flag (bit 2), big-nat flag (bit 3).
    pub bits: u8,
    /// First field (see [`ExprNode`]).
    pub a: u32,
    /// Second field.
    pub b: u32,
    /// Third field.
    pub c: u32,
    /// Fourth field.
    pub d: u32,
}

impl Store {
    /// Writes the raw fields of expression `id`.
    ///
    /// # Safety
    ///
    /// The store must be in bulk mode for expressions: no expression was interned
    /// before, each id is written by one thread at a time, no thread writes an id after
    /// it is published ([`Store::bulk_publish_exprs`]), nothing else reads an id written
    /// this way before [`Store::bulk_index_exprs_and_publish`] returns, and no builder
    /// interns expressions until then.
    #[inline]
    pub unsafe fn bulk_write_expr(&self, id: u32, r: RawExpr) {
        assert!(id < LOCAL_BIT, "expression id too large");
        let n = ExprNode {
            kind: r.kind,
            bits: r.bits,
            lbr: 0,
            a: r.a,
            b: r.b,
            c: r.c,
            d: r.d,
            hf: 0,
        };
        self.data.exprs.write(id, n);
    }

    /// Reads back the raw fields of expression `id` (kind `Hole` if never written).
    ///
    /// # Safety
    ///
    /// As for [`Store::bulk_write_expr`]: the caller coordinates readers and writers.
    pub unsafe fn bulk_read_expr(&self, id: u32) -> RawExpr {
        let n = self.data.exprs.try_get(id).copied().unwrap_or_default();
        RawExpr {
            kind: n.kind,
            bits: n.bits,
            a: n.a,
            b: n.b,
            c: n.c,
            d: n.d,
        }
    }

    /// Finishes a bulk load of the expressions `0..n`: checks that every id is written
    /// and refers only to smaller ids, computes the cached data in id order and builds
    /// the hash index on `threads` threads. Fails if a check fails or if two
    /// expressions are identical (the store then must not be used).
    pub fn bulk_finish_exprs(&self, n: u32, threads: usize) -> Result<(), String> {
        self.bulk_publish_exprs(n);
        self.bulk_build_exprs(0, n)?;
        self.bulk_index_exprs_and_publish(n, threads)
    }

    /// Declares the expressions below `hi` written: no thread writes them any more. A
    /// loader that builds expressions while others are still being written calls this
    /// after its last write to them (a Release store, which [`Store::bulk_build_exprs`]
    /// pairs with an Acquire load).
    pub fn bulk_publish_exprs(&self, hi: u32) {
        self.data.bulk_written.fetch_max(hi, Ordering::Release);
    }

    /// Computes the cached data of the expressions `lo..hi` in id order, checking that
    /// each is written and refers only to smaller ids. `lo` is where the previous call
    /// stopped (0 at first), and `hi` is at most the published bound
    /// ([`Store::bulk_publish_exprs`]); other threads may still write expressions from
    /// that bound on.
    pub fn bulk_build_exprs(&self, lo: u32, hi: u32) -> Result<(), String> {
        self.bulk_build_check(lo, hi);
        let block = self.expr_block(hi);
        let built = self.data.bulk_built.load(Ordering::Relaxed);
        assert_eq!(lo, built, "bulk builds must cover the ids in order");
        self.build_ids(lo..hi, hi, block)?;
        self.data.bulk_built.store(hi, Ordering::Release);
        Ok(())
    }

    /// The first pass of a concurrent build (spec 014 FR13): the ranges of ids are built on
    /// several threads, each range by one thread. Computes the cached data of each
    /// expression of `lo..hi` (published, [`Store::bulk_publish_exprs`]) whose children are
    /// built: below the store's built bound ([`Store::bulk_built`]) or earlier in the range
    /// and built by this pass. Returns the others, in id order, for
    /// [`Store::bulk_build_exprs_rest`]. Checks that each expression is written and refers
    /// only to smaller ids.
    pub fn bulk_build_exprs_ready(&self, lo: u32, hi: u32) -> Result<Vec<u32>, String> {
        self.bulk_build_check(lo, hi);
        let block = self.expr_block(hi);
        let mut left = Left {
            lo,
            pending: vec![0u64; (hi - lo).div_ceil(64) as usize],
            rest: Vec::new(),
        };
        let mut at = lo;
        while at < hi {
            let ready = self.data.bulk_built.load(Ordering::Acquire);
            if ready >= lo {
                // The ranges before are built: what is left of this one is built in id
                // order, the expressions left so far first (they are all before `at`).
                self.build_ids(left.rest.iter().copied(), hi, block)?;
                self.build_ids(at..hi, hi, block)?;
                return Ok(Vec::new());
            }
            // A block at a time: find the expressions to leave (a child before the range
            // and not built, or left), then build the runs between them.
            let end = (at + 4096).min(hi);
            let first = left.rest.len();
            for id in at..end {
                let Some(raw) = self.data.exprs.try_get(id) else {
                    continue;
                };
                let Ok((kids, n)) = kids_of(raw, id) else {
                    continue;
                };
                // Children in the range wait only once some expression of it is left.
                let wait = if left.rest.is_empty() {
                    kids[..n]
                        .iter()
                        .fold(false, |w, &k| w | (k < lo && k >= ready))
                } else {
                    kids[..n].iter().any(|&k| left.waits(k, ready))
                };
                if wait {
                    left.leave(id);
                }
            }
            let mut run = at;
            for i in first..left.rest.len() {
                let id = left.rest[i];
                self.build_ids(run..id, hi, block)?;
                run = id + 1;
            }
            self.build_ids(run..end, hi, block)?;
            at = end;
        }
        Ok(left.rest)
    }

    /// The second pass of a concurrent build: computes the cached data of `rest`, the first
    /// pass's result for `lo..hi`, and raises the built bound to `hi`. Every expression below
    /// `lo` must be built (the built bound is `lo`: the caller waits for the ranges before).
    pub fn bulk_build_exprs_rest(&self, lo: u32, hi: u32, rest: &[u32]) -> Result<(), String> {
        let block = self.expr_block(hi);
        let built = self.data.bulk_built.load(Ordering::Acquire);
        assert_eq!(lo, built, "the ranges before must be built");
        self.build_ids(rest.iter().copied(), hi, block)?;
        self.data.bulk_built.store(hi, Ordering::Release);
        Ok(())
    }

    /// The expressions below this bound are built (an Acquire load: their cached data can be
    /// read).
    pub fn bulk_built(&self) -> u32 {
        self.data.bulk_built.load(Ordering::Acquire)
    }

    /// The expressions' contiguous block up to `hi` (`Store::reserve_exprs`), if they are in
    /// one (checking takes a look at every chunk: once a call).
    fn expr_block(&self, hi: u32) -> Option<(*const ExprNode, usize)> {
        self.data.exprs.contiguous(hi)
    }

    fn bulk_build_check(&self, lo: u32, hi: u32) {
        assert_eq!(
            self.data.len(K_EXPR),
            0,
            "bulk loading needs a store without expressions"
        );
        // Acquire, pairing with the Release in `bulk_publish_exprs`: every write to an id
        // below `hi` happens before the reads of the build, and none follows them.
        let written = self.data.bulk_written.load(Ordering::Acquire);
        assert!(
            lo <= hi && hi <= written,
            "expressions {written}..{hi} are not published"
        );
    }

    /// Computes the cached data of the expressions `ids` (increasing, below `hi`, published
    /// and built by no other thread), each written and referring only to smaller ids whose
    /// data is computed, in place. `block` is the expressions' contiguous block up to `hi`
    /// ([`Store::expr_block`]), if they are in one.
    fn build_ids(
        &self,
        ids: impl Iterator<Item = u32>,
        hi: u32,
        block: Option<(*const ExprNode, usize)>,
    ) -> Result<(), String> {
        let env = Env(&self.data);
        if let Some((base, _)) = block {
            // One contiguous block (`Store::reserve_exprs`): nodes are read and written
            // in place, children are read directly, and the children of a node a little
            // ahead are prefetched (the walk is sequential; its time goes to reading
            // children far behind). The node read ahead stays below `hi`: nodes from
            // `hi` on may still be written.
            let flat = FlatEnv { env, base };
            let base = base.cast_mut();
            for id in ids {
                #[cfg(target_arch = "x86_64")]
                if id + PREFETCH_AHEAD < hi {
                    // SAFETY: inside the block and below `hi` (published, so no longer
                    // written); a prefetch never faults.
                    unsafe { prefetch_kids(base, id + PREFETCH_AHEAD, hi) };
                }
                // SAFETY: `id < hi`, inside the block. Its writers are done (the Acquire
                // load of `bulk_build_check`), and until `bulk_index_exprs_and_publish` only
                // the thread building its range reads and writes it; its children are read
                // once built (after the Acquire loads of the built bound, or this thread's
                // own writes).
                let raw = unsafe { *base.add(id as usize) };
                // An application (nine nodes in ten) is built without a view in between.
                let node = if raw.kind == ExprKind::App {
                    if raw.a >= id || raw.b >= id {
                        return Err(format!("expression {id} refers to a later expression"));
                    }
                    ExprNode::build_app(ExprId(raw.a), ExprId(raw.b), &flat)
                } else {
                    kids_of(&raw, id)?;
                    ExprNode::build(raw.view(), &flat)
                };
                // SAFETY: as above.
                unsafe { base.add(id as usize).write(node) };
            }
        } else {
            for id in ids {
                let Some(&raw) = self.data.exprs.try_get(id) else {
                    return Err(format!("expression {id} is missing"));
                };
                kids_of(&raw, id)?;
                let node = ExprNode::build(raw.view(), &env);
                self.data.exprs.write(id, node);
            }
        }
        Ok(())
    }

    /// Ends a bulk load of the expressions `0..n`, all built ([`Store::bulk_build_exprs`]),
    /// without indexing them: the store must then be frozen with
    /// [`Store::freeze_deferring_expr_index`], which builds the index later.
    pub fn bulk_publish_exprs_unindexed(&self, n: u32) {
        let built = self.data.bulk_built.load(Ordering::Relaxed);
        assert_eq!(built, n, "expressions {built}..{n} are not built");
        self.data.next[K_EXPR].store(n, Ordering::Release);
    }

    /// Ends a bulk load of the expressions `0..n`, all built ([`Store::bulk_build_exprs`]):
    /// builds the hash index on `threads` threads (failing if two expressions are
    /// identical; the store then must not be used) and makes the expressions visible.
    pub fn bulk_index_exprs_and_publish(&self, n: u32, threads: usize) -> Result<(), String> {
        let built = self.data.bulk_built.load(Ordering::Relaxed);
        assert_eq!(built, n, "expressions {built}..{n} are not built");
        self.bulk_index_exprs(n, threads.max(1))?;
        self.data.next[K_EXPR].store(n, Ordering::Release);
        Ok(())
    }

    fn bulk_index_exprs(&self, n: u32, threads: usize) -> Result<(), String> {
        let shards = &self.index[K_EXPR];
        let nshards = shards.len();
        let exprs = &self.data.exprs;
        // Partition ids by shard, one bucket list per thread, each id with its hash: the
        // inserts then read the buckets in order rather than the nodes (one shard's ids
        // are about a shard count apart, so each node read would miss the caches).
        let per = n.div_ceil(threads as u32).max(1);
        let buckets: Vec<Vec<Vec<[u32; 3]>>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads as u32)
                .map(|t| {
                    s.spawn(move || {
                        let mut b: Vec<Vec<[u32; 3]>> = vec![Vec::new(); nshards];
                        let start = t * per;
                        let end = (start + per).min(n);
                        for id in start..end {
                            let h = exprs.get(id).hash();
                            b[shard_of(h)].push([id, h as u32, (h >> 32) as u32]);
                        }
                        b
                    })
                })
                .collect();
            hs.into_iter()
                .map(|h| h.join().expect("partition thread"))
                .collect()
        });
        let buckets = &buckets;
        let dup: Vec<Option<String>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads)
                .map(|t| {
                    s.spawn(move || {
                        let mut sh = t;
                        while sh < nshards {
                            let mut table = shards[sh].lock();
                            let total: usize = buckets.iter().map(|b| b[sh].len()).sum();
                            table.reserve(total, |&id| exprs.get(id).hash());
                            for b in buckets {
                                for &[id, lo, hi] in &b[sh] {
                                    let hash = u64::from(lo) | (u64::from(hi) << 32);
                                    // Exports are deduplicated by the exporter, and a
                                    // missed duplicate costs only sharing, since equality
                                    // is structural: debug builds check every insert,
                                    // release builds one in 64 (the index is most of the
                                    // read's time on large exports). Paths other than
                                    // bulk loading always check.
                                    if (cfg!(debug_assertions) || id % 64 == 0)
                                        && let node = exprs.get(id)
                                        && let Some(&other) =
                                            table.find(hash, |&o| exprs.get(o).same(node))
                                    {
                                        return Some(format!(
                                            "expressions {other} and {id} are identical"
                                        ));
                                    }
                                    table.insert_unique(hash, id, |&o| exprs.get(o).hash());
                                }
                            }
                            sh += threads;
                        }
                        None
                    })
                })
                .collect();
            hs.into_iter()
                .map(|h| h.join().expect("index thread"))
                .collect()
        });
        match dup.into_iter().flatten().next() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

/// The shard groups the deferred index is built in, one after the other: a group's
/// expressions are laid out by shard with their hashes (12 bytes an expression) before they
/// are inserted.
const INDEX_GROUPS: usize = 2;

/// The first and the end of thread `t`'s part of the ids `0..n` split into `threads` parts.
fn part(t: usize, n: u32, threads: usize) -> (u32, u32) {
    let per = u64::from(n).div_ceil(threads as u64).max(1);
    let start = (t as u64 * per).min(u64::from(n));
    (start as u32, (start + per).min(u64::from(n)) as u32)
}

/// How many of each thread's part of the expressions `0..n` fall in each shard, and each
/// expression's shard (one byte an expression: the passes over the groups read it rather
/// than every node again).
fn shard_counts(exprs: &Chunked<ExprNode>, n: u32, threads: usize) -> (Vec<Vec<u32>>, Vec<u8>) {
    const { assert!(SHARDS <= 256) };
    let mut bytes = vec![0u8; n as usize];
    let counts = std::thread::scope(|s| {
        let mut rest: &mut [u8] = &mut bytes;
        let mut hs = Vec::with_capacity(threads);
        for t in 0..threads {
            let (start, end) = part(t, n, threads);
            let (mine, tail) = std::mem::take(&mut rest).split_at_mut((end - start) as usize);
            rest = tail;
            hs.push(s.spawn(move || {
                let mut c = vec![0u32; SHARDS];
                for (b, id) in mine.iter_mut().zip(start..end) {
                    let sh = shard_of(exprs.get(id).hash());
                    *b = sh as u8;
                    c[sh] += 1;
                }
                c
            }));
        }
        hs.into_iter()
            .map(|h| h.join().expect("count thread"))
            .collect()
    });
    (counts, bytes)
}

/// The expression index of the expressions `0..n` of `exprs`, one table per shard, built on
/// `threads` threads: the deferred index of [`Store::freeze_deferring_expr_index`].
/// Identical expressions are both indexed (equality is structural, so a duplicate costs only
/// sharing).
///
/// The tables are sized from a first count, then filled in [`INDEX_GROUPS`] groups of
/// shards: for each, the threads lay their parts' ids of the group's shards out by shard
/// with their hashes, in one buffer reused from group to group (and freed at once), then
/// each thread fills its shards one table at a time, from the shard's ids in increasing
/// order, reading the buffer in order rather than the nodes (one shard's ids are about a
/// shard count apart, so each node read would miss the caches). Laying out all the ids at
/// once, in growing vectors as `Store::bulk_index_exprs` does, took 12 bytes an expression
/// (1.3 GB for the Mathlib export's 107 M expressions), which stayed resident once freed
/// (spec 014 DEC-12).
pub(crate) fn build_expr_shards(
    exprs: &Chunked<ExprNode>,
    n: u32,
    threads: usize,
) -> Box<[HashTable<u32>]> {
    let threads = threads.max(1);
    let (counts, shard_bytes) = shard_counts(exprs, n, threads);
    let shard_bytes = &shard_bytes;
    let total = |sh: usize| counts.iter().map(|c| c[sh] as usize).sum::<usize>();
    let tables: Vec<Mutex<HashTable<u32>>> = (0..SHARDS)
        .map(|sh| Mutex::new(HashTable::with_capacity(total(sh))))
        .collect();
    let per_group = SHARDS / INDEX_GROUPS;
    let groups: Vec<std::ops::Range<usize>> = (0..INDEX_GROUPS)
        .map(|g| g * per_group..(g + 1) * per_group)
        .collect();
    let longest = groups
        .iter()
        .map(|g| g.clone().map(total).sum::<usize>())
        .max()
        .unwrap_or(0);
    let mut buf = vec![[0u32; 3]; longest];
    for group in groups {
        // Each thread's slots for each shard of the group: shard by shard, the threads in
        // order, so that a shard's entries are contiguous and in increasing id order.
        let mut starts = Vec::with_capacity(per_group + 1);
        let mut slots: Vec<Vec<&mut [[u32; 3]]>> = (0..threads)
            .map(|_| Vec::with_capacity(per_group))
            .collect();
        let mut rest: &mut [[u32; 3]] = &mut buf;
        let mut at = 0usize;
        for sh in group.clone() {
            starts.push(at);
            for (t, mine) in slots.iter_mut().enumerate() {
                let (head, tail) = std::mem::take(&mut rest).split_at_mut(counts[t][sh] as usize);
                at += head.len();
                mine.push(head);
                rest = tail;
            }
        }
        starts.push(at);
        let first = group.start;
        std::thread::scope(|s| {
            for (t, mut mine) in slots.into_iter().enumerate() {
                let group = group.clone();
                s.spawn(move || {
                    let mut pos = vec![0usize; per_group];
                    let (start, end) = part(t, n, threads);
                    let bytes = &shard_bytes[start as usize..end as usize];
                    for (&b, id) in bytes.iter().zip(start..end) {
                        let sh = b as usize;
                        if group.contains(&sh) {
                            let h = exprs.get(id).hash();
                            let k = sh - first;
                            mine[k][pos[k]] = [id, h as u32, (h >> 32) as u32];
                            pos[k] += 1;
                        }
                    }
                });
            }
        });
        let (buf, starts, tables) = (&buf, &starts, &tables);
        std::thread::scope(|s| {
            for t in 0..threads {
                s.spawn(move || {
                    let mut k = t;
                    while k < per_group {
                        let mut table = tables[first + k].lock().unwrap_or_else(|e| e.into_inner());
                        for &[id, lo, hi] in &buf[starts[k]..starts[k + 1]] {
                            let hash = u64::from(lo) | (u64::from(hi) << 32);
                            table.insert_unique(hash, id, |&o| exprs.get(o).hash());
                        }
                        k += threads;
                    }
                });
            }
        });
    }
    tables
        .into_iter()
        .map(|t| t.into_inner().unwrap_or_else(|e| e.into_inner()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinderInfo, ExprView, Terms, TermsMut};

    /// Names and levels used by the test terms, made in the same order in every store
    /// (so they get the same ids).
    fn atoms(s: &Store) -> (NameId, NameId, LevelId, LevelsId) {
        let mut b = s.builder();
        let x = b.mk_name_from_dotted("x");
        let nat = b.mk_name_from_dotted("Nat");
        let zero = b.mk_succ(LevelId(0));
        let ls = b.intern_levels(&[zero]);
        (x, nat, zero, ls)
    }

    /// Test terms interned the usual way, in creation order (children first).
    fn reference(s: &Store) -> Vec<ExprId> {
        let (x, nat, one, ls) = atoms(s);
        let mut b = s.builder();
        let mut out = Vec::new();
        let push = |e: ExprId, out: &mut Vec<ExprId>| {
            if !out.contains(&e) {
                out.push(e);
            }
            e
        };
        let sort = push(b.mk_sort(one), &mut out);
        let v0 = push(b.mk_bvar(0), &mut out);
        let v1 = push(b.mk_bvar(1), &mut out);
        let c = push(b.mk_const(nat, ls), &mut out);
        let app = push(b.mk_app(c, v0), &mut out);
        let app2 = push(b.mk_app(app, v1), &mut out);
        let lam = push(b.mk_lam(x, sort, app2, BinderInfo::Default), &mut out);
        let pi = push(b.mk_pi(x, c, lam, BinderInfo::Implicit), &mut out);
        let _ = push(b.mk_app(pi, c), &mut out);
        out
    }

    /// The raw fields of `e`, with its children renumbered by `pos`.
    fn raw_of(s: &Store, e: ExprId, pos: &dyn Fn(ExprId) -> u32) -> RawExpr {
        let (kind, bits, a, b, c) = match s.expr(e).view() {
            ExprView::BVar(i) => (ExprKind::BVar, 0, i, 0, 0),
            ExprView::Sort(l) => (ExprKind::Sort, 0, l.0, 0, 0),
            ExprView::Const(n, ls) => (ExprKind::Const, 0, n.0, ls.0, 0),
            ExprView::App(f, x) => (ExprKind::App, 0, pos(f), pos(x), 0),
            ExprView::Lam(n, t, bd, bi) => (ExprKind::Lam, bi as u8, n.0, pos(t), pos(bd)),
            ExprView::Pi(n, t, bd, bi) => (ExprKind::Pi, bi as u8, n.0, pos(t), pos(bd)),
            v => panic!("not a test term: {v:?}"),
        };
        RawExpr {
            kind,
            bits,
            a,
            b,
            c,
            d: 0,
        }
    }

    /// Writes `raws` at ids `lo..` of a store in bulk mode.
    fn write_raws(s: &Store, lo: u32, raws: &[RawExpr]) {
        for (i, &x) in raws.iter().enumerate() {
            // SAFETY: bulk mode: the tests write each id once, from one thread, and
            // read or publish it only after writing it.
            unsafe { s.bulk_write_expr(lo + i as u32, x) };
        }
    }

    /// Bulk-loads the reference terms (and `extra` raw nodes after them) into a fresh
    /// store, with or without a contiguous block.
    fn bulk(reserve: bool, extra: &[RawExpr]) -> (Store, Result<(), String>) {
        let r = Store::new();
        let terms = reference(&r);
        let pos = |e: ExprId| terms.iter().position(|&t| t == e).expect("earlier term") as u32;
        let s = Store::new();
        atoms(&s);
        let n = (terms.len() + extra.len()) as u32;
        if reserve {
            s.reserve_exprs(n);
        }
        let raws: Vec<RawExpr> = terms.iter().map(|&e| raw_of(&r, e, &pos)).collect();
        write_raws(&s, 0, &raws);
        write_raws(&s, terms.len() as u32, extra);
        let res = s.bulk_finish_exprs(n, 2);
        (s, res)
    }

    #[test]
    fn bulk_matches_interning_with_and_without_a_block() {
        let r = Store::new();
        let terms = reference(&r);
        for reserve in [false, true] {
            let (s, res) = bulk(reserve, &[]);
            res.expect("bulk load");
            let n = terms.len() as u32;
            assert_eq!(s.data.exprs.contiguous(n).is_some(), reserve);
            for (i, &e) in terms.iter().enumerate() {
                let (want, got) = (r.expr(e), s.expr(ExprId(i as u32)));
                assert_eq!(
                    got.hash(),
                    want.hash(),
                    "hash of term {i} (reserve {reserve})"
                );
                assert_eq!(got.loose_bvar_range(), want.loose_bvar_range());
                assert_eq!(got.flags(), want.flags());
                assert_eq!(got.kind(), want.kind());
            }
        }
    }

    /// spec 014 FR5: building the expressions in several ranges, while later ones are
    /// still being written on another thread, gives the nodes of a single pass, with and
    /// without a contiguous block.
    #[test]
    fn bulk_in_ranges_matches_one_pass() {
        let r = Store::new();
        let terms = reference(&r);
        let pos = |e: ExprId| terms.iter().position(|&t| t == e).expect("earlier term") as u32;
        let raws: Vec<RawExpr> = terms.iter().map(|&e| raw_of(&r, e, &pos)).collect();
        let n = raws.len() as u32;
        for reserve in [false, true] {
            let (one, res) = bulk(reserve, &[]);
            res.expect("bulk load");
            for step in 1..=n {
                let s = Store::new();
                atoms(&s);
                if reserve {
                    s.reserve_exprs(n);
                }
                let (tx, rx) = std::sync::mpsc::channel::<(u32, u32)>();
                std::thread::scope(|sc| {
                    let (s, raws) = (&s, &raws);
                    sc.spawn(move || {
                        let mut lo = 0;
                        while lo < n {
                            let hi = (lo + step).min(n);
                            write_raws(s, lo, &raws[lo as usize..hi as usize]);
                            s.bulk_publish_exprs(hi);
                            tx.send((lo, hi)).expect("builder");
                            lo = hi;
                        }
                    });
                    for (lo, hi) in rx.iter() {
                        s.bulk_build_exprs(lo, hi).expect("build");
                    }
                });
                s.bulk_index_exprs_and_publish(n, 2).expect("index");
                for i in 0..n {
                    let (want, got) = (one.expr(ExprId(i)), s.expr(ExprId(i)));
                    assert_eq!(got.hash(), want.hash(), "term {i}, ranges of {step}");
                    assert_eq!(got.loose_bvar_range(), want.loose_bvar_range());
                    assert_eq!(got.flags(), want.flags());
                    assert_eq!(got.view(), want.view());
                }
            }
        }
    }

    /// spec 014 FR13: building the ranges on several threads (each range's ready
    /// expressions at once, the rest once the ranges before are built) gives the nodes of a
    /// single pass, for every range size, with and without a contiguous block.
    #[test]
    fn concurrent_ranges_match_one_pass() {
        let r = Store::new();
        let terms = reference(&r);
        let pos = |e: ExprId| terms.iter().position(|&t| t == e).expect("earlier term") as u32;
        let raws: Vec<RawExpr> = terms.iter().map(|&e| raw_of(&r, e, &pos)).collect();
        let n = raws.len() as u32;
        for reserve in [false, true] {
            let (one, res) = bulk(reserve, &[]);
            res.expect("bulk load");
            for step in 1..=n {
                let s = Store::new();
                atoms(&s);
                if reserve {
                    s.reserve_exprs(n);
                }
                write_raws(&s, 0, &raws);
                s.bulk_publish_exprs(n);
                let ranges: Vec<(u32, u32)> = (0..n)
                    .step_by(step as usize)
                    .map(|lo| (lo, (lo + step).min(n)))
                    .collect();
                let next = std::sync::atomic::AtomicUsize::new(0);
                std::thread::scope(|sc| {
                    for _ in 0..3 {
                        let (s, ranges, next) = (&s, &ranges, &next);
                        sc.spawn(move || {
                            loop {
                                let k = next.fetch_add(1, Ordering::Relaxed);
                                let Some(&(lo, hi)) = ranges.get(k) else {
                                    break;
                                };
                                let rest = s.bulk_build_exprs_ready(lo, hi).expect("build");
                                while s.bulk_built() < lo {
                                    std::thread::yield_now();
                                }
                                s.bulk_build_exprs_rest(lo, hi, &rest).expect("rest");
                            }
                        });
                    }
                });
                assert_eq!(s.bulk_built(), n);
                s.bulk_index_exprs_and_publish(n, 2).expect("index");
                for i in 0..n {
                    let (want, got) = (one.expr(ExprId(i)), s.expr(ExprId(i)));
                    assert_eq!(got.hash(), want.hash(), "term {i}, ranges of {step}");
                    assert_eq!(got.loose_bvar_range(), want.loose_bvar_range());
                    assert_eq!(got.flags(), want.flags());
                    assert_eq!(got.support_mask(), want.support_mask());
                    assert_eq!(got.view(), want.view());
                }
            }
        }
    }

    /// spec 014 FR5: an expression referring to an id of a later range is rejected.
    #[test]
    fn bulk_in_ranges_rejects_a_forward_reference() {
        let r = Store::new();
        let terms = reference(&r);
        let pos = |e: ExprId| terms.iter().position(|&t| t == e).expect("earlier term") as u32;
        let m = terms.len() as u32;
        let sort = terms
            .iter()
            .copied()
            .find(|&e| r.expr(e).kind() == ExprKind::Sort)
            .expect("a sort");
        // `m` applies `m + 1`, defined in the next range.
        let app = RawExpr {
            kind: ExprKind::App,
            bits: 0,
            a: m + 1,
            b: 0,
            c: 0,
            d: 0,
        };
        let later = raw_of(&r, sort, &pos);
        for reserve in [false, true] {
            let s = Store::new();
            atoms(&s);
            if reserve {
                s.reserve_exprs(m + 2);
            }
            let raws: Vec<RawExpr> = terms.iter().map(|&e| raw_of(&r, e, &pos)).collect();
            write_raws(&s, 0, &raws);
            write_raws(&s, m, &[app]);
            s.bulk_publish_exprs(m + 1);
            s.bulk_build_exprs(0, m).expect("earlier range");
            let e = s
                .bulk_build_exprs(m, m + 1)
                .expect_err("a forward reference");
            assert!(e.contains("later expression"), "{e}");
            // Id `m + 1` is not published yet.
            write_raws(&s, m + 1, &[later]);
        }
    }

    #[test]
    fn bulk_reports_a_duplicate_in_debug_builds() {
        // The application `Nat #0` again, at a new id.
        let r = Store::new();
        let terms = reference(&r);
        let pos = |e: ExprId| terms.iter().position(|&t| t == e).expect("earlier term") as u32;
        let app = terms
            .iter()
            .copied()
            .find(|&e| matches!(r.expr(e).view(), ExprView::App(f, _) if r.expr(f).kind() == ExprKind::Const))
            .expect("an application of the constant");
        let dup = raw_of(&r, app, &pos);
        for reserve in [false, true] {
            let (_, res) = bulk(reserve, &[dup]);
            if cfg!(debug_assertions) {
                let e = res.expect_err("a duplicate");
                assert!(e.contains("identical"), "{e}");
            }
        }
    }
}

/// The expressions a concurrent build's first pass leaves for later
/// ([`Store::bulk_build_exprs_ready`]).
struct Left {
    lo: u32,
    /// One bit for each expression of the range: left.
    pending: Vec<u64>,
    rest: Vec<u32>,
}

impl Left {
    /// Whether child `k` of an expression of the range is not built: before the range and
    /// not below `ready` (the built bound), or in the range and left. A child that is not an
    /// earlier id is the build's to report.
    #[inline(always)]
    fn waits(&self, k: u32, ready: u32) -> bool {
        if k < self.lo {
            return k >= ready;
        }
        let i = (k - self.lo) as usize;
        self.pending
            .get(i / 64)
            .is_some_and(|w| w >> (i % 64) & 1 != 0)
    }

    fn leave(&mut self, id: u32) {
        let i = (id - self.lo) as usize;
        self.pending[i / 64] |= 1 << (i % 64);
        self.rest.push(id);
    }
}

/// The children of expression `id`'s raw node, and an error unless it is written and they are
/// earlier ids.
#[inline(always)]
fn kids_of(raw: &ExprNode, id: u32) -> Result<([u32; 3], usize), String> {
    if raw.kind == ExprKind::Hole {
        return Err(format!("expression {id} is missing"));
    }
    let (kids, n): ([u32; 3], usize) = match raw.kind {
        ExprKind::App => ([raw.a, raw.b, 0], 2),
        ExprKind::Lam | ExprKind::Pi => ([raw.b, raw.c, 0], 2),
        ExprKind::Let => ([raw.b, raw.c, raw.d], 3),
        ExprKind::Proj => ([raw.c, 0, 0], 1),
        ExprKind::MData => ([raw.b, 0, 0], 1),
        _ => ([0, 0, 0], 0),
    };
    if kids[..n].iter().any(|&k| k >= id) {
        return Err(format!("expression {id} refers to a later expression"));
    }
    Ok((kids, n))
}
