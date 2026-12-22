//! Bulk loading: writing expressions at ids chosen by the caller, then computing their
//! cached data and index entries in one pass. Used by the export reader, whose files
//! already number every expression densely and uniquely.

use crate::ids::*;
use crate::node::{Cold, ExprKind, ExprNode, NodeEnv};
use crate::store::{K_EXPR, Store, shard_of};
use crate::terms::Env;
use hashbrown::HashTable;
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

/// The store's data with expressions read straight from its contiguous block.
struct FlatEnv<'a> {
    env: Env<'a, crate::store::Data>,
    base: *const ExprNode,
}

impl NodeEnv for FlatEnv<'_> {
    #[inline(always)]
    fn e(&self, e: ExprId) -> ExprNode {
        // SAFETY: `bulk_finish_exprs` only builds nodes whose children are earlier
        // ids, inside the block.
        unsafe { *self.base.add(e.0 as usize) }
    }
    #[inline(always)]
    fn level_info(&self, l: LevelId) -> (u64, u8) {
        self.env.level_info(l)
    }
    #[inline(always)]
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.env.levels_info(ls)
    }
}

/// The fields of an expression node without its cached data (loose bound variables, flags).
/// Children, names, levels and literals are store ids. A bulk load keeps no binder name or info
/// (of a `Lam`, a `Pi` or a `let`): read back, they are anonymous and the default (spec 014
/// DEC-20).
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

/// A bulk load's expression writes, safe for the loader to make (spec 003 DEC-4: the export
/// reader's, which had unsafe code of its own): each id is claimed by one [`BulkWriter`]
/// (a bitmap of claims); the ids a writer claimed are handed over as one range ([`Held`]) when
/// they are all of a range; a range is read and rewritten only by whoever holds it (it moves
/// between threads with the work); and ranges are published in id order
/// ([`BulkExprs::publish`]), after which nothing writes them and the store's builders read them
/// (they read published ids only).
pub struct BulkExprs<'s> {
    store: &'s Store,
    /// Ids below this can be claimed.
    bound: u64,
    /// One bit per id: claimed by a writer.
    claims: Box<[AtomicU64]>,
    /// The ids below this are published, and those of the file's part from its first
    /// (spec 014 FR26, [`Store::reserve_exprs_backing_from`]) below the second.
    published: AtomicU32,
    published_file: AtomicU32,
    /// The store keeps binder names and infos.
    binders: bool,
}

impl BulkExprs<'_> {
    /// What the store keeps of the cold fields `c` of a node of kind `kind`: all of them, or,
    /// without binder names, neither a binder's name nor its info (spec 014 DEC-20).
    fn kept(&self, kind: ExprKind, c: Cold) -> Cold {
        match kind {
            ExprKind::Lam | ExprKind::Pi if !self.binders => Cold::default(),
            ExprKind::Let if !self.binders => Cold::let_(NameId::ANONYMOUS, ExprId(c.y)),
            _ => c,
        }
    }
}

impl Store {
    /// Starts a bulk load of the expressions of a store that holds none: ids below `bound`
    /// (at most the local bit) can be claimed ([`BulkExprs::writer`]). With `binders` unset, the
    /// store keeps no binder name or info (of a `Lam`, a `Pi` or a `let`: they read back
    /// anonymous and the default, spec 014 DEC-20).
    pub fn bulk_exprs(&self, bound: u64, binders: bool) -> BulkExprs<'_> {
        assert!(
            bound <= u64::from(LOCAL_BIT),
            "expression ids reach the local bit"
        );
        self.data.bulk_binders.store(binders, Ordering::Relaxed);
        BulkExprs {
            store: self,
            bound,
            claims: (0..bound.div_ceil(64)).map(|_| AtomicU64::new(0)).collect(),
            published: AtomicU32::new(0),
            published_file: AtomicU32::new(self.data.bulk_written_file.load(Ordering::Relaxed)),
            binders,
        }
    }
}

impl<'s> BulkExprs<'s> {
    /// A writer for one thread's records ([`BulkWriter::claim_write`]).
    pub fn writer(&self) -> BulkWriter<'_> {
        BulkWriter {
            bulk: self,
            lo: Cell::new(u32::MAX),
            hi: Cell::new(0),
            count: Cell::new(0),
            colds: RefCell::new(Vec::new()),
        }
    }

    /// Publishes the ids `held` holds, the next ones in id order of their part (the held
    /// expressions', or the file's, spec 014 FR26; false, publishing nothing, otherwise):
    /// nothing writes them any more, and the store's builders can read them (a Release store,
    /// [`Store::bulk_build_exprs`]).
    pub fn publish(&self, held: Held<'_>) -> bool {
        let published = if held.lo >= self.store.data.file_from.load(Ordering::Relaxed) {
            &self.published_file
        } else {
            &self.published
        };
        if published
            .compare_exchange(held.lo, held.hi, Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return false;
        }
        // The cold fields of the range, before its ids are published to the builders (not what a
        // loader kept on other nodes until it rewrote them).
        let exprs = &self.store.data.exprs;
        let mut colds = held
            .colds
            .iter()
            .filter(|&&(id, _)| exprs.try_get(id).is_some_and(ExprNode::has_cold))
            .copied()
            .peekable();
        if colds.peek().is_some() {
            self.store
                .data
                .bulk_colds
                .write()
                .unwrap_or_else(|p| p.into_inner())
                .extend(colds);
        }
        self.store.bulk_publish_exprs(held.hi);
        true
    }

    /// The ids below this are published.
    pub fn published(&self) -> u32 {
        self.published.load(Ordering::Acquire)
    }
}

/// One thread's writes ([`BulkExprs::writer`]): the ids it claimed, which
/// [`BulkWriter::finish`] hands over.
pub struct BulkWriter<'b> {
    bulk: &'b BulkExprs<'b>,
    /// The least id claimed (`u32::MAX`: none).
    lo: Cell<u32>,
    /// One past the greatest id claimed.
    hi: Cell<u32>,
    /// How many ids were claimed.
    count: Cell<u32>,
    /// The cold fields of the expressions written (`let`s and projections), by id.
    colds: RefCell<Vec<(u32, Cold)>>,
}

impl<'b> BulkWriter<'b> {
    /// Claims `id` and writes the expression `r` there: false, writing nothing, if a writer
    /// claimed it before or it is past the bound.
    #[inline(always)]
    pub fn claim_write(&self, id: u64, r: RawExpr) -> bool {
        if id >= self.bulk.bound {
            return false;
        }
        let bit = 1u64 << (id & 63);
        let Some(w) = self.bulk.claims.get((id >> 6) as usize) else {
            return false;
        };
        if w.fetch_or(bit, Ordering::Relaxed) & bit != 0 {
            return false;
        }
        // Below the bound, so below the local bit.
        let id = id as u32;
        let (node, cold) = split_raw(&r);
        self.bulk.store.bulk_write_expr(id, node);
        let cold = self.bulk.kept(node.kind(), cold);
        if cold != Cold::default() {
            self.colds.borrow_mut().push((id, cold));
        }
        self.lo.set(self.lo.get().min(id));
        self.hi.set(self.hi.get().max(id + 1));
        self.count.set(self.count.get() + 1);
        true
    }

    /// Claims the ids `first..first + run.len()` and writes the expressions `run` gives there:
    /// each an application (a function and an argument, store ids) or, when the store keeps no
    /// binder names ([`Store::bulk_exprs`]), a binder (`Lam` or `Pi`: its type and body, the
    /// node [`Self::claim_write`] writes for it); false if an id was claimed before or is past the
    /// bound (some of the run's ids may then be claimed and written: the bulk load is given up,
    /// as for any claim refused). For runs of application and binder records, nineteen in twenty
    /// of an export's lines: their ids are claimed a word of the bitmap at a time.
    pub fn claim_write_run(&self, first: u64, run: &[(ExprKind, u32, u32)]) -> bool {
        debug_assert!(run.iter().all(|&(k, _, _)| k == ExprKind::App
            || (!self.bulk.binders && matches!(k, ExprKind::Lam | ExprKind::Pi))));
        let n = run.len() as u64;
        if n == 0 {
            return true;
        }
        if first.saturating_add(n) > self.bulk.bound {
            return false;
        }
        let end = first + n;
        let mut at = first;
        while at < end {
            let word = (at >> 6) as usize;
            let lo_bit = at & 63;
            let hi_bit = (end - (at & !63)).min(64);
            let mask = if hi_bit == 64 {
                u64::MAX << lo_bit
            } else {
                ((1u64 << hi_bit) - 1) & (u64::MAX << lo_bit)
            };
            let Some(w) = self.bulk.claims.get(word) else {
                return false;
            };
            if w.fetch_or(mask, Ordering::Relaxed) & mask != 0 {
                return false;
            }
            at = (at | 63) + 1;
        }
        // Below the bound, so below the local bit.
        self.bulk.store.data.exprs.write_run(
            first as u32,
            run.iter()
                .map(|&(kind, a, b)| ExprNode::raw(kind, false, a, b)),
        );
        // Below the bound, so below the local bit.
        let (first, end) = (first as u32, end as u32);
        self.lo.set(self.lo.get().min(first));
        self.hi.set(self.hi.get().max(end));
        self.count.set(self.count.get() + n as u32);
        true
    }

    /// The ids this writer claimed, held by the caller: `Ok(None)` when it claimed none, and
    /// `Err` with their span when they are not all of it (another writer claimed some ids in
    /// between).
    pub fn finish(self) -> Result<Option<Held<'b>>, std::ops::Range<u32>> {
        let (lo, hi, n) = (self.lo.get(), self.hi.get(), self.count.get());
        if n == 0 {
            return Ok(None);
        }
        if hi - lo != n {
            return Err(lo..hi);
        }
        let mut colds = self.colds.take();
        colds.sort_unstable_by_key(|&(id, _)| id);
        Ok(Some(Held {
            bulk: self.bulk,
            lo,
            hi,
            colds,
            at: std::cell::Cell::new(0),
        }))
    }
}

/// The ids `lo..hi`, each claimed and written by the writer that handed them over
/// ([`BulkWriter::finish`]): read and rewritten only through this, which moves between threads
/// with the work, until published ([`BulkExprs::publish`]).
pub struct Held<'b> {
    bulk: &'b BulkExprs<'b>,
    lo: u32,
    hi: u32,
    /// The cold fields of the expressions held (`let`s and projections), in id order.
    colds: Vec<(u32, Cold)>,
    /// Where in `colds` the last lookup ended ([`Held::find`]).
    at: std::cell::Cell<usize>,
}

impl Held<'_> {
    /// The ids held.
    pub fn range(&self) -> std::ops::Range<u32> {
        self.lo..self.hi
    }

    /// `colds.binary_search_by_key(&id, ..)`, from where the last lookup ended when `id` is
    /// there or just after (expressions are read and written again in id order: a fix-up pass).
    #[inline]
    fn find(&self, id: u32) -> Result<usize, usize> {
        let k = self.at.get();
        let key = |k: usize| self.colds.get(k).map(|&(i, _)| i);
        let found = match key(k) {
            Some(i) if i == id => Ok(k),
            Some(i) if i < id => match key(k + 1) {
                Some(j) if j == id => Ok(k + 1),
                Some(j) if j > id => Err(k + 1),
                None => Err(k + 1),
                Some(_) => self.colds.binary_search_by_key(&id, |&(i, _)| i),
            },
            _ => self.colds.binary_search_by_key(&id, |&(i, _)| i),
        };
        if let Ok(k) | Err(k) = found {
            self.at.set(k);
        }
        found
    }

    /// The raw fields of expression `id` (held).
    pub fn read(&self, id: u32) -> RawExpr {
        assert!(self.range().contains(&id), "expression {id} is not held");
        let cold = match self.find(id) {
            Ok(k) => self.colds[k].1,
            Err(_) => Cold::default(),
        };
        join_raw(&self.bulk.store.bulk_read_expr(id), cold)
    }

    /// Rewrites expression `id` (held).
    pub fn write(&mut self, id: u32, r: RawExpr) {
        assert!(self.range().contains(&id), "expression {id} is not held");
        let (node, cold) = split_raw(&r);
        self.bulk.store.bulk_write_expr(id, node);
        let cold = self.bulk.kept(node.kind(), cold);
        match self.find(id) {
            Ok(k) => self.colds[k].1 = cold,
            Err(k) if cold != Cold::default() => self.colds.insert(k, (id, cold)),
            Err(_) => {}
        }
    }
}

impl Store {
    /// Writes the raw node of expression `id` ([`split_raw`]), which the caller holds: claimed
    /// by one [`BulkWriter`] and not published, or held by one [`Held`].
    #[inline]
    fn bulk_write_expr(&self, id: u32, n: ExprNode) {
        assert!(id < LOCAL_BIT, "expression id too large");
        self.data.exprs.write(id, n);
    }

    /// Reads back the raw node of expression `id` (a hole if never written), which the caller
    /// holds ([`Held`]).
    fn bulk_read_expr(&self, id: u32) -> ExprNode {
        self.data.exprs.try_get(id).copied().unwrap_or_default()
    }

    /// Finishes a bulk load of the expressions `0..n`: checks that every id is written
    /// and refers only to smaller ids, computes the cached data in id order and builds
    /// the hash index on `threads` threads. Fails if a check fails or if two
    /// expressions are identical (the store then must not be used).
    #[cfg(test)]
    pub(crate) fn bulk_finish_exprs(&self, n: u32, threads: usize) -> Result<(), String> {
        self.bulk_publish_exprs(n);
        self.bulk_build_exprs(0, n)?;
        self.bulk_index_exprs_and_publish(n, threads)
    }

    /// Declares the expressions below `hi` written: no thread writes them any more. A
    /// loader that builds expressions while others are still being written calls this
    /// after its last write to them (a Release store, which [`Store::bulk_build_exprs`]
    /// pairs with an Acquire load).
    pub(crate) fn bulk_publish_exprs(&self, hi: u32) {
        // The held part's ids are at most the file's first (spec 014 FR26).
        if hi > self.data.file_from.load(Ordering::Relaxed) {
            self.data.bulk_written_file.fetch_max(hi, Ordering::Release);
        } else {
            self.data.bulk_written.fetch_max(hi, Ordering::Release);
        }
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
        // spec 014 FR26: a range of the file's part has children of both parts.
        let from = self.data.file_from.load(Ordering::Relaxed);
        let in_file = lo >= from;
        let mut left = Left {
            lo,
            pending: vec![0u64; (hi - lo).div_ceil(64) as usize],
            rest: Vec::new(),
            from: if in_file { from } else { u32::MAX },
            held: 0,
        };
        let mut at = lo;
        while at < hi {
            let held = self.data.bulk_built.load(Ordering::Acquire);
            left.held = held;
            let (ready, before) = if in_file {
                let file = self.data.bulk_built_file.load(Ordering::Acquire);
                (file, file >= lo && held >= from)
            } else {
                (held, held >= lo)
            };
            if before {
                // The ranges before are built: what is left of this one is built in id
                // order, the expressions left so far first (they are all before `at`).
                self.build_ids(left.rest.iter().copied(), hi, block)?;
                self.build_ids(at..hi, hi, block)?;
                return Ok(Vec::new());
            }
            // A block at a time, in one pass: an expression with a child before the range and
            // not built, or left, is left; the others are built.
            let end = (at + 4096).min(hi);
            self.build_ids_with::<true>(at..end, hi, block, ready, &mut left)?;
            at = end;
        }
        Ok(left.rest)
    }

    /// The second pass of a concurrent build: computes the cached data of `rest`, the first
    /// pass's result for `lo..hi`, and raises the built bound to `hi`. Every expression below
    /// `lo` must be built (the built bound is `lo`: the caller waits for the ranges before).
    pub fn bulk_build_exprs_rest(&self, lo: u32, hi: u32, rest: &[u32]) -> Result<(), String> {
        let block = self.expr_block(hi);
        // spec 014 FR26: a range of the file's part follows its part's ranges, and the caller
        // waits for the held ranges its children are in too.
        let bound = if lo >= self.data.file_from.load(Ordering::Relaxed) {
            &self.data.bulk_built_file
        } else {
            &self.data.bulk_built
        };
        let built = bound.load(Ordering::Acquire);
        assert_eq!(lo, built, "the ranges before must be built");
        self.build_ids(rest.iter().copied(), hi, block)?;
        bound.store(hi, Ordering::Release);
        Ok(())
    }

    /// The expressions below this bound are built (an Acquire load: their cached data can be
    /// read); with a file's part (spec 014 FR26), the held part's.
    pub fn bulk_built(&self) -> u32 {
        self.data.bulk_built.load(Ordering::Acquire)
    }

    /// spec 014 FR26: the expressions of the file's part from its first below this bound are
    /// built ([`Store::bulk_built`] for the held part's).
    pub fn bulk_built_file(&self) -> u32 {
        self.data.bulk_built_file.load(Ordering::Acquire)
    }

    /// The expressions below this bound are built, both parts: the file's once the held part
    /// is all built.
    pub(crate) fn bulk_built_all(&self) -> u32 {
        let held = self.data.bulk_built.load(Ordering::Acquire);
        let from = self.data.file_from.load(Ordering::Relaxed);
        if held < from {
            held
        } else {
            self.data.bulk_built_file.load(Ordering::Acquire)
        }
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
        let written = if lo >= self.data.file_from.load(Ordering::Relaxed) {
            self.data.bulk_written_file.load(Ordering::Acquire)
        } else {
            self.data.bulk_written.load(Ordering::Acquire)
        };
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
        let mut none = Left {
            lo: 0,
            pending: Vec::new(),
            rest: Vec::new(),
            from: u32::MAX,
            held: 0,
        };
        self.build_ids_with::<false>(ids, hi, block, 0, &mut none)
    }

    /// [`Store::build_ids`]; with `READY` (the first pass of a concurrent build), an
    /// expression with a child that is not built (`left.waits`, `ready` the built bound) is
    /// left (`left.leave`) rather than built.
    fn build_ids_with<const READY: bool>(
        &self,
        ids: impl Iterator<Item = u32>,
        hi: u32,
        block: Option<(*const ExprNode, usize)>,
        ready: u32,
        left: &mut Left,
    ) -> Result<(), String> {
        let env = Env(&self.data);
        let mut leaves = Vec::new();
        // The cold fields of a `let` (its body, a child) and of a projection, written by the
        // writers before the ids were published.
        let colds = self
            .data
            .bulk_colds
            .read()
            .unwrap_or_else(|p| p.into_inner());
        let cold = |id: u32| colds.get(&id).copied().unwrap_or_default();
        if let Some((base, _)) = block {
            // One contiguous block (`Store::reserve_exprs`): nodes are read and written
            // in place, and children are read directly. (Prefetching the children of a node
            // a little ahead cost 2.3 G instructions on Mathlib's export for no measured
            // time: the builder keeps up with the parsers.)
            let flat = FlatEnv { env, base };
            let base = base.cast_mut();
            for id in ids {
                debug_assert!(id < hi, "expression {id} is past the range");
                // SAFETY: `id < hi`, inside the block. Its writers are done (the Acquire
                // load of `bulk_build_check`), and until `bulk_index_exprs_and_publish` only
                // the thread building its range reads and writes it; its children are read
                // once built (after the Acquire loads of the built bound, or this thread's
                // own writes).
                let raw = unsafe { *base.add(id as usize) };
                let kind = raw.kind();
                // An application (nine nodes in ten) and a binder (one in eight) are built
                // without a view in between.
                let node = if kind == ExprKind::App || kind == ExprKind::Lam || kind == ExprKind::Pi
                {
                    if raw.a.max(raw.b) >= id {
                        return Err(format!("expression {id} refers to a later expression"));
                    }
                    if READY && (left.waits_now(raw.a, ready) || left.waits_now(raw.b, ready)) {
                        left.leave(id);
                        continue;
                    }
                    if kind == ExprKind::App {
                        ExprNode::build_app(ExprId(raw.a), ExprId(raw.b), &flat)
                    } else {
                        ExprNode::build_binder(kind, ExprId(raw.a), ExprId(raw.b), &flat)
                    }
                } else {
                    // Any other node (one in twenty) out of line, so that the loop's registers
                    // stay the applications' and binders'.
                    match build_other::<READY>(id, &cold, &flat, &mut leaves, left, ready)? {
                        Some(node) => node,
                        None => continue,
                    }
                };
                // SAFETY: as above.
                unsafe { base.add(id as usize).write(node) };
            }
        } else {
            for id in ids {
                let Some(&raw) = self.data.exprs.try_get(id) else {
                    return Err(format!("expression {id} is missing"));
                };
                let c = if raw.has_cold() {
                    cold(id)
                } else {
                    Cold::default()
                };
                let (kids, n) = kids_of(&raw, c, id)?;
                if READY && kids[..n].iter().any(|&k| left.waits_now(k, ready)) {
                    left.leave(id);
                    continue;
                }
                if raw.kind().is_leaf() {
                    leaves.push(id);
                }
                let node = ExprNode::build(raw.view(c), &env).0;
                self.data.exprs.write(id, node);
            }
        }
        // spec 014 FR26: not those kept in a file.
        let file_from = self.data.file_from.load(Ordering::Relaxed);
        if leaves.last().is_some_and(|&id| id >= file_from) {
            leaves.retain(|&id| id < file_from);
        }
        if !leaves.is_empty() {
            self.data
                .bulk_leaves
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .extend(leaves);
        }
        Ok(())
    }

    /// Ends a bulk load of the expressions `0..n`, all built ([`Store::bulk_build_exprs`]),
    /// without indexing them: the store must then be frozen with
    /// [`Store::freeze_deferring_expr_index`], which indexes their leaves later.
    pub fn bulk_publish_exprs_unindexed(&self, n: u32) {
        let built = self.bulk_built_all();
        assert_eq!(built, n, "expressions {built}..{n} are not built");
        self.data.next[K_EXPR].store(n, Ordering::Release);
    }

    /// Ends a bulk load of the expressions `0..n`, all built ([`Store::bulk_build_exprs`]):
    /// builds the hash index on `threads` threads (failing if two expressions are
    /// identical; the store then must not be used) and makes the expressions visible.
    pub fn bulk_index_exprs_and_publish(&self, n: u32, threads: usize) -> Result<(), String> {
        let built = self.bulk_built_all();
        assert_eq!(built, n, "expressions {built}..{n} are not built");
        self.bulk_index_exprs(n, threads.max(1))?;
        self.data.next[K_EXPR].store(n, Ordering::Release);
        Ok(())
    }

    fn bulk_index_exprs(&self, n: u32, threads: usize) -> Result<(), String> {
        let shards = &self.index[K_EXPR];
        let nshards = shards.len();
        let data = &self.data;
        let exprs = &self.data.exprs;
        // Partition ids by shard, one bucket list per thread, each id with its hash: the
        // inserts then read the buckets in order rather than the nodes (one shard's ids
        // are about a shard count apart, so each node read would miss the caches).
        let per = n.div_ceil(threads as u32).max(1);
        let buckets: Vec<Vec<Vec<[u32; 3]>>> = slean_base::sync::scope(|s| {
            let hs: Vec<_> = (0..threads as u32)
                .map(|t| {
                    s.spawn(move || {
                        let mut b: Vec<Vec<[u32; 3]>> = vec![Vec::new(); nshards];
                        let start = t * per;
                        let end = (start + per).min(n);
                        for id in start..end {
                            let h = exprs.get(id).hash_cold(|| data.cold(id));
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
        let dup: Vec<Option<String>> = slean_base::sync::scope(|s| {
            let hs: Vec<_> = (0..threads)
                .map(|t| {
                    s.spawn(move || {
                        let mut sh = t;
                        while sh < nshards {
                            let mut table = shards[sh].lock();
                            let total: usize = buckets.iter().map(|b| b[sh].len()).sum();
                            table.reserve(total, |&id| exprs.get(id).hash_cold(|| data.cold(id)));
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
                                        && let cold = data.cold(id)
                                        && let Some(&other) = table.find(hash, |&o| {
                                            exprs.get(o).same(|| data.cold(o), node, cold)
                                        })
                                    {
                                        return Some(format!(
                                            "expressions {other} and {id} are identical"
                                        ));
                                    }
                                    table.insert_unique(hash, id, |&o| {
                                        exprs.get(o).hash_cold(|| data.cold(o))
                                    });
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

/// The first and the end of thread `t`'s part of the ids `0..n` split into `threads` parts.
fn part(t: usize, n: u32, threads: usize) -> (u32, u32) {
    let per = u64::from(n).div_ceil(threads as u64).max(1);
    let start = (t as u64 * per).min(u64::from(n));
    (start as u32, (start + per).min(u64::from(n)) as u32)
}

/// The leaves among the expressions `0..n` of `store` ([`ExprKind::is_leaf`]: variables,
/// sorts, constants, literals) by hash: the deferred index of
/// [`Store::freeze_deferring_expr_index`] (spec 014 DEC-15). `threads` threads find them and
/// one table holds them (1.5 M of the arena Mathlib export's 107 M terms). Identical leaves are
/// both indexed (equality is structural, so a duplicate costs only sharing).
pub(crate) fn build_leaf_index(
    store: &crate::Frozen,
    d: &crate::store::DeferredIndex,
) -> HashTable<u32> {
    if let Some(ids) = &d.leaf_ids {
        let mut table = HashTable::with_capacity(ids.len());
        for &id in ids {
            let hash = store.data.exprs.get(id).hash();
            table.insert_unique(hash, id, |&o| store.data.exprs.get(o).hash());
        }
        return table;
    }
    let (n, threads) = (d.n, d.threads.max(1));
    let parts: Vec<Vec<(u64, u32)>> = slean_base::sync::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let (start, end) = part(t, n, threads);
                    // Read straight from the store's block when it has one.
                    let exprs = store.expr_table();
                    let mut leaves = Vec::new();
                    for id in start..end {
                        let e = exprs.get(ExprId(id));
                        if e.kind().is_leaf() {
                            leaves.push((e.hash(), id));
                        }
                    }
                    leaves
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("leaf thread"))
            .collect()
    });
    let mut table = HashTable::with_capacity(parts.iter().map(Vec::len).sum());
    for leaves in parts {
        for (hash, id) in leaves {
            table.insert_unique(hash, id, |&o| store.data.exprs.get(o).hash());
        }
    }
    table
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
        let (kind, bits, a, b, c) = match s.expr_view(e) {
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
            // The tests write each id once, from one thread, and read or publish it only
            // after writing it.
            let (node, cold) = split_raw(&x);
            s.bulk_write_expr(lo + i as u32, node);
            // What `BulkExprs::publish` keeps of the cold fields.
            let kept = match node.kind() {
                ExprKind::Let => Some(Cold::let_(NameId::ANONYMOUS, ExprId(cold.y))),
                ExprKind::Proj => Some(cold),
                _ => None,
            };
            if let Some(c) = kept {
                s.data
                    .bulk_colds
                    .write()
                    .unwrap_or_else(|p| p.into_inner())
                    .insert(lo + i as u32, c);
            }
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
                slean_base::sync::scope(|sc| {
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
                    assert_eq!(got.shape(), want.shape());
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
                slean_base::sync::scope(|sc| {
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
                    assert_eq!(got.shape(), want.shape());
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

    /// spec 003 FR2 (the export reader's writes without unsafe code): an id is claimed once; a
    /// writer hands over its ids only when they are all of one range; a held range is read and
    /// rewritten through its holder, published in id order, and then built like a range written
    /// one by one.
    #[test]
    fn bulk_writers_claim_hand_over_and_publish_in_order() {
        let r = Store::new();
        let terms = reference(&r);
        let pos = |e: ExprId| terms.iter().position(|&t| t == e).expect("earlier term") as u32;
        let raws: Vec<RawExpr> = terms.iter().map(|&e| raw_of(&r, e, &pos)).collect();
        let n = raws.len() as u32;
        assert!(n >= 3, "a reference with a few terms");
        let s = Store::new();
        atoms(&s);
        let bulk = s.bulk_exprs(u64::from(n) + 1, true);
        let mid = n / 2;
        // Two writers, the upper half written first, on another thread.
        let upper = slean_base::sync::scope(|sc| {
            sc.spawn(|| {
                let w = bulk.writer();
                for i in mid..n {
                    assert!(w.claim_write(u64::from(i), raws[i as usize]));
                }
                w.finish().expect("one range").expect("ids")
            })
            .join()
            .expect("writer")
        });
        let w = bulk.writer();
        assert!(!w.claim_write(u64::from(mid), raws[0]), "claimed before");
        assert!(!w.claim_write(u64::from(n) + 7, raws[0]), "past the bound");
        for i in 0..mid {
            assert!(w.claim_write(u64::from(i), raws[i as usize]));
        }
        let mut lower = w.finish().expect("one range").expect("ids");
        assert_eq!(lower.range(), 0..mid);
        assert_eq!(upper.range(), mid..n);
        // Rewritten through the holder (here, the same fields back).
        let x = lower.read(0);
        lower.write(0, x);
        assert!(bulk.writer().finish().expect("nothing claimed").is_none());
        // A writer whose ids leave a gap hands nothing over.
        let s2 = Store::new();
        let bulk2 = s2.bulk_exprs(8, true);
        let gap = bulk2.writer();
        assert!(gap.claim_write(1, raws[0]) && gap.claim_write(3, raws[0]));
        assert_eq!(gap.finish().err(), Some(1..4));
        // Published in id order only.
        assert!(!bulk.publish(upper), "not the next range");
        assert_eq!(bulk.published(), 0);
        assert!(bulk.publish(lower));
        s.bulk_build_exprs(0, mid).expect("build the lower half");
        assert_eq!(bulk.published(), mid);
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
            .find(|&e| matches!(r.expr_view(e), ExprView::App(f, _) if r.expr(f).kind() == ExprKind::Const))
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
    /// spec 014 FR26: for a range of the file's part, its first id (`u32::MAX` otherwise): a
    /// child below it is the held part's, built below `held` rather than below `ready`.
    from: u32,
    held: u32,
}

impl Left {
    /// Whether child `k` of an expression of the range is not built: before the range and
    /// not below `ready` (the built bound), or in the range and left. A child that is not an
    /// earlier id is the build's to report.
    #[inline(always)]
    fn waits(&self, k: u32, ready: u32) -> bool {
        if k < self.lo {
            return self.not_built(k, ready);
        }
        let i = (k - self.lo) as usize;
        self.pending
            .get(i / 64)
            .is_some_and(|w| w >> (i % 64) & 1 != 0)
    }

    /// [`Left::waits`], without reading the bits of the range while none is left.
    #[inline(always)]
    fn waits_now(&self, k: u32, ready: u32) -> bool {
        if self.rest.is_empty() {
            k < self.lo && self.not_built(k, ready)
        } else {
            self.waits(k, ready)
        }
    }

    /// Whether `k`, before the range, is not built: not below `ready`, or, a child of the held
    /// part in a range of the file's part, not below `held` (in a range of the held part, `held`
    /// is `ready`).
    #[inline(always)]
    fn not_built(&self, k: u32, ready: u32) -> bool {
        k >= if k < self.from { self.held } else { ready }
    }

    fn leave(&mut self, id: u32) {
        let i = (id - self.lo) as usize;
        self.pending[i / 64] |= 1 << (i % 64);
        self.rest.push(id);
    }
}

/// The node of expression `id`, its raw node in the flat block `flat` neither an application nor
/// a binder, its children there too ([`Store::build_ids_with`]); `None` when `READY` and a child
/// is not built (the expression is left).
#[inline(never)]
fn build_other<const READY: bool>(
    id: u32,
    cold: &impl Fn(u32) -> Cold,
    flat: &FlatEnv<'_>,
    leaves: &mut Vec<u32>,
    left: &mut Left,
    ready: u32,
) -> Result<Option<ExprNode>, String> {
    // Read again here, so that the caller's loop keeps it in registers.
    let raw = flat.e(ExprId(id));
    let c = if raw.has_cold() {
        cold(id)
    } else {
        Cold::default()
    };
    let (kids, n) = kids_of(&raw, c, id)?;
    if READY && kids[..n].iter().any(|&k| left.waits_now(k, ready)) {
        left.leave(id);
        return Ok(None);
    }
    if raw.kind().is_leaf() {
        leaves.push(id);
    }
    Ok(Some(ExprNode::build(raw.view(c), flat).0))
}

/// The children of expression `id`'s raw node, and an error unless it is written and they are
/// earlier ids.
#[inline(always)]
fn kids_of(raw: &ExprNode, cold: Cold, id: u32) -> Result<([u32; 3], usize), String> {
    let (kids, n): ([u32; 3], usize) = match raw.kind() {
        ExprKind::Hole => return Err(format!("expression {id} is missing")),
        ExprKind::App | ExprKind::Lam | ExprKind::Pi => ([raw.a, raw.b, 0], 2),
        ExprKind::Let => ([raw.a, raw.b, cold.y], 3),
        ExprKind::Proj | ExprKind::MData => ([raw.b, 0, 0], 1),
        _ => ([0, 0, 0], 0),
    };
    if kids[..n].iter().any(|&k| k >= id) {
        return Err(format!("expression {id} refers to a later expression"));
    }
    Ok((kids, n))
}

/// The raw node (kind and fields, its cached data left to the build) of `r`, and what else it
/// holds until it is published: its cold fields (a binder's name and info, a `let`'s name and
/// body, a projection's structure), or the third and fourth fields a loader keeps on a node
/// until it rewrites it (a constant's level list, a literal's bytes, by where its records hold
/// them).
fn split_raw(r: &RawExpr) -> (ExprNode, Cold) {
    const NONDEP: u8 = 1 << 2;
    const BIG_NAT: u8 = 1 << 3;
    let rest = Cold { x: r.c, y: r.d };
    match r.kind {
        ExprKind::Lam | ExprKind::Pi => (
            ExprNode::raw(r.kind, false, r.b, r.c),
            Cold::binder(NameId(r.a), BinderInfo::from_bits(r.bits)),
        ),
        ExprKind::Let => (
            ExprNode::raw(r.kind, r.bits & NONDEP != 0, r.b, r.c),
            Cold::let_(NameId(r.a), ExprId(r.d)),
        ),
        ExprKind::Proj => (
            ExprNode::raw(r.kind, false, r.b, r.c),
            Cold::proj(NameId(r.a)),
        ),
        ExprKind::NatLit => (ExprNode::raw(r.kind, r.bits & BIG_NAT != 0, r.a, r.b), rest),
        _ => (ExprNode::raw(r.kind, false, r.a, r.b), rest),
    }
}

/// The raw fields [`split_raw`] split into the raw node `n` and `c`.
fn join_raw(n: &ExprNode, c: Cold) -> RawExpr {
    let kind = n.kind();
    let (bits, a, b, cc, d) = match kind {
        ExprKind::Lam | ExprKind::Pi => (c.y as u8, c.x, n.a, n.b, 0),
        ExprKind::Let => (u8::from(n.let_nondep()) << 2, c.x, n.a, n.b, c.y),
        ExprKind::Proj => (0, c.x, n.a, n.b, 0),
        ExprKind::NatLit if matches!(n.shape(), crate::Shape::NatBig(_)) => {
            (1 << 3, n.a, n.b, c.x, c.y)
        }
        _ => (0, n.a, n.b, c.x, c.y),
    };
    RawExpr {
        kind,
        bits,
        a,
        b,
        c: cc,
        d,
    }
}
