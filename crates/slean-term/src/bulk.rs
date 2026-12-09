//! Bulk loading: writing expressions at ids chosen by the caller, then computing their
//! cached data and index entries in one pass. Used by the export reader, whose files
//! already number every expression densely and uniquely.

use crate::ids::*;
use crate::node::{ExprKind, ExprNode, NodeEnv};
use crate::store::{K_EXPR, Store, shard_of};
use crate::terms::Env;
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
    /// before, each id is written by one thread at a time, nothing reads an id written
    /// this way before [`Store::bulk_finish_exprs`] returns, and no builder interns
    /// expressions until then.
    pub unsafe fn bulk_write_expr(&self, id: u32, r: RawExpr) {
        assert!(id < LOCAL_BIT, "expression id too large");
        let n = ExprNode {
            kind: r.kind,
            bits: r.bits,
            flags: 0,
            lbr: 0,
            a: r.a,
            b: r.b,
            c: r.c,
            d: r.d,
            hash: 0,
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
        assert_eq!(
            self.data.len(K_EXPR),
            0,
            "bulk loading needs a store without expressions"
        );
        let env = Env(&self.data);
        // The children a node may have, and an error unless they are earlier ids.
        let kids_of = |raw: &ExprNode, id: u32| -> Result<(), String> {
            if raw.kind == ExprKind::Hole {
                return Err(format!("expression {id} is missing"));
            }
            let (kids, nkids): ([u32; 3], usize) = match raw.kind {
                ExprKind::App => ([raw.a, raw.b, 0], 2),
                ExprKind::Lam | ExprKind::Pi => ([raw.b, raw.c, 0], 2),
                ExprKind::Let => ([raw.b, raw.c, raw.d], 3),
                ExprKind::Proj => ([raw.c, 0, 0], 1),
                ExprKind::MData => ([raw.b, 0, 0], 1),
                _ => ([0, 0, 0], 0),
            };
            if kids[..nkids].iter().any(|&k| k >= id) {
                return Err(format!("expression {id} refers to a later expression"));
            }
            Ok(())
        };
        if let Some((base, _)) = self.data.exprs.contiguous(n) {
            // One contiguous block (`Store::reserve_exprs`): nodes are read and written
            // in place, children are read directly, and the children of a node a little
            // ahead are prefetched (the walk is sequential; its time goes to reading
            // children far behind).
            let flat = FlatEnv { env, base };
            let base = base.cast_mut();
            for id in 0..n {
                #[cfg(target_arch = "x86_64")]
                if id + PREFETCH_AHEAD < n {
                    // SAFETY: inside the block; a prefetch never faults.
                    unsafe { prefetch_kids(base, id + PREFETCH_AHEAD, n) };
                }
                // SAFETY: `id < n`, inside the block; in bulk mode this pass is the only
                // reader and writer of the block's nodes.
                let raw = unsafe { *base.add(id as usize) };
                kids_of(&raw, id)?;
                let node = ExprNode::build(raw.view(), &flat);
                // SAFETY: as above.
                unsafe { base.add(id as usize).write(node) };
            }
        } else {
            for id in 0..n {
                let Some(&raw) = self.data.exprs.try_get(id) else {
                    return Err(format!("expression {id} is missing"));
                };
                kids_of(&raw, id)?;
                let node = ExprNode::build(raw.view(), &env);
                self.data.exprs.write(id, node);
            }
        }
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
                            let h = exprs.get(id).hash;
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
                            table.reserve(total, |&id| exprs.get(id).hash);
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
                                    table.insert_unique(hash, id, |&o| exprs.get(o).hash);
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
        let mut push = |e: ExprId, out: &mut Vec<ExprId>| {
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
        for (i, &e) in terms.iter().enumerate() {
            // SAFETY: bulk mode: one thread, nothing reads before the finish.
            unsafe { s.bulk_write_expr(i as u32, raw_of(&r, e, &pos)) };
        }
        for (i, &x) in extra.iter().enumerate() {
            // SAFETY: as above.
            unsafe { s.bulk_write_expr((terms.len() + i) as u32, x) };
        }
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
