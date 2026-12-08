//! Bulk loading: writing expressions at ids chosen by the caller, then computing their
//! cached data and index entries in one pass. Used by the export reader, whose files
//! already number every expression densely and uniquely.

use crate::ids::*;
use crate::node::{ExprKind, ExprNode};
use crate::store::{K_EXPR, Store, shard_of};
use crate::terms::Env;
use std::sync::atomic::Ordering;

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
        for id in 0..n {
            let Some(&raw) = self.data.exprs.try_get(id) else {
                return Err(format!("expression {id} is missing"));
            };
            if raw.kind == ExprKind::Hole {
                return Err(format!("expression {id} is missing"));
            }
            let kids: [u32; 3] = match raw.kind {
                ExprKind::App => [raw.a, raw.b, 0],
                ExprKind::Lam | ExprKind::Pi => [raw.b, raw.c, 0],
                ExprKind::Let => [raw.b, raw.c, raw.d],
                ExprKind::Proj => [raw.c, 0, 0],
                ExprKind::MData => [raw.b, 0, 0],
                _ => [0, 0, 0],
            };
            let nkids = match raw.kind {
                ExprKind::App | ExprKind::Lam | ExprKind::Pi => 2,
                ExprKind::Let => 3,
                ExprKind::Proj | ExprKind::MData => 1,
                _ => 0,
            };
            if kids[..nkids].iter().any(|&k| k >= id) {
                return Err(format!("expression {id} refers to a later expression"));
            }
            let node = ExprNode::build(raw.view(), &env);
            self.data.exprs.write(id, node);
        }
        self.bulk_index_exprs(n, threads.max(1))?;
        self.data.next[K_EXPR].store(n, Ordering::Release);
        Ok(())
    }

    fn bulk_index_exprs(&self, n: u32, threads: usize) -> Result<(), String> {
        let shards = &self.index[K_EXPR];
        let nshards = shards.len();
        let exprs = &self.data.exprs;
        // Partition ids by shard, one bucket list per thread.
        let per = n.div_ceil(threads as u32).max(1);
        let buckets: Vec<Vec<Vec<u32>>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads as u32)
                .map(|t| {
                    s.spawn(move || {
                        let mut b: Vec<Vec<u32>> = vec![Vec::new(); nshards];
                        let start = t * per;
                        let end = (start + per).min(n);
                        for id in start..end {
                            b[shard_of(exprs.get(id).hash)].push(id);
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
                                for &id in &b[sh] {
                                    let node = exprs.get(id);
                                    if let Some(&other) =
                                        table.find(node.hash, |&o| exprs.get(o).same(node))
                                    {
                                        return Some(format!(
                                            "expressions {other} and {id} are identical"
                                        ));
                                    }
                                    table.insert_unique(node.hash, id, |&o| exprs.get(o).hash);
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
