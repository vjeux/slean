//! spec 014 FR26: theorem proofs left out of the term store's memory (`ReadOptions::cold_proofs`).
//!
//! Most of an export's expressions are reachable only from theorems' values (Mathlib: 71% of
//! 113 M), which nothing reads after its theorem's check but a check that unfolds the
//! theorem. Once the reader has read every expression at its export id, [`held_exprs`] finds
//! those reachable from everything else (the types, the values of definitions and opaque
//! constants, the inductive blocks), and the store renumbers them from 0, densely in file order
//! ([`Remap`]), and the others after them, in file order too, in a file
//! ([`slean_term::Store::split_exprs_to_file`]): a theorem's own expressions are contiguous there,
//! and their pages leave memory once read ([`crate::ndjson::Export::slab`]).

use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, Shape, Store, Terms};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

/// The expressions the store holds: a bit per export id, and each one's store id (the number
/// of held expressions before it).
#[derive(Debug, Default)]
pub struct Remap {
    /// Each word of bits and the number of set bits before it, side by side (a lookup reads one
    /// cache line).
    words: Vec<(u64, u32)>,
    /// Export ids.
    total: u64,
    /// The number of set bits.
    held: u32,
}

impl Remap {
    fn new(bits: Vec<u64>, total: u64) -> Option<Remap> {
        let mut words = Vec::with_capacity(bits.len());
        let mut n: u64 = 0;
        for w in bits {
            words.push((w, u32::try_from(n).ok()?));
            n += u64::from(w.count_ones());
        }
        let held = u32::try_from(n).ok()?;
        Some(Remap { words, total, held })
    }

    /// Whether the store holds export id `id`.
    #[inline(always)]
    pub fn held(&self, id: u64) -> bool {
        id < self.total && self.words[(id / 64) as usize].0 >> (id % 64) & 1 == 1
    }

    /// The store id of export id `id` (held).
    #[inline(always)]
    pub fn rank(&self, id: u64) -> u32 {
        let (bits, before) = self.words[(id / 64) as usize];
        before + (bits & ((1u64 << (id % 64)) - 1)).count_ones()
    }

    /// The number of held expressions before export id `id` (at most [`Remap::total`]).
    pub fn held_before(&self, id: u64) -> u64 {
        if id >= self.total {
            u64::from(self.held_count())
        } else {
            u64::from(self.rank(id))
        }
    }

    /// The number of expressions the store holds.
    pub fn held_count(&self) -> u32 {
        self.held
    }

    /// The number of export ids.
    pub fn total(&self) -> u64 {
        self.total
    }

    /// The store id of export id `id`: its rank among the held ones, or the held ones' count
    /// and its rank among the others (the file's part, in file order).
    #[inline(always)]
    pub fn new_id(&self, id: u32) -> u32 {
        let (bits, before) = self.words[(id / 64) as usize];
        let b = id % 64;
        let r = before + (bits & ((1u64 << b) - 1)).count_ones();
        if bits >> b & 1 == 1 {
            r
        } else {
            self.held + id - r
        }
    }
}

/// How far back (in expression ids) an expression names one that the store then holds even if
/// only proofs reach it: one many later proofs share. In the file, each read of it faulted its
/// page back in (with the system's fault-around, 16 pages): on the arena Mathlib export, 2.1 M
/// such expressions (5.6 M with what they reach, 5% of the file's) were on 89% of the file's
/// pages, read back by the build of later expressions and by the check of later proofs.
const FAR: u64 = 1 << 16;

/// The expressions a store expression holds (export ids, `u32::MAX` for none).
#[inline(always)]
fn children(store: &Store, id: u32) -> [u32; 3] {
    const NONE: u32 = u32::MAX;
    let e = ExprId(id);
    match store.expr(e).shape() {
        Shape::App(f, a) => [f.0, a.0, NONE],
        Shape::Lam(t, b) | Shape::Pi(t, b) => [t.0, b.0, NONE],
        Shape::Let(t, v) => [t.0, v.0, store.let_body(e).0],
        Shape::Proj(_, x) | Shape::MData(_, x) => [x.0, NONE, NONE],
        _ => [NONE; 3],
    }
}

/// The held terms of a declaration (all but a theorem's value).
fn decl_roots(d: &ExportDecl, roots: &mut Vec<u32>) {
    let mut c = |c: &ConstantInfo| match c {
        ConstantInfo::Defn(v) => roots.extend([v.cval.ty.0, v.value.0]),
        ConstantInfo::Opaque(v) => roots.extend([v.cval.ty.0, v.value.0]),
        ConstantInfo::Rec(v) => {
            roots.push(v.cval.ty.0);
            roots.extend(v.rules.iter().map(|r| r.rhs.0));
        }
        c => roots.push(c.cval().ty.0),
    };
    match d {
        ExportDecl::Constant(k) => c(k),
        ExportDecl::Inductive { types, ctors, recs } => {
            roots.extend(types.iter().map(|t| t.cval.ty.0));
            roots.extend(ctors.iter().map(|k| k.cval.ty.0));
            for r in recs {
                roots.push(r.cval.ty.0);
                roots.extend(r.rules.iter().map(|x| x.rhs.0));
            }
        }
    }
}

/// Marks in `marks` the expressions `seeds` names and what they reach, on `threads` threads;
/// `None` if one names an expression at or after its own id, or at `n` or after.
fn mark(marks: &[AtomicU64], store: &Store, seeds: Vec<u32>, n: u32, threads: usize) -> Option<()> {
    // Whether `id` was unmarked, marking it.
    let set = |id: u32| {
        let bit = 1u64 << (id % 64);
        marks[(id / 64) as usize].fetch_or(bit, Ordering::Relaxed) & bit == 0
    };
    let bad = AtomicBool::new(false);
    slean_base::sync::scope(|sc| {
        for part in seeds.chunks(seeds.len().div_ceil(threads.max(1)).max(1)) {
            let (set, bad) = (&set, &bad);
            sc.spawn(move || {
                let mut todo: Vec<u32> = Vec::new();
                for &seed in part {
                    if seed >= n {
                        bad.store(true, Ordering::Relaxed);
                        return;
                    }
                    if set(seed) {
                        todo.push(seed);
                    }
                    while let Some(id) = todo.pop() {
                        for c in children(store, id) {
                            if c == u32::MAX {
                                continue;
                            }
                            if c >= id {
                                bad.store(true, Ordering::Relaxed);
                                return;
                            }
                            if set(c) {
                                todo.push(c);
                            }
                        }
                    }
                }
            });
        }
    });
    (!bad.load(Ordering::Relaxed)).then_some(())
}

/// spec 014 FR26: the expressions `0..n` of `store` (read at their export ids) that it holds in
/// memory: those the declarations' terms but theorems' values reach, and those an expression
/// names from [`FAR`] ids or more after them, with what they reach; found on `threads` threads.
/// `None` if an expression names one at or after its own id (the reader then holds every
/// expression).
pub(super) fn held_exprs(
    store: &Store,
    decls: &[ExportDecl],
    n: u32,
    threads: usize,
) -> Option<Remap> {
    let threads = threads.max(1);
    let marks: Vec<AtomicU64> = (0..(n as usize).div_ceil(64))
        .map(|_| AtomicU64::new(0))
        .collect();
    let mut roots = Vec::new();
    for d in decls {
        decl_roots(d, &mut roots);
    }
    mark(&marks, store, roots, n, threads)?;
    let held = |id: u32| marks[(id / 64) as usize].load(Ordering::Relaxed) >> (id % 64) & 1 == 1;
    // The expressions named from afar, found on the threads a range of ids at a time.
    let next = AtomicU32::new(0);
    const RANGE: u32 = 1 << 16;
    let far: Vec<u32> = slean_base::sync::scope(|sc| {
        let scans: Vec<_> = (0..threads)
            .map(|_| {
                let (next, held) = (&next, &held);
                sc.spawn(move || {
                    let mut far = Vec::new();
                    loop {
                        let lo = next.fetch_add(RANGE, Ordering::Relaxed);
                        if lo >= n {
                            break far;
                        }
                        for id in lo..lo.saturating_add(RANGE).min(n) {
                            if held(id) {
                                continue;
                            }
                            for c in children(store, id) {
                                if c != u32::MAX && u64::from(c) + FAR <= u64::from(id) && !held(c)
                                {
                                    far.push(c);
                                }
                            }
                        }
                    }
                })
            })
            .collect();
        scans
            .into_iter()
            .flat_map(|s| s.join().expect("a scan of the expressions"))
            .collect()
    });
    mark(&marks, store, far, n, threads)?;
    Remap::new(
        marks.into_iter().map(AtomicU64::into_inner).collect(),
        u64::from(n),
    )
}

/// spec 014 FR26: the declarations' terms at their store ids, the theorems' values the store
/// does not hold left out (`ExprId::NONE`) and returned with their export ids and their
/// declarations' indices; `None` if a term that must be held is not, or if the declarations are
/// not those `decl_pos` counts (the reader then holds every expression).
pub(super) fn translate_decls(
    decls: &mut [slean_term::decl::ExportDecl],
    remap: &Remap,
    decl_pos: &[u64],
    slab: u64,
) -> Option<()> {
    let held = |e: &mut ExprId| -> Option<()> {
        let id = u64::from(e.0);
        if !remap.held(id) {
            return None;
        }
        e.0 = remap.rank(id);
        Some(())
    };
    if decl_pos.len() != decls.len() {
        return None;
    }
    for d in decls.iter_mut() {
        match d {
            ExportDecl::Constant(c) => match c {
                ConstantInfo::Thm(t) => {
                    held(&mut t.cval.ty)?;
                    let id = u64::from(t.value.0);
                    if remap.held(id) {
                        t.value.0 = remap.rank(id);
                    } else if id < remap.total() {
                        // Its id in the file: after the held expressions', in file order.
                        t.value.0 = u32::try_from(slab + id - remap.held_before(id)).ok()?;
                    } else {
                        return None;
                    }
                }
                ConstantInfo::Defn(v) => {
                    held(&mut v.cval.ty)?;
                    held(&mut v.value)?;
                }
                ConstantInfo::Opaque(v) => {
                    held(&mut v.cval.ty)?;
                    held(&mut v.value)?;
                }
                ConstantInfo::Axiom(v) => held(&mut v.cval.ty)?,
                ConstantInfo::Quot(v) => held(&mut v.cval.ty)?,
                ConstantInfo::Induct(v) => held(&mut v.cval.ty)?,
                ConstantInfo::Ctor(v) => held(&mut v.cval.ty)?,
                ConstantInfo::Rec(v) => {
                    held(&mut v.cval.ty)?;
                    for r in &mut v.rules {
                        held(&mut r.rhs)?;
                    }
                }
            },
            ExportDecl::Inductive { types, ctors, recs } => {
                for t in types {
                    held(&mut t.cval.ty)?;
                }
                for c in ctors {
                    held(&mut c.cval.ty)?;
                }
                for r in recs {
                    held(&mut r.cval.ty)?;
                    for x in &mut r.rules {
                        held(&mut x.rhs)?;
                    }
                }
            }
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::Remap;

    /// spec 014 FR26: the held expressions take the first ids, densely in id order, and the
    /// others the ids after them, in id order too.
    #[test]
    fn a_held_expression_comes_first_and_the_others_after() {
        let n = 300u32;
        let held = |i: u32| i % 3 == 0 || (64..128).contains(&i);
        let mut bits = vec![0u64; (n as usize).div_ceil(64)];
        for i in (0..n).filter(|&i| held(i)) {
            bits[(i / 64) as usize] |= 1 << (i % 64);
        }
        let r = Remap::new(bits, u64::from(n)).expect("a remap");
        let h = (0..n).filter(|&i| held(i)).count() as u32;
        assert_eq!(r.held_count(), h);
        let (mut next_held, mut next_other) = (0, h);
        for i in 0..n {
            let want = if held(i) {
                next_held += 1;
                next_held - 1
            } else {
                next_other += 1;
                next_other - 1
            };
            assert_eq!(r.new_id(i), want, "expression {i}");
            assert_eq!(r.held(u64::from(i)), held(i));
        }
        assert_eq!((next_held, next_other), (h, n));
    }
}
