//! spec 014 FR26: theorem proofs left out of the term store (`ReadOptions::cold_proofs`).
//!
//! Most of an export's expressions are reachable only from theorems' values (Mathlib: 71% of
//! 107 M), which nothing reads after its theorem's check but a check that unfolds the
//! theorem. [`hot_pass`] finds, before the store is built, the expressions reachable from
//! everything else (the types, the values of definitions and opaque constants, the inductive
//! blocks): the reader then writes those at ids from 0, renumbered densely in file order
//! ([`Remap`]), and the others after them, in file order too, in a file the store maps
//! (`Store::reserve_exprs_backing_from`): a theorem's own expressions are contiguous there, and
//! their pages leave memory once read ([`crate::ndjson::Export::slab`]).

use super::{ReadBuf, Source, chunking, memchr, read_range};
use crate::ndjson::{DRec, ERec, Rec, fast, parse};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::mpsc;

/// The expressions the store holds: a bit per export id, and each one's store id (the number
/// of held expressions before it).
#[derive(Debug, Default)]
pub struct Remap {
    bits: Vec<u64>,
    /// The number of set bits before each word.
    ranks: Vec<u32>,
    /// Export ids.
    total: u64,
}

impl Remap {
    fn new(bits: Vec<u64>, total: u64) -> Option<Remap> {
        let mut ranks = Vec::with_capacity(bits.len());
        let mut n: u64 = 0;
        for w in &bits {
            ranks.push(u32::try_from(n).ok()?);
            n += u64::from(w.count_ones());
        }
        u32::try_from(n).ok()?;
        Some(Remap { bits, ranks, total })
    }

    /// Whether the store holds export id `id`.
    #[inline(always)]
    pub fn held(&self, id: u64) -> bool {
        id < self.total && self.bits[(id / 64) as usize] >> (id % 64) & 1 == 1
    }

    /// The store id of export id `id` (held).
    #[inline(always)]
    pub fn rank(&self, id: u64) -> u32 {
        let w = (id / 64) as usize;
        self.ranks[w] + (self.bits[w] & ((1u64 << (id % 64)) - 1)).count_ones()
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
        match self.bits.last() {
            Some(w) => self.ranks[self.bits.len() - 1] + w.count_ones(),
            None => 0,
        }
    }

    /// The number of export ids.
    pub fn total(&self) -> u64 {
        self.total
    }
}

/// What [`hot_pass`] found.
pub(super) struct HotPass {
    pub(super) remap: Remap,
    /// Each declaration's position, in file order: the expression lines before its line.
    pub(super) decl_pos: Vec<u64>,
}

/// No child.
const NONE: u32 = u32::MAX;

/// How far back (in expression ids) an expression names one that the store then holds even if
/// only proofs reach it: one many later proofs share. In the file, each read of it faulted its
/// page back in (with the system's fault-around, 16 pages): on the arena Mathlib export, 2.1 M
/// such expressions (5.6 M with what they reach, 5% of the file's) were on 89% of the file's
/// pages, read back by the build of later expressions and by the check of later proofs.
const FAR: u64 = 1 << 16;

/// Bytes from the end of a scan's buffer within which a line's end is looked for before it is
/// read ([`scan_chunk`]): a chunk is read with this much past its end.
const LINE_MARGIN: usize = 1 << 16;

/// What one chunk's scan found.
#[derive(Default)]
struct Scan {
    /// The first expression id (when `n > 0`) and the number of expression lines.
    first: u64,
    n: u64,
    /// Ids before `first` that this chunk's held terms reach.
    external: Vec<u64>,
    /// The chunk's expressions reachable from its own declarations' held terms, and the children
    /// of the others, for the marks later chunks set on them.
    kids: Kids,
    /// Each declaration's record: the number of expression lines of the chunk before it.
    decl_lines: Vec<u64>,
    /// A record the cold path does not read (`mdata`, ids out of range or out of order): the
    /// reader then holds every expression.
    unsupported: bool,
}

/// A chunk's expressions reachable from its own declarations' held terms, and the children of the
/// others (export ids, [`NONE`] for none), for the marks later chunks set on them: those reached
/// are marked, with their children. Two ids each, a `let`'s third beside, found by their rank
/// among the unreached: all of them, 12 bytes each, were 1.28 GB of the Mathlib export's read, its
/// peak at -j 4.
#[derive(Default)]
struct Kids {
    /// The chunk's expressions.
    n: u64,
    /// Bit `i`: the chunk's expression `i` is reached from its own declarations.
    hot: Vec<u64>,
    /// For each word of `hot`, the unreached expressions before it, and the `let`s among them.
    rank: Vec<(u32, u32)>,
    /// The unreached expressions' first two children, in id order.
    two: Vec<[u32; 2]>,
    /// The unreached `let`s' third children, by their rank, in order.
    third: Vec<(u32, u32)>,
}

impl Kids {
    /// `all`, every expression's children, but those of the expressions `hot` marks.
    fn new(hot: Vec<u64>, all: &[[u32; 3]]) -> Kids {
        let reached: usize = hot.iter().map(|w| w.count_ones() as usize).sum();
        let mut k = Kids {
            n: all.len() as u64,
            rank: Vec::with_capacity(hot.len()),
            two: Vec::with_capacity(all.len() - reached),
            third: Vec::new(),
            hot,
        };
        for (w, &h) in k.hot.iter().enumerate() {
            k.rank.push((k.two.len() as u32, k.third.len() as u32));
            let lo = 64 * w;
            for (b, c) in all[lo..all.len().min(lo + 64)].iter().enumerate() {
                if h >> b & 1 == 0 {
                    if c[2] != NONE {
                        k.third.push((k.two.len() as u32, c[2]));
                    }
                    k.two.push([c[0], c[1]]);
                }
            }
        }
        k
    }

    /// The chunk's unreached expressions with their children, in id order.
    fn unreached(&self) -> impl Iterator<Item = (u64, [u32; 3])> + '_ {
        let mut third = self.third.iter().peekable();
        (0..self.n)
            .filter(|&i| self.hot[(i / 64) as usize] >> (i % 64) & 1 == 0)
            .zip(self.two.iter().enumerate())
            .map(move |(i, (r, &[f, a]))| {
                let t = match third.peek() {
                    Some(&&(k, t)) if k as usize == r => {
                        third.next();
                        t
                    }
                    _ => NONE,
                };
                (i, [f, a, t])
            })
    }

    /// The children of the chunk's unreached expression `i`.
    fn get(&self, i: u64) -> Option<[u32; 3]> {
        let (w, b) = ((i / 64) as usize, i % 64);
        let h = *self.hot.get(w)?;
        if i >= self.n || h >> b & 1 == 1 {
            return None;
        }
        let (r0, t0) = self.rank[w];
        let r = r0 + (!h & ((1u64 << b) - 1)).count_ones();
        let [f, a] = *self.two.get(r as usize)?;
        let t = self.third[t0 as usize..]
            .iter()
            .take_while(|&&(k, _)| k <= r)
            .find(|&&(k, _)| k == r)
            .map_or(NONE, |&(_, t)| t);
        Some([f, a, t])
    }
}

/// The expression children of `e` (export ids), [`NONE`] for none; `None` if one is too large.
fn kids(e: &ERec) -> Option<[u32; 3]> {
    let k = |v: u64| u32::try_from(v).ok().filter(|&x| x != NONE);
    Some(match *e {
        ERec::App(f, a) => [k(f)?, k(a)?, NONE],
        ERec::Lam(_, t, b, _) | ERec::Pi(_, t, b, _) => [k(t)?, k(b)?, NONE],
        ERec::Let(_, t, v, b, _) => [k(t)?, k(v)?, k(b)?],
        ERec::Proj(_, _, x) => [k(x)?, NONE, NONE],
        _ => [NONE; 3],
    })
}

/// The held terms of a declaration (all but a theorem's value).
fn decl_roots(d: &DRec, roots: &mut Vec<u64>) {
    match d {
        DRec::Axiom { cval, .. } | DRec::Quot { cval, .. } | DRec::Thm { cval, .. } => {
            roots.push(cval.ty);
        }
        DRec::Def { cval, value, .. } | DRec::Opaque { cval, value, .. } => {
            roots.push(cval.ty);
            roots.push(*value);
        }
        DRec::Inductive { types, ctors, recs } => {
            roots.extend(types.iter().map(|t| t.cval.ty));
            roots.extend(ctors.iter().map(|c| c.cval.ty));
            for r in recs {
                roots.push(r.cval.ty);
                roots.extend(r.rules.iter().map(|x| x.rhs));
            }
        }
    }
}

/// One record of the line at `pos` of `buf` and the position of its newline (or the
/// buffer's end); `None` for a blank line; `Err` for a line that does not parse.
fn line_record(
    buf: &[u8],
    pos: usize,
    ar: &mut crate::ndjson::Arenas,
) -> Result<(Option<Rec>, usize), ()> {
    if let Some((id, f, a, nl)) = fast::app_line(&buf[pos..]) {
        return Ok((
            Some(Rec::Expr {
                id,
                e: ERec::App(f, a),
            }),
            pos + nl,
        ));
    }
    if let Some((id, e, nl)) = fast::binder_line(&buf[pos..]) {
        return Ok((Some(Rec::Expr { id, e }), pos + nl));
    }
    if let Some((r, nl)) = fast::fast_record(&buf[pos..], ar) {
        return Ok((Some(r.into()), pos + nl));
    }
    let end = memchr(b'\n', buf, pos).unwrap_or(buf.len());
    let line = &buf[pos..end];
    let rec = match fast::fast_line(line, ar) {
        Some(r) => Some(Rec::from(r)),
        None if line.iter().all(|c| c.is_ascii_whitespace()) => None,
        None => Some(parse::parse_line(line, ar).map_err(|_| ())?),
    };
    Ok((rec, end))
}

/// Scans the lines starting in `[start, end)`: the expressions' children, the declarations'
/// held terms, and the marks they set (see [`Scan`]).
fn scan_chunk(src: &dyn Source, size: u64, start: u64, end: u64, rb: &mut ReadBuf) -> Scan {
    let mut s = Scan::default();
    let read_start = start.saturating_sub(1);
    rb.len = 0;
    let want = (end - read_start) as usize + LINE_MARGIN;
    if read_range(src, rb, read_start, want).is_err() {
        s.unsupported = true;
        return s;
    }
    let mut pos = if start == 0 {
        0
    } else {
        match memchr(b'\n', rb.bytes(), 0) {
            Some(i) => i + 1,
            None => return s,
        }
    };
    let end_rel = (end - read_start) as usize;
    let mut ar = crate::ndjson::Arenas::default();
    let mut roots: Vec<u64> = Vec::new();
    // Every expression's children, until the chunk's own marks are set.
    let mut all: Vec<[u32; 3]> = Vec::new();
    // A line running past the buffer: read on (true), or the file ends there.
    let read_on = |rb: &mut ReadBuf, pos: usize| -> Result<bool, ()> {
        if memchr(b'\n', rb.bytes(), pos).is_some() || read_start + (rb.len as u64) >= size {
            return Ok(false);
        }
        let have = read_start + rb.len as u64;
        read_range(src, rb, have, 1 << 20)
            .map(|_| true)
            .map_err(|_| ())
    };
    while pos < end_rel && (read_start + pos as u64) < size {
        // Only a line starting within a margin of the buffer's end can run past it, but for one
        // longer than the margin, which fails to read below: looking for every line's end first
        // was a tenth of the scan (Dec 20, the Mathlib export at -j 4).
        if rb.len.saturating_sub(pos) < LINE_MARGIN {
            match read_on(rb, pos) {
                Ok(true) => continue,
                Ok(false) => {}
                Err(()) => {
                    s.unsupported = true;
                    return s;
                }
            }
        }
        ar.text.clear();
        ar.nums.clear();
        let Ok((rec, nl)) = line_record(rb.bytes(), pos, &mut ar) else {
            if read_on(rb, pos) == Ok(true) {
                continue;
            }
            s.unsupported = true;
            return s;
        };
        pos = nl + 1;
        match rec {
            Some(Rec::Expr { id, e }) => {
                if s.n == 0 {
                    s.first = id;
                }
                let Some(k) = kids(&e).filter(|_| id == s.first + s.n) else {
                    s.unsupported = true;
                    return s;
                };
                if matches!(e, ERec::MData(_)) {
                    s.unsupported = true;
                    return s;
                }
                all.push(k);
                s.n += 1;
            }
            Some(Rec::Decl(d)) => {
                decl_roots(&d, &mut roots);
                s.decl_lines.push(s.n);
            }
            Some(_) | None => {}
        }
    }
    // Marks from this chunk's declarations, within the chunk; the ids before it are passed on.
    let mut hot = vec![0u64; s.n.div_ceil(64) as usize];
    let mut stack = roots;
    while let Some(id) = stack.pop() {
        if id < s.first || s.n == 0 {
            s.external.push(id);
            continue;
        }
        let i = id - s.first;
        if i >= s.n {
            // A reference to a later expression: the reader reports it.
            s.unsupported = true;
            return s;
        }
        let (w, b) = ((i / 64) as usize, i % 64);
        if hot[w] >> b & 1 == 1 {
            continue;
        }
        hot[w] |= 1 << b;
        for &c in &all[i as usize] {
            if c != NONE {
                stack.push(u64::from(c));
            }
        }
    }
    s.kids = Kids::new(hot, &all);
    s
}

/// Finds the expressions the store must hold: those reachable from every declaration's terms
/// but theorems' values. `None` when the file is not one the cold path reads (see [`Scan`]).
pub(super) fn hot_pass(src: &dyn Source, size: u64, threads: usize) -> Option<HotPass> {
    let threads = threads.max(1);
    let (chunk_size, n_chunks) = chunking(size, threads);
    let next = AtomicUsize::new(0);
    let (tx, rx) = mpsc::channel::<(usize, Scan)>();
    let mut bits: Vec<u64> = Vec::new();
    // Each chunk's first id and its expressions' children, in chunk order.
    let mut kids: Vec<(u64, Kids)> = Vec::new();
    let mut total: u64 = 0;
    let mut external: Vec<u64> = Vec::new();
    let mut decl_pos: Vec<u64> = Vec::new();
    let mut ok = true;
    let mut want = 0usize;
    std::thread::scope(|sc| {
        for _ in 0..threads {
            let (next, tx) = (&next, tx.clone());
            sc.spawn(move || {
                let mut rb = ReadBuf::default();
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= n_chunks {
                        break;
                    }
                    let start = k as u64 * chunk_size;
                    let end = (start + chunk_size).min(size);
                    let s = scan_chunk(src, size, start, end, &mut rb);
                    if tx.send((k, s)).is_err() {
                        break;
                    }
                }
            });
        }
        drop(tx);
        let mut pending: std::collections::BTreeMap<usize, Scan> = Default::default();

        for (k, s) in rx.iter() {
            pending.insert(k, s);
            while let Some(s) = pending.remove(&want) {
                want += 1;
                if !ok {
                    continue;
                }
                if s.unsupported || (s.n > 0 && s.first != total) {
                    ok = false;
                    continue;
                }
                // The chunk's marks, at its ids.
                let words = (total + s.n).div_ceil(64) as usize;
                bits.resize(words, 0);
                for (j, &w) in s.kids.hot.iter().enumerate() {
                    if w == 0 {
                        continue;
                    }
                    let id = total + 64 * j as u64;
                    let (wi, sh) = ((id / 64) as usize, id % 64);
                    bits[wi] |= w << sh;
                    if sh > 0 && wi + 1 < words {
                        bits[wi + 1] |= w >> (64 - sh);
                    }
                }
                // Marks on the earlier chunks' expressions they did not set themselves.
                for &id in &s.external {
                    let held = id < total && bits[(id / 64) as usize] >> (id % 64) & 1 == 1;
                    if !held {
                        external.push(id);
                    }
                }
                for &before in &s.decl_lines {
                    decl_pos.push(total + before);
                }
                if s.n > 0 {
                    kids.push((total, s.kids));
                }
                total += s.n;
            }
        }
    });
    if !ok || want != n_chunks {
        return None;
    }
    // The marks a chunk set on an earlier one's expressions, and what those reach, by the
    // children the scans kept: reading their lines again, through an offset every 16 lines, took
    // 0.30 s of lp's read, one thread at any -j.
    if external.iter().any(|&id| id >= total) {
        return None;
    }
    reach(&mut bits, &kids, external, threads)?;
    // The expressions named from `FAR` ids or more after them, and what they reach, are held
    // too: the chunks' children scanned on the reader's threads.
    let far: Vec<u64> = {
        let (next, bits) = (AtomicUsize::new(0), &bits);
        let held = |id: u64| bits[(id / 64) as usize] >> (id % 64) & 1 == 1;
        std::thread::scope(|sc| {
            let scans: Vec<_> = (0..threads.min(kids.len()))
                .map(|_| {
                    sc.spawn(|| {
                        let mut far = Vec::new();
                        loop {
                            let k = next.fetch_add(1, Ordering::Relaxed);
                            let Some((first, ks)) = kids.get(k) else {
                                break far;
                            };
                            for (i, cs) in ks.unreached() {
                                let id = first + i;
                                for c in cs {
                                    let c = u64::from(c);
                                    if c != u64::from(NONE) && c + FAR <= id && !held(c) {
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
                .flat_map(|s| s.join().expect("a scan of the children"))
                .collect()
        })
    };
    reach(&mut bits, &kids, far, threads)?;
    drop(kids);
    Some(HotPass {
        remap: Remap::new(bits, total)?,
        decl_pos,
    })
}

/// Marks `seeds` in `bits` and what they reach by `kids` (each chunk's first id and its
/// children), on `threads` threads; `None` if an expression names one at or after its own id.
fn reach(bits: &mut Vec<u64>, kids: &[(u64, Kids)], seeds: Vec<u64>, threads: usize) -> Option<()> {
    let marks: Vec<AtomicU64> = std::mem::take(bits)
        .into_iter()
        .map(AtomicU64::new)
        .collect();
    // Whether `id` was unmarked, marking it.
    let mark = |id: u64| {
        let bit = 1u64 << (id % 64);
        marks[(id / 64) as usize].fetch_or(bit, Ordering::Relaxed) & bit == 0
    };
    let bad = AtomicBool::new(false);
    std::thread::scope(|sc| {
        for part in seeds.chunks(seeds.len().div_ceil(threads.max(1)).max(1)) {
            let (mark, bad) = (&mark, &bad);
            sc.spawn(move || {
                let mut todo: Vec<u64> = Vec::new();
                for &seed in part {
                    if mark(seed) {
                        todo.push(seed);
                    }
                    while let Some(id) = todo.pop() {
                        let k = kids.partition_point(|&(first, _)| first <= id);
                        let cs = k.checked_sub(1).and_then(|k| kids[k].1.get(id - kids[k].0));
                        let Some(cs) = cs else {
                            bad.store(true, Ordering::Relaxed);
                            return;
                        };
                        for c in cs.into_iter().filter(|&c| c != NONE).map(u64::from) {
                            if c >= id {
                                bad.store(true, Ordering::Relaxed);
                                return;
                            }
                            if mark(c) {
                                todo.push(c);
                            }
                        }
                    }
                }
            });
        }
    });
    *bits = marks.into_iter().map(AtomicU64::into_inner).collect();
    (!bad.load(Ordering::Relaxed)).then_some(())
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
    use slean_term::ExprId;
    use slean_term::decl::{ConstantInfo, ExportDecl};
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
    use super::{Kids, NONE};

    /// spec 014 FR26: the children a chunk keeps for the marks of later chunks are those of the
    /// expressions its own declarations do not reach, a `let`'s third among them, each found by
    /// its id and in id order.
    #[test]
    fn a_chunk_keeps_the_children_of_what_it_does_not_reach() {
        let all: Vec<[u32; 3]> = (0..300u32)
            .map(|i| match i % 7 {
                0 => [NONE; 3],
                3 => [i + 1000, i + 2000, i + 3000],
                _ => [i + 1000, i + 2000, NONE],
            })
            .collect();
        let reached = |i: u64| i % 5 == 1 || (64..128).contains(&i);
        let mut hot = vec![0u64; all.len().div_ceil(64)];
        for i in (0..all.len() as u64).filter(|&i| reached(i)) {
            hot[(i / 64) as usize] |= 1 << (i % 64);
        }
        let k = Kids::new(hot, &all);
        let mut want = Vec::new();
        for (i, c) in all.iter().enumerate() {
            let i = i as u64;
            if reached(i) {
                assert_eq!(k.get(i), None, "expression {i} is reached");
            } else {
                assert_eq!(k.get(i), Some(*c), "expression {i}");
                want.push((i, *c));
            }
        }
        assert_eq!(k.get(all.len() as u64), None, "past the chunk");
        assert_eq!(k.unreached().collect::<Vec<_>>(), want);
    }
}
