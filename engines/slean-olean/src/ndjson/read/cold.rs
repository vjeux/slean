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
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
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
    /// Every constant expression names a constant declared before it, or by the declaration
    /// that follows it (its own): then no declaration's terms name a constant after it.
    pub(super) earlier_only: bool,
    /// Each declaration's position, in file order: the expression lines before its line.
    pub(super) decl_pos: Vec<u64>,
}

/// Every how many expression ids a line offset is kept.
pub(super) const OFFSET_STEP: u64 = 16;

/// No child.
const NONE: u32 = u32::MAX;

/// What one chunk's scan found.
#[derive(Default)]
struct Scan {
    /// The first expression id (when `n > 0`) and the number of expression lines.
    first: u64,
    n: u64,
    /// The chunk's expressions reachable from its own declarations' held terms: bit `i` is
    /// id `first + i`.
    hot: Vec<u64>,
    /// Ids before `first` that this chunk's held terms reach.
    external: Vec<u64>,
    /// (id, line offset) of the expressions whose id is a multiple of [`OFFSET_STEP`].
    offsets: Vec<(u64, u64)>,
    /// The names this chunk's declarations declare, with the declaration's index in the chunk.
    declared: Vec<(u64, u32)>,
    /// Each constant expression's name, with the number of declarations before it in the chunk.
    consts: Vec<(u64, u32)>,
    decls: u32,
    /// Each declaration's record: the number of expression lines of the chunk before it.
    decl_lines: Vec<u64>,
    /// A record the cold path does not read (`mdata`, ids out of range or out of order): the
    /// reader then holds every expression.
    unsupported: bool,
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

/// The held terms of a declaration (all but a theorem's value) and the names it declares.
fn decl_roots(d: &DRec, roots: &mut Vec<u64>, names: &mut Vec<u64>) {
    match d {
        DRec::Axiom { cval, .. } | DRec::Quot { cval, .. } => {
            roots.push(cval.ty);
            names.push(cval.name);
        }
        DRec::Def { cval, value, .. } | DRec::Opaque { cval, value, .. } => {
            roots.push(cval.ty);
            roots.push(*value);
            names.push(cval.name);
        }
        DRec::Thm { cval, .. } => {
            roots.push(cval.ty);
            names.push(cval.name);
        }
        DRec::Inductive { types, ctors, recs } => {
            for t in types {
                roots.push(t.cval.ty);
                names.push(t.cval.name);
            }
            for c in ctors {
                roots.push(c.cval.ty);
                names.push(c.cval.name);
            }
            for r in recs {
                roots.push(r.cval.ty);
                roots.extend(r.rules.iter().map(|x| x.rhs));
                names.push(r.cval.name);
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
    let want = (end - read_start) as usize + (1 << 16);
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
    let mut kids_of: Vec<[u32; 3]> = Vec::new();
    let mut roots: Vec<u64> = Vec::new();
    let mut names: Vec<u64> = Vec::new();
    while pos < end_rel && (read_start + pos as u64) < size {
        // A line running past the buffer: read on.
        if memchr(b'\n', rb.bytes(), pos).is_none() && read_start + (rb.len as u64) < size {
            let have = read_start + rb.len as u64;
            if read_range(src, rb, have, 1 << 20).is_err() {
                s.unsupported = true;
                return s;
            }
            continue;
        }
        ar.text.clear();
        ar.nums.clear();
        let Ok((rec, nl)) = line_record(rb.bytes(), pos, &mut ar) else {
            s.unsupported = true;
            return s;
        };
        let line_at = read_start + pos as u64;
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
                if let ERec::Const(n, _) = e {
                    s.consts.push((n, s.decls));
                }
                if id % OFFSET_STEP == 0 {
                    s.offsets.push((id, line_at));
                }
                kids_of.push(k);
                s.n += 1;
            }
            Some(Rec::Decl(d)) => {
                let before = names.len();
                decl_roots(&d, &mut roots, &mut names);
                for &n in &names[before..] {
                    s.declared.push((n, s.decls));
                }
                s.decl_lines.push(s.n);
                s.decls += 1;
            }
            Some(_) | None => {}
        }
    }
    // Marks from this chunk's declarations, within the chunk; the ids before it are passed on.
    s.hot = vec![0u64; s.n.div_ceil(64) as usize];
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
        if s.hot[w] >> b & 1 == 1 {
            continue;
        }
        s.hot[w] |= 1 << b;
        for &c in &kids_of[i as usize] {
            if c != NONE {
                stack.push(u64::from(c));
            }
        }
    }
    s
}

/// The children of export id `id`, read from its line in the file (`offsets`, [`OFFSET_STEP`]).
struct LineReader<'a> {
    src: &'a dyn Source,
    size: u64,
    offsets: &'a [u64],
    rb: ReadBuf,
    /// The file offset of `rb`'s first byte.
    at: u64,
    ar: crate::ndjson::Arenas,
}

impl<'a> LineReader<'a> {
    fn new(src: &'a dyn Source, size: u64, offsets: &'a [u64]) -> Self {
        LineReader {
            src,
            size,
            offsets,
            rb: ReadBuf::default(),
            at: u64::MAX,
            ar: crate::ndjson::Arenas::default(),
        }
    }

    /// The record of expression `id`, its strings and level lists in [`LineReader::arenas`].
    fn expr(&mut self, id: u64) -> Option<ERec> {
        let k = (id / OFFSET_STEP) as usize;
        let start = *self.offsets.get(k)?;
        let mut next = k as u64 * OFFSET_STEP;
        // The window: mostly the lines before the step's, which are read next (ids are read
        // from the last to the first).
        const WINDOW: usize = 1 << 16;
        let mut pos =
            if self.at != u64::MAX && start >= self.at && start < self.at + self.rb.len as u64 {
                (start - self.at) as usize
            } else {
                let from = start.saturating_sub((WINDOW as u64) * 3 / 4);
                self.rb.len = 0;
                read_range(self.src, &mut self.rb, from, WINDOW).ok()?;
                self.at = from;
                (start - from) as usize
            };
        loop {
            if memchr(b'\n', self.rb.bytes(), pos).is_none()
                && self.at + (self.rb.len as u64) < self.size
            {
                if pos == 0 {
                    // A line longer than the window: read more of it.
                    let (have, more) = (self.at + self.rb.len as u64, self.rb.len.max(WINDOW));
                    read_range(self.src, &mut self.rb, have, more).ok()?;
                    continue;
                }
                // Read on from this line.
                let from = self.at + pos as u64;
                self.rb.len = 0;
                read_range(self.src, &mut self.rb, from, WINDOW).ok()?;
                self.at = from;
                pos = 0;
                continue;
            }
            if pos >= self.rb.len {
                return None;
            }
            self.ar.text.clear();
            self.ar.nums.clear();
            let (rec, nl) = line_record(self.rb.bytes(), pos, &mut self.ar).ok()?;
            pos = nl + 1;
            if let Some(Rec::Expr { id: got, e }) = rec {
                if got != next {
                    return None;
                }
                if got == id {
                    return Some(e);
                }
                next += 1;
            }
        }
    }
}

/// Finds the expressions the store must hold: those reachable from every declaration's terms
/// but theorems' values. `None` when the file is not one the cold path reads (see [`Scan`]).
pub(super) fn hot_pass(src: &dyn Source, size: u64, threads: usize) -> Option<HotPass> {
    let threads = threads.max(1);
    let (chunk_size, n_chunks) = chunking(size, threads);
    let next = AtomicUsize::new(0);
    let (tx, rx) = mpsc::channel::<(usize, Scan)>();
    let mut bits: Vec<u64> = Vec::new();
    let mut offsets: Vec<u64> = Vec::new();
    let mut total: u64 = 0;
    let mut external: Vec<u64> = Vec::new();
    let mut declared_at: FxHashMap<u64, u32> = FxHashMap::default();
    let mut decl_base: u32 = 0;
    let mut decl_pos: Vec<u64> = Vec::new();
    let mut earlier_only = true;
    let mut ok = true;
    let mut want = 0usize;
    let mut undeclared: Vec<(u64, u32)> = Vec::new();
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
                for (j, &w) in s.hot.iter().enumerate() {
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
                for &(id, off) in &s.offsets {
                    debug_assert_eq!(id / OFFSET_STEP, offsets.len() as u64);
                    offsets.push(off);
                }
                for &(n, d) in &s.declared {
                    declared_at.entry(n).or_insert(decl_base + d);
                }
                for &(n, d) in &s.consts {
                    match declared_at.get(&n) {
                        Some(&at) => earlier_only &= at <= decl_base + d,
                        // Declared later, if at all: by the declaration that follows (its own,
                        // as an inductive type its constructors name) or not.
                        None => undeclared.push((n, decl_base + d)),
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
                decl_base += s.decls;
                total += s.n;
            }
        }
    });
    if !ok || want != n_chunks {
        return None;
    }
    for (n, r) in undeclared {
        earlier_only &= declared_at.get(&n).is_some_and(|&at| at <= r);
    }
    // The marks a chunk set on an earlier one's expressions, and what those reach: from the last
    // to the first, so that the lines are read backward through the file, each window once.
    let mut lines = LineReader::new(src, size, &offsets);
    let mut todo: std::collections::BinaryHeap<u64> = std::collections::BinaryHeap::new();
    let mark = |bits: &mut Vec<u64>, id: u64, todo: &mut std::collections::BinaryHeap<u64>| {
        let (w, b) = ((id / 64) as usize, id % 64);
        if bits[w] >> b & 1 == 0 {
            bits[w] |= 1 << b;
            todo.push(id);
        }
    };
    for id in external {
        if id >= total {
            return None;
        }
        mark(&mut bits, id, &mut todo);
    }
    while let Some(id) = todo.pop() {
        let e = lines.expr(id)?;
        for c in kids(&e)? {
            if c != NONE {
                if u64::from(c) >= id {
                    return None;
                }
                mark(&mut bits, u64::from(c), &mut todo);
            }
        }
    }
    drop(lines);
    Some(HotPass {
        remap: Remap::new(bits, total)?,
        earlier_only,
        decl_pos,
    })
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
