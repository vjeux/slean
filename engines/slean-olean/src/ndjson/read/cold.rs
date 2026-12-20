//! spec 014 FR26: theorem proofs left out of the term store (`ReadOptions::cold_proofs`).
//!
//! Most of an export's expressions are reachable only from theorems' values (Mathlib: 71% of
//! 107 M), which nothing reads after its theorem's check but a check that unfolds the
//! theorem. [`hot_pass`] finds, before the store is built, the expressions reachable from
//! everything else (the types, the values of definitions and opaque constants, the inductive
//! blocks): the reader then writes only those into the store, renumbered densely in file order
//! ([`Remap`]), and [`ColdProofs`] decodes a theorem's value from the file into a checker's
//! overlay when a check needs it.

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

    /// The number of expressions the store holds.
    pub fn held_count(&self) -> u32 {
        match self.bits.last() {
            Some(w) => self.ranks[self.bits.len() - 1] + w.count_ones(),
            None => 0,
        }
    }

    /// The memory this takes, in bytes.
    pub fn bytes(&self) -> usize {
        self.bits.len() * 8 + self.ranks.len() * 4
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
    /// Each declaration's line's offset, and the offset just past it.
    pub(super) decl_at: Vec<u64>,
    pub(super) decl_end: Vec<u64>,
    /// The file offset of the line of every expression whose id is a multiple of
    /// [`OFFSET_STEP`].
    pub(super) offsets: Vec<u64>,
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
    /// Each declaration's record: its line's offset, the offset just past it, and the number
    /// of expression lines of the chunk before it.
    decl_lines: Vec<(u64, u64, u64)>,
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
                s.decl_lines.push((line_at, read_start + pos as u64, s.n));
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
    let (mut decl_at, mut decl_end): (Vec<u64>, Vec<u64>) = (Vec::new(), Vec::new());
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
                for &(at, end, before) in &s.decl_lines {
                    decl_pos.push(total + before);
                    decl_at.push(at);
                    decl_end.push(end);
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
        decl_at,
        decl_end,
        offsets,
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
) -> Option<FxHashMap<slean_term::NameId, (u64, u64)>> {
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
    let mut cold = FxHashMap::default();
    if decl_pos.len() != decls.len() {
        return None;
    }
    for (k, d) in decls.iter_mut().enumerate() {
        match d {
            ExportDecl::Constant(c) => match c {
                ConstantInfo::Thm(t) => {
                    held(&mut t.cval.ty)?;
                    let id = u64::from(t.value.0);
                    if remap.held(id) {
                        t.value.0 = remap.rank(id);
                    } else if id < remap.total() {
                        cold.insert(t.cval.name, (id, k as u64));
                        t.value = ExprId::NONE;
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
    Some(cold)
}

/// One record's children that are expressions (export ids), `u64::MAX` for none.
fn children(e: &ERec) -> [u64; 3] {
    match *e {
        ERec::App(f, a) => [f, a, u64::MAX],
        ERec::Lam(_, t, b, _) | ERec::Pi(_, t, b, _) => [t, b, u64::MAX],
        ERec::Let(_, t, v, b, _) => [t, v, b],
        ERec::Proj(_, _, x) => [x, u64::MAX, u64::MAX],
        _ => [u64::MAX; 3],
    }
}

/// spec 014 FR26: the theorems' values the store does not hold, read again from the file when
/// a check needs one: the store holds the rest, and this keeps, for each declaration, where its
/// line is and how many expression lines come before it (a declaration's own expressions are
/// the lines between the declaration before and it, in file order, each after its subterms), and
/// the line of every [`OFFSET_STEP`]th expression.
pub struct ColdProofs {
    /// A number no other one has (the threads' decoding states are this one's while they
    /// hold it).
    id: usize,
    /// Binder names and infos are kept (`ReadOptions::skip_binder_names` unset).
    binders: bool,
    src: super::FileSource,
    size: u64,
    remap: Remap,
    maps: super::Maps,
    /// Each such theorem's value (an export id) and the theorem's declaration index, by name.
    values: FxHashMap<slean_term::NameId, (u64, u64)>,
    /// Per declaration: the expression lines before its line, its line's offset, and the
    /// offset just past it.
    decl_pos: Vec<u64>,
    decl_at: Vec<u64>,
    decl_end: Vec<u64>,
    /// The file offset of the line of every expression whose id is a multiple of
    /// [`OFFSET_STEP`].
    offsets: Vec<u64>,
    earlier_only: bool,
}

impl std::fmt::Debug for ColdProofs {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ColdProofs")
            .field("held", &self.remap.held_count())
            .field("total", &self.remap.total())
            .field("theorems", &self.values.len())
            .finish()
    }
}

/// A thread's decoding state for one checker session: the overlay terms of the expressions
/// decoded into it, and the lines last read.
#[derive(Default)]
struct ThreadDecoder {
    of: usize,
    session: u64,
    memo: FxHashMap<u64, slean_term::ExprId>,
    ar: crate::ndjson::Arenas,
    /// A declaration's own lines, read in order.
    lines: ReadBuf,
    /// Their terms, by id from the declaration's first.
    own: Vec<slean_term::ExprId>,
    /// Lines around an expression read on its own, and the file offset of the first.
    rb: ReadBuf,
    at: u64,
    /// The step of the last expression read on its own, and the offsets of its expressions'
    /// lines found so far (`u64::MAX`: not yet).
    step: u64,
    step_lines: [u64; OFFSET_STEP as usize],
}

thread_local! {
    static DECODER: std::cell::RefCell<ThreadDecoder> = std::cell::RefCell::new(ThreadDecoder {
        at: u64::MAX,
        step: u64::MAX,
        ..ThreadDecoder::default()
    });
}

/// How much of a declaration's lines a read takes at a time.
const WINDOW: usize = 1 << 16;
/// How much of the lines around an expression read on its own a read takes (most of them before
/// it, where its subterms are): a few dozen lines, as one expression of an earlier
/// declaration's needs those of few others.
const ONE_WINDOW: usize = 1 << 13;

impl ColdProofs {
    pub(super) fn new(
        hot: HotPass,
        maps: super::Maps,
        values: FxHashMap<slean_term::NameId, (u64, u64)>,
        file: std::fs::File,
        size: u64,
        binders: bool,
    ) -> ColdProofs {
        static NEXT: AtomicUsize = AtomicUsize::new(1);
        ColdProofs {
            binders,
            id: NEXT.fetch_add(1, Ordering::Relaxed),
            src: super::FileSource(file),
            size,
            remap: hot.remap,
            maps,
            values,
            decl_pos: hot.decl_pos,
            decl_at: hot.decl_at,
            decl_end: hot.decl_end,
            offsets: hot.offsets,
            earlier_only: hot.earlier_only,
        }
    }

    /// The expressions the store holds, and the export's.
    pub fn held(&self) -> (u32, u64) {
        (self.remap.held_count(), self.remap.total())
    }

    /// The memory this keeps beside the store, in bytes.
    pub fn bytes(&self) -> usize {
        self.decl_pos.len() * 24
            + self.values.len() * 24
            + self.offsets.len() * 8
            + self.remap.bytes()
    }

    /// The theorems whose values the store leaves out.
    pub fn theorems(&self) -> usize {
        self.values.len()
    }

    /// Every constant expression names a constant declared before it (or by the declaration
    /// after it, its own): no theorem's value names a later constant.
    pub fn earlier_only(&self) -> bool {
        self.earlier_only
    }

    /// The export id of theorem `name`'s value, when the store leaves it out.
    pub fn value_of(&self, name: slean_term::NameId) -> Option<u64> {
        self.values.get(&name).map(|&(root, _)| root)
    }

    /// Runs `f` with the thread's decoding state for `session` (a number no other session has;
    /// 0: none, a state of the call's own): the overlay's terms stay valid until the session
    /// ends, so what the thread decoded into it for the session's earlier values is used again.
    fn with_state<R>(&self, session: u64, f: impl FnOnce(&mut ThreadDecoder) -> R) -> R {
        let me = self.id;
        DECODER.with(|d| {
            let mut d = d.borrow_mut();
            if d.of != me {
                // Lines read from another file.
                d.at = u64::MAX;
                d.step = u64::MAX;
            }
            if d.of != me || d.session != session || session == 0 {
                d.of = me;
                d.memo.clear();
                if d.memo.capacity() > 1 << 20 {
                    d.memo.shrink_to(1 << 16);
                }
                d.session = session;
            }
            f(&mut d)
        })
    }

    /// Theorem `name`'s value, which the store leaves out, decoded into `b` for a checker's
    /// session `session` ([`ColdProofs::decode_in_session`]).
    pub fn decode_value<B: slean_term::TermsMut>(
        &self,
        name: slean_term::NameId,
        b: &mut B,
        session: u64,
    ) -> Result<slean_term::ExprId, String> {
        let &(root, _) = self.values.get(&name).ok_or("no value of that name")?;
        self.decode_in_session(root, b, session)
    }

    /// Expression `root` (an export id) in `b`: the store's id when the store holds it, else
    /// decoded, its held subterms at their store ids.
    pub fn decode<B: slean_term::TermsMut>(
        &self,
        root: u64,
        b: &mut B,
    ) -> Result<slean_term::ExprId, String> {
        self.decode_in_session(root, b, 0)
    }

    /// [`ColdProofs::decode`] into the overlay of a checker's session `session`
    /// ([`ColdProofs::with_state`]): the lines of the declaration whose own expressions hold
    /// `root` are read from the file in order up to it, each decoded after its subterms; a
    /// subterm from an earlier declaration's lines is read on its own, with its own subterms.
    pub fn decode_in_session<B: slean_term::TermsMut>(
        &self,
        root: u64,
        b: &mut B,
        session: u64,
    ) -> Result<slean_term::ExprId, String> {
        use slean_term::ExprId;
        if self.remap.held(root) {
            return Ok(ExprId(self.remap.rank(root)));
        }
        if root >= self.remap.total() {
            return Err(format!("reference to undefined expression {root}"));
        }
        self.with_state(session, |st| {
            if let Some(&e) = st.memo.get(&root) {
                return Ok(e);
            }
            let mut rb = std::mem::take(&mut st.lines);
            let r = self.decode_lines(self.block_of(root)?, root, b, st, &mut rb);
            rb.len = 0;
            if rb.data.len() > 4 * WINDOW {
                rb.data.truncate(WINDOW);
                rb.data.shrink_to_fit();
            }
            st.lines = rb;
            r
        })
    }

    /// The declaration whose own lines hold expression `id`.
    fn block_of(&self, id: u64) -> Result<usize, String> {
        let k = self.decl_pos.partition_point(|&p| p <= id);
        if k >= self.decl_pos.len() {
            return Err(format!("expression {id} after the last declaration"));
        }
        Ok(k)
    }

    /// Declaration `k`'s own lines read in order up to expression `root`, each expression the
    /// store does not hold decoded after its subterms.
    fn decode_lines<B: slean_term::TermsMut>(
        &self,
        k: usize,
        root: u64,
        b: &mut B,
        st: &mut ThreadDecoder,
        rb: &mut ReadBuf,
    ) -> Result<slean_term::ExprId, String> {
        use slean_term::ExprId;
        let end = self.decl_at[k];
        let first = if k == 0 { 0 } else { self.decl_pos[k - 1] };
        let mut base = if k == 0 { 0 } else { self.decl_end[k - 1] };
        let len = usize::try_from(root - first + 1).map_err(|_| "a value too large")?;
        // The terms of the lines read, by id from `first`.
        let mut own = std::mem::take(&mut st.own);
        own.clear();
        own.resize(len, ExprId::NONE);
        rb.len = 0;
        let (mut pos, mut complete) = (0usize, 0usize);
        let r = loop {
            if pos >= complete {
                // Drop what was read, keep the line begun, read on (into the same buffer: no
                // zeroing but for a buffer that grows).
                rb.data.copy_within(pos..rb.len, 0);
                rb.len -= pos;
                base += pos as u64;
                pos = 0;
                let have = base + rb.len as u64;
                let want = (end.saturating_sub(have)).min(WINDOW as u64) as usize;
                if want == 0 || read_range(&self.src, rb, have, want)? == 0 {
                    break Err(format!(
                        "expression {root} not among its declaration's lines"
                    ));
                }
                complete = memchr::memrchr(b'\n', rb.bytes()).map_or(0, |i| i + 1);
                continue;
            }
            st.ar.text.clear();
            st.ar.nums.clear();
            let Ok((rec, nl)) = line_record(rb.bytes(), pos, &mut st.ar) else {
                break Err("a line of a theorem's value does not parse".to_string());
            };
            pos = nl + 1;
            let Some(Rec::Expr { id, e }) = rec else {
                continue;
            };
            if self.remap.held(id) {
                continue;
            }
            if id > root || id < first {
                break Err(format!(
                    "expression {root} not among its declaration's lines"
                ));
            }
            // Subterms on earlier declarations' lines first.
            let mut bad = None;
            for c in children(&e) {
                if c == u64::MAX || self.remap.held(c) {
                    continue;
                }
                if c >= id {
                    bad = Some(format!("expression {id} refers to {c}, not before it"));
                } else if c < first
                    && !st.memo.contains_key(&c)
                    && let Err(m) = self.decode_alone(c, b, st)
                {
                    bad = Some(m);
                }
            }
            if let Some(m) = bad {
                break Err(m);
            }
            // `e`'s strings and level lists are in `st.ar` when it has no subterms.
            let v = {
                let memo = &st.memo;
                let own = &own;
                self.build(&e, &st.ar, b, &|x| {
                    if x >= first {
                        own.get((x - first) as usize)
                            .copied()
                            .filter(|&v| v != ExprId::NONE)
                    } else {
                        memo.get(&x).copied()
                    }
                })
            };
            let v = match v {
                Ok(v) => v,
                Err(m) => break Err(m),
            };
            own[(id - first) as usize] = v;
            st.memo.insert(id, v);
            if id == root {
                break Ok(v);
            }
        };
        st.own = own;
        r
    }

    /// Expression `root` (one the store does not hold), each of its lines and its subterms'
    /// read on its own ([`ColdProofs::read_expr`]), subterms first.
    fn decode_alone<B: slean_term::TermsMut>(
        &self,
        root: u64,
        b: &mut B,
        st: &mut ThreadDecoder,
    ) -> Result<(), String> {
        // Post-order: a record is pushed again, with its fields, once its subterms are pushed.
        let mut stack: Vec<(u64, Option<ERec>)> = vec![(root, None)];
        while let Some((id, rec)) = stack.pop() {
            if self.remap.held(id) || st.memo.contains_key(&id) {
                continue;
            }
            let e = match rec {
                Some(e) => e,
                None => self
                    .read_expr(id, st)
                    .ok_or_else(|| format!("expression {id} not read back"))?,
            };
            if rec.is_none() {
                let missing: smallvec::SmallVec<[u64; 3]> = children(&e)
                    .into_iter()
                    .filter(|&c| c != u64::MAX && !self.remap.held(c) && !st.memo.contains_key(&c))
                    .collect();
                if !missing.is_empty() {
                    if missing.iter().any(|&c| c >= id) {
                        return Err(format!("expression {id} refers to a later one"));
                    }
                    stack.push((id, Some(e)));
                    stack.extend(missing.into_iter().map(|c| (c, None)));
                    continue;
                }
            }
            // A record with subterms holds no strings or level lists; one without was just read
            // into `st.ar`.
            let v = {
                let memo = &st.memo;
                self.build(&e, &st.ar, b, &|x| memo.get(&x).copied())?
            };
            st.memo.insert(id, v);
        }
        Ok(())
    }

    /// The record of expression `id`, read from its line (found from the line of the
    /// [`OFFSET_STEP`]th expression before it, or of a later one this step's reads found), its
    /// strings and level lists in `st.ar`.
    fn read_expr(&self, id: u64, st: &mut ThreadDecoder) -> Option<ERec> {
        let k = id / OFFSET_STEP;
        if st.step != k {
            st.step = k;
            st.step_lines = [u64::MAX; OFFSET_STEP as usize];
            st.step_lines[0] = *self.offsets.get(k as usize)?;
        }
        // The nearest line found at or before `id`'s.
        let mut j = (id % OFFSET_STEP) as usize;
        while st.step_lines[j] == u64::MAX {
            j -= 1;
        }
        let start = st.step_lines[j];
        let mut next = k * OFFSET_STEP + j as u64;
        // The window: mostly the lines before the step's, read next (subterms come before).
        let mut pos = if st.at != u64::MAX && start >= st.at && start < st.at + st.rb.len as u64 {
            (start - st.at) as usize
        } else {
            let from = start.saturating_sub((ONE_WINDOW as u64) * 3 / 4);
            st.rb.len = 0;
            read_range(&self.src, &mut st.rb, from, ONE_WINDOW).ok()?;
            st.at = from;
            (start - from) as usize
        };
        loop {
            if memchr(b'\n', st.rb.bytes(), pos).is_none() && st.at + (st.rb.len as u64) < self.size
            {
                if pos == 0 {
                    // A line longer than the window: read more of it.
                    let (have, more) = (st.at + st.rb.len as u64, st.rb.len.max(ONE_WINDOW));
                    read_range(&self.src, &mut st.rb, have, more).ok()?;
                    continue;
                }
                let from = st.at + pos as u64;
                st.rb.len = 0;
                read_range(&self.src, &mut st.rb, from, ONE_WINDOW).ok()?;
                st.at = from;
                pos = 0;
                continue;
            }
            if pos >= st.rb.len {
                return None;
            }
            st.ar.text.clear();
            st.ar.nums.clear();
            let line_at = st.at + pos as u64;
            let (rec, nl) = line_record(st.rb.bytes(), pos, &mut st.ar).ok()?;
            pos = nl + 1;
            if let Some(Rec::Expr { id: got, e }) = rec {
                if got != next {
                    return None;
                }
                st.step_lines[(got % OFFSET_STEP) as usize] = line_at;
                if got == id {
                    return Some(e);
                }
                next += 1;
            }
        }
    }

    /// The term of expression record `e` in `b`, its subterms the store's or decoded (`decoded`).
    fn build<B: slean_term::TermsMut>(
        &self,
        e: &ERec,
        ar: &crate::ndjson::Arenas,
        b: &mut B,
        decoded: &dyn Fn(u64) -> Option<slean_term::ExprId>,
    ) -> Result<slean_term::ExprId, String> {
        use slean_term::{ExprId, ExprView, LevelId, NameId};
        let name = |n: u64| -> Result<NameId, String> {
            self.maps
                .names
                .get(n)
                .map(NameId)
                .ok_or_else(|| format!("reference to undefined name {n}"))
        };
        let level = |l: u64| -> Result<LevelId, String> {
            self.maps
                .levels
                .get(l)
                .map(LevelId)
                .ok_or_else(|| format!("reference to undefined level {l}"))
        };
        let kid = |x: u64| -> Result<ExprId, String> {
            if self.remap.held(x) {
                return Ok(ExprId(self.remap.rank(x)));
            }
            decoded(x).ok_or_else(|| format!("expression {x} not decoded"))
        };
        let small = |v: u64, what: &str| u32::try_from(v).map_err(|_| format!("{what} too large"));
        // As the bulk load reads them: without binder names and infos when it keeps none (spec
        // 014 DEC-20); the names must still be names.
        let keep = self.binders;
        let binder = |n: u64, bi: crate::ndjson::BinderInfo| {
            name(n).map(|n| {
                if keep {
                    (n, slean_term::BinderInfo::from_bits(bi as u8))
                } else {
                    (
                        slean_term::NameId::ANONYMOUS,
                        slean_term::BinderInfo::Default,
                    )
                }
            })
        };
        let v = match *e {
            ERec::App(f, a) => ExprView::App(kid(f)?, kid(a)?),
            ERec::Lam(n, t, bd, bi) => {
                let (n, bi) = binder(n, bi)?;
                ExprView::Lam(n, kid(t)?, kid(bd)?, bi)
            }
            ERec::Pi(n, t, bd, bi) => {
                let (n, bi) = binder(n, bi)?;
                ExprView::Pi(n, kid(t)?, kid(bd)?, bi)
            }
            ERec::Let(n, t, v, bd, nd) => {
                let (n, _) = binder(n, crate::ndjson::BinderInfo::Default)?;
                ExprView::Let(n, kid(t)?, kid(v)?, kid(bd)?, nd)
            }
            ERec::Proj(s, i, x) => {
                ExprView::Proj(name(s)?, small(i, "a projection index")?, kid(x)?)
            }
            ERec::BVar(i) => ExprView::BVar(small(i, "a variable index")?),
            ERec::Sort(l) => ExprView::Sort(level(l)?),
            ERec::Const(n, us) => {
                let mut ls: smallvec::SmallVec<[LevelId; 4]> = smallvec::SmallVec::new();
                for &l in ar.nums(us) {
                    ls.push(level(l)?);
                }
                ExprView::Const(name(n)?, b.intern_levels(&ls))
            }
            ERec::NatSmall(v) => ExprView::NatSmall(v),
            ERec::NatBig(s) => {
                let v = slean_term::BigUint::parse_bytes(ar.str(s).as_bytes(), 10)
                    .ok_or("a malformed natural number literal")?;
                ExprView::NatBig(b.intern_big_nat(v))
            }
            ERec::Str(s) => ExprView::Str(b.intern_str(ar.str(s))),
            ERec::MData(_) => return Err("an annotation in a theorem's value".into()),
        };
        Ok(b.intern_expr(v))
    }
}
