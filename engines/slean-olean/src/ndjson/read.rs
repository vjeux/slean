//! The kernel's reader of the lean4export NDJSON format (format 3.x). Lean v4.35 and later
//! ship the exporter as `leanexport`. Lines are decoded by this crate's codec ([`crate::ndjson::fast`],
//! [`crate::ndjson::parse`]), which slean's `leanexport` writes with ([`crate::ndjson::write`]; spec 014 FR11).
//!
//! [`read_file`] parses the file on several threads and interns everything into a
//! [`slean_term::Store`], returning it frozen together with the declarations in file
//! order. Export ids need not be dense or ascending; every reference must point to an
//! object defined on an earlier line. `mdata` nodes are dropped (the kernel ignores
//! them), so an expression and its annotated form share an id.

#![warn(missing_docs)]

use crate::ndjson::{fast, parse};

use crate::ndjson::{Arenas, CVal, Comp, DRec, ERec, FastRec, LRec, Rec};
use slean_term::decl::*;
use slean_term::*;
use slean_term::{ExprKind, RawExpr};
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::fs::File;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::sync::mpsc;

/// `slean_ndjson`'s reducibility hints as the term store's.
fn hints_of(h: crate::ndjson::ReducibilityHints) -> ReducibilityHints {
    match h {
        crate::ndjson::ReducibilityHints::Opaque => ReducibilityHints::Opaque,
        crate::ndjson::ReducibilityHints::Abbrev => ReducibilityHints::Abbrev,
        crate::ndjson::ReducibilityHints::Regular(n) => ReducibilityHints::Regular(n),
    }
}

/// `slean_ndjson`'s definition safety as the term store's.
fn safety_of(s: crate::ndjson::DefinitionSafety) -> DefinitionSafety {
    match s {
        crate::ndjson::DefinitionSafety::Unsafe => DefinitionSafety::Unsafe,
        crate::ndjson::DefinitionSafety::Safe => DefinitionSafety::Safe,
        crate::ndjson::DefinitionSafety::Partial => DefinitionSafety::Partial,
    }
}

/// `slean_ndjson`'s quotient kind as the term store's.
fn quot_kind_of(k: crate::ndjson::QuotKind) -> QuotKind {
    match k {
        crate::ndjson::QuotKind::Type => QuotKind::Type,
        crate::ndjson::QuotKind::Ctor => QuotKind::Ctor,
        crate::ndjson::QuotKind::Lift => QuotKind::Lift,
        crate::ndjson::QuotKind::Ind => QuotKind::Ind,
    }
}

/// The `meta` record at the start of an export.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Meta {
    /// The exporter's name (`lean4export`).
    pub exporter_name: String,
    /// The exporter's version.
    pub exporter_version: String,
    /// The format version (`3.1.0`).
    pub format_version: String,
    /// The Lean version the export comes from.
    pub lean_version: String,
    /// The Lean commit the export comes from.
    pub lean_githash: String,
}

pub use slean_term::decl::ExportDecl;

/// A parsed export.
pub struct Export {
    /// Every name, level and expression of the file (with `ReadOptions::cold_proofs`, every
    /// expression but those only theorems' values reach).
    pub store: Frozen,
    /// The `meta` record, if the file has one.
    pub meta: Option<Meta>,
    /// The declarations, in file order.
    pub decls: Vec<ExportDecl>,
    /// The number of lines read.
    pub lines: u64,
    /// The constants whose type, as the file writes it, contains an `mdata` node, which the store
    /// drops (spec 014 FR22): Lean's kernel compares `Eq`'s and `Eq.refl`'s types with the
    /// expected ones structurally, `mdata` included, when it adds the quotient.
    pub mdata_types: Vec<NameId>,
    /// spec 014 FR26 ([`ReadOptions::cold_proofs`]): a file holds the expressions only theorems'
    /// values reach, at the ids after the store's in file order, and declaration `k`'s own are
    /// those from entry `k` to entry `k + 1` here.
    pub slab: Option<Vec<u32>>,
    /// spec 014 FR57, found by the fast path as it reads: every declaration's terms name only
    /// constants declared before it (an inductive block's also its own), by the export's ids
    /// ([`EarlierOnly`]); false from the general path.
    pub names_only_earlier: bool,
}

/// Why an export could not be read.
#[derive(Debug, Clone)]
pub struct ExportError {
    /// The 1-based line of the problem, when there is one.
    pub line: Option<u64>,
    /// What went wrong.
    pub msg: String,
}

impl fmt::Display for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(l) => write!(f, "line {l}: {}", self.msg),
            None => write!(f, "{}", self.msg),
        }
    }
}

impl std::error::Error for ExportError {}

fn err<T>(line: Option<u64>, msg: impl Into<String>) -> Result<T, ExportError> {
    Err(ExportError {
        line,
        msg: msg.into(),
    })
}

/// How the reader builds the store.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReadOptions {
    /// Index only the leaves of the store's expressions (variables, sorts, constants,
    /// literals), after the read ([`slean_term::Frozen::build_deferred_index`], or the first
    /// lookup that needs it), so that the caller can start on the store while it is built.
    /// An overlay then gives its compound terms their own ids, even where the store has the
    /// same term (spec 014 DEC-15).
    pub defer_index: bool,
    /// spec 014 FR26: the store holds the expressions reachable from the declarations' terms
    /// but theorems' values in memory, and the others after them, in file order, in a file no
    /// name reaches (beside the export, or in the temporary directory), shared with the system's
    /// page cache ([`Export::slab`]): the reader drops their pages from memory once built, and a
    /// checker a declaration's once it is checked ([`slean_term::Frozen::evict_exprs`]); a read of
    /// one reads its page again. Only for a file the fast path reads (with no `mdata`);
    /// otherwise every expression is in memory.
    pub cold_proofs: bool,
    /// The store keeps no binder name or binder info (of a `Lam`, a `Pi` or a `let`: they read
    /// back anonymous and the default, spec 014 DEC-20), for a checker, which reads neither;
    /// the names must still be names. An elaborator needs them (implicit arguments).
    pub skip_binder_names: bool,
}

/// Reads an export file with `threads` parsing threads.
pub fn read_file(path: &Path, threads: usize) -> Result<Export, ExportError> {
    read_file_with(path, threads, ReadOptions::default())
}

/// [`read_file`] with options.
pub fn read_file_with(
    path: &Path,
    threads: usize,
    opts: ReadOptions,
) -> Result<Export, ExportError> {
    let file = File::open(path).map_err(|e| ExportError {
        line: None,
        msg: format!("{}: {e}", path.display()),
    })?;
    let size = file
        .metadata()
        .map_err(|e| ExportError {
            line: None,
            msg: format!("{}: {e}", path.display()),
        })?
        .len();
    let dir = match path.parent() {
        Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
        _ => std::path::PathBuf::from("."),
    };
    read_source(&FileSource(file, dir), size, threads, opts)
}

/// Reads an export held in memory.
pub fn read_bytes(data: &[u8], threads: usize) -> Result<Export, ExportError> {
    read_source(
        &SliceSource(data),
        data.len() as u64,
        threads,
        ReadOptions::default(),
    )
}

trait Source: Sync {
    /// Reads up to `buf.len()` bytes at `offset`; returns the number read (0 at EOF).
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize>;

    /// The directory of the file read, if it is one (spec 014 FR26: the file of the expressions
    /// the store does not keep in memory goes there).
    fn dir(&self) -> Option<&Path> {
        None
    }
}

/// A file read, and its directory.
struct FileSource(File, std::path::PathBuf);

impl Source for FileSource {
    fn dir(&self) -> Option<&Path> {
        Some(&self.1)
    }

    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize> {
        #[cfg(unix)]
        {
            std::os::unix::fs::FileExt::read_at(&self.0, buf, offset)
        }
        #[cfg(windows)]
        {
            std::os::windows::fs::FileExt::seek_read(&self.0, buf, offset)
        }
    }
}

struct SliceSource<'a>(&'a [u8]);

impl Source for SliceSource<'_> {
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize> {
        let off = offset.min(self.0.len() as u64) as usize;
        let n = buf.len().min(self.0.len() - off);
        buf[..n].copy_from_slice(&self.0[off..off + n]);
        Ok(n)
    }
}

/// The records of one chunk of the file.
struct Chunk {
    recs: Vec<Rec>,
    ar: Arenas,
    lines: u64,
    /// A parse error at the given line of the chunk; records before it are valid.
    err: Option<(u64, String)>,
    /// Fast path: expression records placed in the store (not kept in `recs`).
    n_exprs: u64,
    /// Fast path: the smallest expression id placed (`u64::MAX` if none).
    expr_min: u64,
    /// Fast path: the largest expression id placed, plus one.
    expr_end: u64,
    /// Fast path, spec 014 FR57: each constant and projection expression's name with its id
    /// (export ids), and the first natural and string literals' ids (`u64::MAX`: none).
    named: Vec<(u32, u32)>,
    nat_lit: u64,
    str_lit: u64,
    /// Fast path, spec 014 FR26 (`cold_proofs`): the expressions placed in the file, the smallest
    /// and the largest of their ids (plus one), and those [`fix_up`] translates.
    cold_n: u64,
    cold_min: u64,
    cold_end: u64,
    cold_fix: Vec<u32>,
    /// Fast path: a record the fast path cannot place (the slow path must run).
    fallback: bool,
    /// Fast path: the placed expressions [`fix_up`] translates (all but applications,
    /// variables and small literals, which refer to nothing chunk-local), in id order.
    fix: Vec<u32>,
    /// Fast path, without binder names ([`ReadOptions::skip_binder_names`]): the names the
    /// binders and `let`s placed give their variables, which [`fix_up`] checks are names.
    binder_names: Vec<u32>,
    /// Fast path: for each declaration record of `recs`, in order, the expressions placed before
    /// its line (a declaration refers only to expressions of earlier lines: spec 014 FR21); with
    /// cold proofs (spec 014 FR26), the expression lines before it, held or not.
    decl_exprs: Vec<u64>,
    /// The chunk's expression lines (held or not) and the export id after the last one: a
    /// chunk's expressions have consecutive ids in file order (spec 014 FR21).
    seen: u64,
    next_id: u64,
}

/// Which expression ids the fast path's parsers have written (spec 014 FR21): a malformed file
/// that defines an id in two chunks never has two threads write one slot of the store (plain
/// memory), the second writer finding the id claimed and sending the read to the slow path.
/// One bit per id below the bound: a file of `size` bytes has at most `size / 18` expressions (the
/// shortest expression line has 18 bytes), so a dense file's ids are below `size / 18 + 1`.
/// Where the fast path writes expression records while parsing.
#[derive(Clone, Copy)]
struct Placer<'s> {
    store: &'s Store,
    /// The id maps, for the names a parser interns itself.
    maps: &'s Maps,
    /// The chunks the thread interning records in file order has consumed: a parser
    /// interns its names itself only while that thread is behind.
    records_at: &'s AtomicUsize,
    /// How far behind (in chunks) that thread must be for a parser to intern names.
    help_lag: usize,
    /// This chunk's index (literal and level-list references are chunk-relative
    /// until the fix-up pass).
    chunk: u32,
    /// Ids at or beyond this bound are not dense: use the slow path.
    id_bound: u64,
    /// This chunk's writer: the ids it claims (each id once, by any parser), handed over with
    /// the chunk when they are all of one range.
    writer: &'s BulkWriter<'s>,
    /// spec 014 FR26: the expressions the store holds, at their store ids (the others are
    /// read again when a check needs them); `None`: every expression, at its export id.
    remap: Option<&'s cold::Remap>,
    /// spec 014 FR26 (`cold_proofs`): the writer of the expressions the store does not hold, at
    /// their ids in the file (from `cold_base`, in file order).
    cold: Option<&'s BulkWriter<'s>>,
    cold_base: u64,
    /// The store keeps binder names ([`ReadOptions::skip_binder_names`]).
    binders: bool,
}

impl Placer<'_> {
    /// The store id of the record with export id `id`, and whether it is in the file's part
    /// (`COLD`, spec 014 FR26: the held expressions' ids first, densely in file order, then the
    /// others in file order; a read without cold proofs compiles the test out).
    #[inline(always)]
    fn target<const COLD: bool>(&self, id: u64) -> (u64, bool) {
        match self.remap {
            Some(r) if COLD => {
                let before = r.held_before(id);
                if r.held(id) {
                    (before, false)
                } else {
                    (self.cold_base + id - before, true)
                }
            }
            _ => (id, false),
        }
    }

    /// The store id of a child (export id `id`) of a record.
    #[inline(always)]
    fn child<const COLD: bool>(&self, id: u64) -> u64 {
        self.target::<COLD>(id).0
    }
}

/// Writes the expression record `raw` at its id `id` (below the placer's bound): false, writing
/// nothing, if another record claimed the id first (a duplicate: the slow path reports it).
#[inline(always)]
fn write_raw(p: Placer<'_>, id: u64, raw: RawExpr) -> bool {
    p.writer.claim_write(id, raw)
}

/// Writes an expression record at its export id, with export ids for names and levels
/// and chunk-relative references for level lists and literals (see `fix_up`). A chunk's
/// expressions must have consecutive ids in file order (spec 014 FR21: then an id refers to an
/// earlier line exactly when it is smaller); any other falls back.
#[inline(always)]
fn place<const COLD: bool>(p: Placer<'_>, id: u64, e: ERec, chunk: &mut Chunk) {
    if id >= p.id_bound || (chunk.seen > 0 && id != chunk.next_id) {
        chunk.fallback = true;
        return;
    }
    chunk.seen += 1;
    chunk.next_id = id + 1;
    // spec 014 FR57: the names an expression names (a literal its type's, found later).
    match e {
        ERec::Const(n, _) | ERec::Proj(n, _, _) => match (u32::try_from(n), u32::try_from(id)) {
            (Ok(n), Ok(x)) => chunk.named.push((n, x)),
            _ => {
                chunk.fallback = true;
                return;
            }
        },
        ERec::NatSmall(_) | ERec::NatBig(_) => chunk.nat_lit = chunk.nat_lit.min(id),
        ERec::Str(_) => chunk.str_lit = chunk.str_lit.min(id),
        _ => {}
    }
    // spec 014 FR26: an expression the store does not hold goes to the file (`cold_proofs`).
    let (id, cold) = p.target::<COLD>(id);
    let small = |v: u64| u32::try_from(v).ok().filter(|&x| x < slean_term::LOCAL_BIT);
    // Children at their store ids.
    let ch = |v: u64| p.child::<COLD>(v);
    let mut ok = true;
    let mut c32 = |v: u64| match small(v) {
        Some(x) => x,
        None => {
            ok = false;
            0
        }
    };
    let (kind, bits, a, b, c, d) = match e {
        ERec::BVar(i) => (ExprKind::BVar, 0, c32(i), 0, 0, 0),
        ERec::Sort(l) => (ExprKind::Sort, 0, c32(l), 0, 0, 0),
        ERec::Const(n, us) => (ExprKind::Const, 0, c32(n), p.chunk, us.start, us.len),
        ERec::App(f, x) => (ExprKind::App, 0, c32(ch(f)), c32(ch(x)), 0, 0),
        ERec::Lam(n, t, bd, bi) => (ExprKind::Lam, bi as u8, c32(n), c32(ch(t)), c32(ch(bd)), 0),
        ERec::Pi(n, t, bd, bi) => (ExprKind::Pi, bi as u8, c32(n), c32(ch(t)), c32(ch(bd)), 0),
        ERec::Let(n, t, v, bd, nd) => (
            ExprKind::Let,
            if nd { 4 } else { 0 },
            c32(n),
            c32(ch(t)),
            c32(ch(v)),
            c32(ch(bd)),
        ),
        ERec::Proj(s, i, x) => (ExprKind::Proj, 0, c32(s), c32(i), c32(ch(x)), 0),
        ERec::NatSmall(v) => (ExprKind::NatLit, 0, v as u32, (v >> 32) as u32, 0, 0),
        ERec::NatBig(s) => (ExprKind::NatLit, 8, p.chunk, s.start, s.len, 0),
        ERec::Str(s) => (ExprKind::StrLit, 0, p.chunk, s.start, s.len, 0),
        ERec::MData(_) => {
            chunk.fallback = true;
            return;
        }
    };
    let raw = RawExpr {
        kind,
        bits,
        a,
        b,
        c,
        d,
    };
    let written = match (cold, p.cold) {
        (false, _) => write_raw(p, id, raw),
        (true, Some(w)) => w.claim_write(id, raw),
        (true, None) => false,
    };
    if !ok || !written {
        chunk.fallback = true;
        return;
    }
    if cold {
        chunk.cold_n += 1;
    } else {
        chunk.n_exprs += 1;
    }
    // Without binder names (spec 014 DEC-20), binders and `let`s are not rewritten: `fix_up`
    // only checks their names' ids.
    let binder = matches!(kind, ExprKind::Lam | ExprKind::Pi | ExprKind::Let);
    if binder && !p.binders {
        chunk.binder_names.push(a);
    } else if !(matches!(kind, ExprKind::App | ExprKind::BVar)
        || (kind == ExprKind::NatLit && bits & 8 == 0))
    {
        if cold {
            chunk.cold_fix.push(id as u32);
        } else {
            chunk.fix.push(id as u32);
        }
    }
    if cold {
        chunk.cold_min = chunk.cold_min.min(id);
        chunk.cold_end = chunk.cold_end.max(id + 1);
    } else {
        chunk.expr_min = chunk.expr_min.min(id);
        chunk.expr_end = chunk.expr_end.max(id + 1);
    }
}

fn io_err(e: std::io::Error) -> String {
    format!("read error: {e}")
}

/// A parser thread's read buffer, kept from one chunk to the next: its first `len` bytes are
/// the chunk's, and it is zeroed only where it grows (not on every chunk: zeroing 16 MB a
/// chunk was 5% of a read's DRAM fills).
#[derive(Default)]
struct ReadBuf {
    data: Vec<u8>,
    len: usize,
}

impl ReadBuf {
    fn bytes(&self) -> &[u8] {
        &self.data[..self.len]
    }
}

/// Reads exactly the bytes `[off, off + n)` (fewer at EOF), appending to `buf`.
fn read_range(src: &dyn Source, buf: &mut ReadBuf, off: u64, n: usize) -> Result<usize, String> {
    let start = buf.len;
    if buf.data.len() < start + n {
        buf.data.resize(start + n, 0);
    }
    let mut got = 0;
    while got < n {
        let r = src
            .read_at(&mut buf.data[start + got..start + n], off + got as u64)
            .map_err(io_err)?;
        if r == 0 {
            break;
        }
        got += r;
    }
    buf.len = start + got;
    Ok(got)
}

fn parse_chunk<const COLD: bool>(
    src: &dyn Source,
    size: u64,
    start: u64,
    end: u64,
    placer: Option<Placer<'_>>,
    rb: &mut ReadBuf,
) -> Chunk {
    let mut chunk = Chunk {
        recs: Vec::new(),
        ar: Arenas::default(),
        lines: 0,
        err: None,
        n_exprs: 0,
        expr_min: u64::MAX,
        expr_end: 0,
        named: Vec::new(),
        nat_lit: u64::MAX,
        str_lit: u64::MAX,
        cold_n: 0,
        cold_min: u64::MAX,
        cold_end: 0,
        cold_fix: Vec::new(),
        fallback: false,
        fix: Vec::new(),
        binder_names: Vec::new(),
        decl_exprs: Vec::new(),

        seen: 0,
        next_id: 0,
    };
    let read_start = start.saturating_sub(1);
    // The fast path interns names as it parses them (see below), while the thread interning
    // records in file order is behind.
    let mut names = placer.map(|p| (p.store.builder(), p));
    let help = placer.is_some_and(|p| {
        p.chunk as usize
            >= p.records_at
                .load(Ordering::Relaxed)
                .saturating_add(p.help_lag)
    });
    rb.len = 0;
    let want = (end - read_start) as usize + (1 << 16);
    if let Err(e) = read_range(src, rb, read_start, want) {
        chunk.err = Some((0, e));
        return chunk;
    }
    // The first line of a chunk starts right after a newline (or at the file start).
    let mut pos = if start == 0 {
        0
    } else {
        match memchr(b'\n', rb.bytes(), 0) {
            Some(i) => i + 1,
            None => return chunk,
        }
    };
    let end_rel = (end - read_start) as usize;
    chunk.recs.reserve((end - start) as usize / 48);
    // A batch of applications and binders, read before their ids are claimed (below): kept
    // across runs, as every other line starts the loop again.
    const BATCH: usize = 64;
    let mut batch = [(ExprKind::App, 0u32, 0u32); BATCH];
    while pos < end_rel && (read_start + pos as u64) < size {
        // Applications first (nine lines in ten), straight into the store: a run of them at a
        // time, the chunk's counts kept in locals until the run ends.
        if let Some(p) = placer {
            let bytes = rb.bytes();
            let limit = end_rel.min(size.saturating_sub(read_start) as usize);
            // The id the chunk's next expression must have (consecutive ids, spec 014 FR21).
            let mut next = (chunk.seen > 0).then_some(chunk.next_id);
            let (mut lines, mut n, mut lo, mut hi) = (0u64, 0u64, u64::MAX, 0u64);
            // Every expression in the store, at its id: a run of applications, and of binders when
            // the store keeps no binder names (their names' ids only checked, `fix_up`), is read
            // a batch at a time (consecutive ids, children in range), the batch's ids claimed a
            // word of the claims at a time and written ([`BulkWriter::claim_write_run`]); any
            // other such line falls back.
            while pos < limit {
                let mut k = 0usize;
                let mut first = 0u64;
                loop {
                    // Applications, a run at a time.
                    while k < BATCH
                        && pos < limit
                        && let Some((id, f, a, nl)) = fast::app_line(&bytes[pos..])
                    {
                        // The batch's ids follow on from `next` (the claim checks them against
                        // the bound), and the children fit below the local bit.
                        if k == 0 {
                            if next.is_some_and(|x| x != id) {
                                chunk.fallback = true;
                                return chunk;
                            }
                            first = id;
                        } else if id != first + k as u64 {
                            chunk.fallback = true;
                            return chunk;
                        }
                        if (f | a) >= u64::from(slean_term::LOCAL_BIT) {
                            chunk.fallback = true;
                            return chunk;
                        }
                        batch[k] = (ExprKind::App, f as u32, a as u32);
                        k += 1;
                        pos += nl + 1;
                    }
                    if p.binders || k >= BATCH || pos >= limit {
                        break;
                    }
                    // Then binders, a run at a time, their names' ids kept for `fix_up`.
                    let k0 = k;
                    while k < BATCH
                        && pos < limit
                        && let Some((id, e, nl)) = fast::binder_line(&bytes[pos..])
                    {
                        let (kind, name, ty, body) = match e {
                            ERec::Lam(n, t, b, _) => (ExprKind::Lam, n, t, b),
                            ERec::Pi(n, t, b, _) => (ExprKind::Pi, n, t, b),
                            _ => unreachable!("binder_line reads binders"),
                        };
                        if k == 0 {
                            if next.is_some_and(|x| x != id) {
                                chunk.fallback = true;
                                return chunk;
                            }
                            first = id;
                        } else if id != first + k as u64 {
                            chunk.fallback = true;
                            return chunk;
                        }
                        if (name | ty | body) >= u64::from(slean_term::LOCAL_BIT) {
                            chunk.fallback = true;
                            return chunk;
                        }
                        chunk.binder_names.push(name as u32);
                        batch[k] = (kind, ty as u32, body as u32);
                        k += 1;
                        pos += nl + 1;
                    }
                    if k == k0 {
                        break;
                    }
                }
                if k == 0 {
                    break;
                }
                next = Some(first + k as u64);
                if first + k as u64 > p.id_bound {
                    chunk.fallback = true;
                    return chunk;
                }
                lines += k as u64;
                if !COLD {
                    if !p.writer.claim_write_run(first, &batch[..k]) {
                        chunk.fallback = true;
                        return chunk;
                    }
                    n += k as u64;
                    lo = lo.min(first);
                    hi = hi.max(first + k as u64);
                    continue;
                }
                // spec 014 FR26 (`cold_proofs`): the batch's runs of the held part's ids and of
                // the file's, each consecutive in its part, their children at their store ids.
                let (Some(r), Some(cw)) = (p.remap, p.cold) else {
                    chunk.fallback = true;
                    return chunk;
                };
                let mut j = 0usize;
                while j < k {
                    let id0 = first + j as u64;
                    let held = r.held(id0);
                    let mut e = j + 1;
                    while e < k && r.held(first + e as u64) == held {
                        e += 1;
                    }
                    for t in &mut batch[j..e] {
                        let (a, b) = (
                            p.child::<true>(u64::from(t.1)),
                            p.child::<true>(u64::from(t.2)),
                        );
                        if (a | b) >= u64::from(slean_term::LOCAL_BIT) {
                            chunk.fallback = true;
                            return chunk;
                        }
                        (t.1, t.2) = (a as u32, b as u32);
                    }
                    let run = &batch[j..e];
                    let len = run.len() as u64;
                    let (sid, _) = p.target::<true>(id0);
                    if held {
                        if !p.writer.claim_write_run(sid, run) {
                            chunk.fallback = true;
                            return chunk;
                        }
                        n += len;
                        lo = lo.min(sid);
                        hi = hi.max(sid + len);
                    } else {
                        if !cw.claim_write_run(sid, run) {
                            chunk.fallback = true;
                            return chunk;
                        }
                        chunk.cold_n += len;
                        chunk.cold_min = chunk.cold_min.min(sid);
                        chunk.cold_end = chunk.cold_end.max(sid + len);
                    }
                    j = e;
                }
            }
            if lines > 0 {
                chunk.lines += lines;
                chunk.seen += lines;
                if let Some(x) = next {
                    chunk.next_id = x;
                }
                chunk.n_exprs += n;
                chunk.expr_min = chunk.expr_min.min(lo);
                chunk.expr_end = chunk.expr_end.max(hi);
                continue;
            }
        }
        // Binders next (one line in eight), read in a window as applications are.
        if let Some(p) = placer
            && let Some((id, e, nl)) = fast::binder_line(&rb.bytes()[pos..])
        {
            chunk.lines += 1;
            place::<COLD>(p, id, e, &mut chunk);
            pos += nl + 1;
            continue;
        }
        // Names (one line in eighteen) read in a window of bytes, their strings interned straight
        // from the line (spec 014 FR11).
        if let Some((b, p)) = names.as_mut()
            && let Some((id, pre, comp, nl)) = fast::name_line(&rb.bytes()[pos..])
        {
            chunk.lines += 1;
            let comp = match comp {
                fast::NameComp::Str(s) => Comp::Sid(b.intern_str(s).0),
                fast::NameComp::Num(v) => Comp::Num(v),
            };
            name_rec(&mut chunk, b, p, help, id, pre, comp);
            pos += nl + 1;
            continue;
        }
        // Constants (one line in fifty) read in a window of bytes too.
        if let Some(p) = placer
            && let Some((id, e, nl)) = fast::const_line(&rb.bytes()[pos..], &mut chunk.ar)
        {
            chunk.lines += 1;
            place::<COLD>(p, id, e, &mut chunk);
            pos += nl + 1;
            continue;
        }
        // The common records parse straight from the buffer, finding their newline as
        // they end; any other line is found with a scan and parsed in full.
        if let Some((r, nl)) = fast::fast_record(&rb.bytes()[pos..], &mut chunk.ar) {
            chunk.lines += 1;
            match r {
                FastRec::Expr { id, e } if placer.is_some() => {
                    place::<COLD>(placer.expect("checked"), id, e, &mut chunk);
                }
                FastRec::Name { id, pre, comp } if let Some((b, p)) = names.as_mut() => {
                    let comp = match comp {
                        Comp::Str(s) => Comp::Sid(b.intern_str(chunk.ar.str(s)).0),
                        c => c,
                    };
                    name_rec(&mut chunk, b, p, help, id, pre, comp);
                }
                r => push_rec(&mut chunk, r.into()),
            }
            pos += nl + 1;
            continue;
        }
        // Find the end of the line, reading more if it runs past the buffer.
        let line_end = loop {
            if let Some(i) = memchr(b'\n', rb.bytes(), pos) {
                break i;
            }
            let have = read_start + rb.len as u64;
            if have >= size {
                break rb.len;
            }
            if let Err(e) = read_range(src, rb, have, 1 << 20) {
                chunk.err = Some((chunk.lines, e));
                return chunk;
            }
        };
        let line = &rb.bytes()[pos..line_end];
        chunk.lines += 1;
        let rec = match fast::fast_line(line, &mut chunk.ar) {
            Some(r) => Some(Ok(Rec::from(r))),
            None => match fast::decl_line(line, &mut chunk.ar) {
                Some(d) => Some(Ok(Rec::FastDecl(d))),
                None if line.iter().all(|c| c.is_ascii_whitespace()) => None,
                None => Some(parse::parse_line(line, &mut chunk.ar)),
            },
        };
        if let Some(rec) = rec {
            match rec {
                Ok(Rec::Expr { id, e }) if placer.is_some() => {
                    place::<COLD>(placer.expect("checked"), id, e, &mut chunk);
                }
                Ok(r) => push_rec(&mut chunk, r),
                Err(e) => {
                    chunk.err = Some((chunk.lines - 1, format!("{} (at byte {})", e.msg, e.at)));
                    return chunk;
                }
            }
        }
        pos = line_end + 1;
    }
    chunk
}

/// A name record read by a parser, its string interned (`Comp::Sid`) or a number. While the
/// thread interning records in file order is behind (`help`), the parser interns the name too
/// when its prefix is already interned (by any thread), and leaves the rest to that thread.
#[inline(always)]
fn name_rec(
    chunk: &mut Chunk,
    b: &mut slean_term::Builder<'_>,
    p: &Placer<'_>,
    help: bool,
    id: u64,
    pre: u64,
    comp: Comp,
) {
    // spec 014 FR71: kept as read, whatever its prefix (a prefix past what a raw record holds is
    // interned at once, by the thread interning records in file order: its prefix may be a
    // later chunk's parse).
    if p.maps.raw.is_some() {
        if u32::try_from(pre).is_err() {
            chunk.recs.push(Rec::Name { id, pre, comp });
        } else if !p.maps.define_name(b, id, pre, comp) {
            // Defined twice: the slow path reads the file and reports it.
            chunk.fallback = true;
        }
        return;
    }
    match p.maps.names.get(pre).filter(|_| help) {
        Some(prefix) => {
            let n = match comp {
                Comp::Sid(s) => b.intern_name(NameView::Str(NameId(prefix), StrId(s))),
                Comp::Num(v) => b.intern_name(NameView::Num(NameId(prefix), v)),
                Comp::Str(_) => unreachable!("interned by the caller"),
            };
            if !p.maps.names.insert(id, n.0) {
                // Defined twice: the slow path reads the file and reports it.
                chunk.fallback = true;
            }
        }
        None => chunk.recs.push(Rec::Name { id, pre, comp }),
    }
}

/// Keeps a record for the thread interning records in file order; for a declaration, with the
/// expression lines before its line ([`Chunk::decl_exprs`]).
fn push_rec(chunk: &mut Chunk, r: Rec) {
    if matches!(r, Rec::Decl(_) | Rec::FastDecl(_)) {
        chunk.decl_exprs.push(chunk.seen);
    }
    chunk.recs.push(r);
}

#[inline]
fn memchr(c: u8, s: &[u8], from: usize) -> Option<usize> {
    memchr::memchr(c, s.get(from..)?).map(|i| i + from)
}

fn read_source(
    src: &dyn Source,
    size: u64,
    threads: usize,
    opts: ReadOptions,
) -> Result<Export, ExportError> {
    if let Some(e) = read_fast(src, size, threads, opts) {
        return Ok(e);
    }
    read_slow(src, size, threads, !opts.skip_binder_names)
}

/// spec 014 DEC-5: how many rounds of chunks (one a worker) a worker parses ahead of the thread
/// interning records. Unbounded, the workers ran all of the file ahead of it, holding every
/// chunk's records and buffers (and, with cold proofs, its proofs' expressions before they are
/// built and moved to the file): the Mathlib export at -j 64 read in 1.47 s with a peak of
/// 2.9 GB, 0.95 s and 2.5 GB at four rounds (cold proofs: 3.9 GB, 2.9 GB).
const AHEAD: usize = 4;

fn chunking(size: u64, threads: usize) -> (u64, usize) {
    let chunk_size: u64 = (size / (threads as u64 * 16)).clamp(1 << 20, 16 << 20);
    (chunk_size, size.div_ceil(chunk_size).max(1) as usize)
}

/// The fast path, for files whose expressions are numbered densely from 0 in file
/// order with no duplicates (what lean4export writes): expressions are written in
/// parallel straight into the store at their export ids while parsing, names and
/// levels are interned in order, and a builder thread translates the names, levels
/// and literals of each chunk's expressions and computes their cached data once the
/// chunk's records are interned, while later chunks are still parsed; the store then
/// builds its index in bulk. Returns `None` when the file is anything else (or
/// malformed), for the slow path to read or report it.
fn read_fast(src: &dyn Source, size: u64, threads: usize, opts: ReadOptions) -> Option<Export> {
    // The parsers help with names once the records are two rounds of chunks behind.
    read_fast_with(src, size, threads, 2 * threads.max(1), opts)
}

/// [`read_fast`], with parsers interning names while the thread interning records in file
/// order is at least `help_lag` chunks behind theirs (0: always; `usize::MAX`: never).
fn read_fast_with(
    src: &dyn Source,
    size: u64,
    threads: usize,
    help_lag: usize,
    opts: ReadOptions,
) -> Option<Export> {
    let times = slean_base::log("read-times");
    let t0 = std::time::Instant::now();
    let threads = threads.max(1);
    let (chunk_size, n_chunks) = chunking(size, threads);
    // spec 014 FR26: which expressions the store holds, found by a pass of its own.
    let hot = if opts.cold_proofs {
        cold::hot_pass(src, size, threads)
    } else {
        None
    };
    let t_hot = t0.elapsed();
    let remap = hot.as_ref().map(|h| &h.remap);
    let store = Store::new();
    // Mathlib's export holds a name for every 1.5 KB and a string for every 14 KB: growing the
    // index's tables as they came cost 0.4 G instructions. Without binder names, a name for every
    // 7.6 KB is interned (spec 014 FR71): room for six times as many held 36 MB of table.
    let names = if opts.skip_binder_names {
        size / 4096
    } else {
        size / 1024
    };
    store.reserve_index(names as usize, (size / 8192) as usize);
    // The shortest expression line (`{"bvar":0,"ie":5}` and a newline) has 18 bytes:
    // an over-estimate of the expression count, for one contiguous block.
    let reserve = match remap {
        Some(r) => r.held_count() + 1,
        None => (size / 18).min(u64::from(LOCAL_BIT) - 1) as u32 + 1,
    };
    // spec 014 FR26 (`cold_proofs`): the expressions the store does not hold go to a file, at the
    // ids after the held ones, in file order: a theorem's own expressions are contiguous there.
    let slab = match remap {
        Some(r) => {
            let total = u32::try_from(r.total()).ok()?;
            let (n, from) = (total + 1, r.held_count());
            // A directory that refuses the file (read-only), then the temporary one; with
            // neither, the expressions stay in memory (the ids are the same).
            if !src
                .dir()
                .is_some_and(|d| store.reserve_exprs_backing_from(n, from, d))
            {
                store.reserve_exprs_backing_from(n, from, &std::env::temp_dir());
            }
            true
        }
        _ => {
            store.reserve_exprs(reserve);
            false
        }
    };
    let cold_base = remap.map_or(0, |r| u64::from(r.held_count()));
    let id_bound = (size / 4).min(u64::from(LOCAL_BIT) - 1) + 1;
    let binders = !opts.skip_binder_names;
    let bulk = store.bulk_exprs((size / 18 + 1).min(id_bound), binders);
    let next = AtomicUsize::new(0);
    let records_at = AtomicUsize::new(0);
    let bail = AtomicBool::new(false);
    // Names, levels and declarations are interned in file order on this thread while
    // the workers parse later chunks. The expression count is only known once every
    // chunk is parsed, so references to expressions are checked against it at the end.
    // spec 014 FR71: without binder names, a name is interned once something else names it.
    let maps = if opts.skip_binder_names {
        Maps::lazy()
    } else {
        Maps::new()
    };
    let mut load = Load::new(&store, &maps, !opts.skip_binder_names);
    load.dense_exprs = Some((id_bound.min(u64::from(u32::MAX))) as u32);
    let mut consumed = 0usize;
    // The expressions of the chunks consumed so far: chunk k's are `lo..hi`.
    let mut n: u64 = 0;
    // The export ids of the chunks consumed so far (`n` with every expression held).
    let mut n_all: u64 = 0;
    // spec 014 FR26 (`cold_proofs`): the ids in the file of the chunks consumed so far.
    let mut n_cold: u64 = cold_base;
    let mut earlier = EarlierOnly::new();
    let mut t_parsed = t0;
    let mut t_built = t0;
    // The time the thread interning records in file order spends interning them.
    let mut records_busy = std::time::Duration::ZERO;
    // spec 014 FR26: the expressions the store does not hold, chunk by chunk in file order.
    // Each chunk travels with the expression ids its parser wrote (`BulkWriter::finish`): read
    // and rewritten by the fixer that holds them, then published in order.
    type Handed<'b> = Result<Option<Held<'b>>, std::ops::Range<u32>>;
    let (tx, rx) = mpsc::channel::<(usize, Chunk, Handed<'_>, Option<Handed<'_>>)>();
    // A chunk's ids and the ids it wrote: in the store, then in the file (`cold_proofs`).
    type Placed2<'b> = (u32, u32, Option<Held<'b>>, u32, u32, Option<Held<'b>>);
    let (btx, brx) = mpsc::channel::<(u32, Chunk, Placed2<'_>)>();
    let brx = std::sync::Mutex::new(brx);
    // A range to build, and the held expressions it needs built first (a range of the file's
    // part, `cold_proofs`: its chunk's held ones and those before).
    let (jtx, jrx) = mpsc::channel::<(u32, u32, u32)>();
    let jrx = std::sync::Mutex::new(jrx);
    // The rests of built ranges waiting for the ranges before (and the held expressions they
    // need), by first id, and whether a thread is building rests.
    type Rests = (BTreeMap<u32, (u32, Vec<u32>, u32)>, bool);
    let rests: std::sync::Mutex<Rests> = std::sync::Mutex::new((BTreeMap::new(), false));
    // spec 014 DEC-5: a worker parses a chunk only while it is fewer than `AHEAD` rounds of
    // chunks past the thread interning records, which wakes the waiting ones as it goes.
    let ahead = AHEAD * threads.max(1);
    let gate = (std::sync::Mutex::new(()), std::sync::Condvar::new());
    std::thread::scope(|s| {
        for _ in 0..threads {
            let (next, bail, store, maps, records_at, bulk, gate) =
                (&next, &bail, &store, &maps, &records_at, &bulk, &gate);
            let tx = tx.clone();
            s.spawn(move || {
                let mut rb = ReadBuf::default();
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= n_chunks || bail.load(Ordering::Relaxed) {
                        break;
                    }
                    let mut g = gate.0.lock().unwrap_or_else(|p| p.into_inner());
                    while k >= records_at.load(Ordering::Acquire).saturating_add(ahead)
                        && !bail.load(Ordering::Relaxed)
                    {
                        g = gate.1.wait(g).unwrap_or_else(|p| p.into_inner());
                    }
                    drop(g);
                    let start = k as u64 * chunk_size;
                    let end = (start + chunk_size).min(size);
                    let writer = bulk.writer();
                    let cold_writer = slab.then(|| bulk.writer());
                    let placer = Placer {
                        store,
                        maps,
                        records_at,
                        help_lag,
                        chunk: k as u32,
                        id_bound,
                        writer: &writer,
                        remap,
                        cold: cold_writer.as_ref(),
                        cold_base,
                        binders,
                    };
                    let c = if remap.is_some() {
                        parse_chunk::<true>(src, size, start, end, Some(placer), &mut rb)
                    } else {
                        parse_chunk::<false>(src, size, start, end, Some(placer), &mut rb)
                    };
                    if c.fallback || c.err.is_some() {
                        bail.store(true, Ordering::Relaxed);
                    }
                    if tx
                        .send((k, c, writer.finish(), cold_writer.map(BulkWriter::finish)))
                        .is_err()
                    {
                        break;
                    }
                }
            });
        }
        drop(tx);
        // Chunk k's expressions are fixed up (on `FIXERS` threads, in any order) once
        // this thread has interned the names and levels of chunks 0..=k (a name or
        // level is defined before its uses), then built in id order by the builder. A
        // chunk's writers sent it to this thread before it passed it on to a fixer, and
        // the fixer reported to the builder after its own writes, so every write to a
        // chunk's ids happens before the builder publishes them (Release) and builds
        // them (after the store's Acquire load).
        const FIXERS: usize = 2;
        let (ftx, frx) = mpsc::channel::<(u32, bool, Placed2<'_>)>();
        for _ in 0..FIXERS {
            let (bail, store, maps, brx) = (&bail, &store, &maps, &brx);
            let ftx = ftx.clone();
            s.spawn(move || {
                loop {
                    let job = brx.lock().unwrap_or_else(|p| p.into_inner()).recv();
                    let Ok((k, c, (lo, hi, mut held, clo, chi, mut cold))) = job else {
                        break;
                    };
                    let ok = !bail.load(Ordering::Relaxed)
                        && fix_up(store, maps, &c, k, &c.fix, held.as_mut())
                        && fix_up(store, maps, &c, k, &c.cold_fix, cold.as_mut());
                    drop(c);
                    if ftx.send((k, ok, (lo, hi, held, clo, chi, cold))).is_err() {
                        break;
                    }
                }
            });
        }
        drop(ftx);
        // Fixed chunks are published in order here and built on a few threads (spec 014
        // FR13): each builds at once what it can of its chunk (expressions whose children are
        // built), then, once the chunks before are built, the rest.
        // As many as the parsing threads, and no more than there are chunks to build.
        let builders = threads.min(n_chunks as usize).max(1);
        let publisher = {
            let (bail, bulk) = (&bail, &bulk);
            s.spawn(move || {
                let mut fixed: BTreeMap<u32, (bool, Placed2<'_>)> = BTreeMap::new();
                let mut want = 0u32;
                for (k, ok, placed) in frx {
                    fixed.insert(k, (ok, placed));
                    while let Some((ok, (lo, hi, held, clo, chi, cold))) = fixed.remove(&want) {
                        want += 1;
                        // spec 014 FR26 (`cold_proofs`): the chunk's expressions in the file
                        // follow its held ones, each part in its own order.
                        if !ok
                            || bail.load(Ordering::Relaxed)
                            || held.is_some_and(|h| !bulk.publish(h))
                            || cold.is_some_and(|h| !bulk.publish(h))
                        {
                            bail.store(true, Ordering::Relaxed);
                            continue;
                        }
                        // A range with no expressions to build (all the chunk's expressions in
                        // the other part, or none at all) is not a job: the rests wait by their
                        // first id, which the next chunk would share.
                        if lo < hi && jtx.send((lo, hi, 0)).is_err()
                            || clo < chi && jtx.send((clo, chi, hi)).is_err()
                        {
                            bail.store(true, Ordering::Relaxed);
                        }
                    }
                }
                drop(jtx);
            })
        };
        // spec 014 FR26 (`cold_proofs`): the built expressions of the file's part go to the file,
        // whole pages behind the builders, and what building read again of it leaves memory.
        let (mtx, mrx) = mpsc::channel::<u32>();
        let mover = {
            let store = &store;
            s.spawn(move || {
                while let Ok(mut hi) = mrx.recv() {
                    while let Ok(h) = mrx.try_recv() {
                        hi = hi.max(h);
                    }
                    if store.move_exprs_to_file(hi) {
                        store.evict_exprs(cold_base as u32..hi);
                    }
                }
            })
        };
        let build_threads: Vec<_> = (0..builders)
            .map(|_| {
                let (bail, store, jrx, rests) = (&bail, &store, &jrx, &rests);
                let mtx = mtx.clone();
                s.spawn(move || {
                    loop {
                        let job = jrx.lock().unwrap_or_else(|p| p.into_inner()).recv();
                        let Ok((lo, hi, needs)) = job else { break };
                        if bail.load(Ordering::Relaxed) {
                            continue;
                        }
                        let Ok(rest) = store.bulk_build_exprs_ready(lo, hi) else {
                            bail.store(true, Ordering::Relaxed);
                            continue;
                        };
                        // The rests are built in chunk order, by whichever thread finds the
                        // next one ready and no other thread building rests: a thread whose
                        // chunk comes too early leaves its rest and takes the next chunk.
                        let mut q = rests.lock().unwrap_or_else(|p| p.into_inner());
                        q.0.insert(lo, (hi, rest, needs));
                        if q.1 {
                            continue;
                        }
                        q.1 = true;
                        loop {
                            // The next range of the held part, else of the file's once the held
                            // expressions it needs are built (`cold_proofs`).
                            let held = store.bulk_built();
                            let next = if q.0.contains_key(&held) {
                                held
                            } else if slab {
                                let file = store.bulk_built_file();
                                match q.0.get(&file) {
                                    Some(&(_, _, needs)) if needs <= held => file,
                                    _ => u32::MAX,
                                }
                            } else {
                                u32::MAX
                            };
                            let Some((hi, rest, _)) = q.0.remove(&next) else {
                                q.1 = false;
                                break;
                            };
                            drop(q);
                            if bail.load(Ordering::Relaxed)
                                || store.bulk_build_exprs_rest(next, hi, &rest).is_err()
                            {
                                bail.store(true, Ordering::Relaxed);
                            } else if slab && hi > cold_base as u32 {
                                // The built expressions go to the file (`cold_proofs`).
                                let _ = mtx.send(hi);
                            }
                            q = rests.lock().unwrap_or_else(|p| p.into_inner());
                        }
                    }
                    std::time::Instant::now()
                })
            })
            .collect();
        let mut pending: BTreeMap<usize, (Chunk, Handed<'_>, Option<Handed<'_>>)> = BTreeMap::new();
        'chunks: for (k, c, handed, cold_handed) in rx.iter() {
            pending.insert(k, (c, handed, cold_handed));
            while let Some((mut c, handed, cold_handed)) = pending.remove(&consumed) {
                if bail.load(Ordering::Relaxed) || c.fallback || c.err.is_some() {
                    bail.store(true, Ordering::Relaxed);
                    break 'chunks;
                }
                let busy = std::time::Instant::now();
                earlier.named(&c);
                let recs = std::mem::take(&mut c.recs);
                // spec 014 FR21: a declaration refers only to the expressions of earlier lines,
                // those of the chunks before (export ids below `n_all`) and the chunk's own before
                // its line (consecutive ids from `n_all`, checked below).
                let mut before = c.decl_exprs.iter();
                for r in recs {
                    if matches!(r, Rec::Decl(_) | Rec::FastDecl(_)) {
                        let seen = n_all.saturating_add(before.next().copied().unwrap_or(u64::MAX));
                        load.dense_exprs = Some(u32::try_from(seen).unwrap_or(u32::MAX));
                        earlier.decl(&r, |n| load.literal_type(n));
                    }
                    if load.record(r, &c.ar).is_err() {
                        bail.store(true, Ordering::Relaxed);
                        break 'chunks;
                    }
                }
                records_busy += busy.elapsed();
                load.line += c.lines;
                // Dense numbering: this chunk's expressions are the next ids (the export ids
                // from `n_all`; the store's from `n`, which differ when the store holds only
                // some, spec 014 FR26).
                let (lo, hi) = (n, n + c.n_exprs);
                if c.n_exprs > 0 && (c.expr_min != lo || c.expr_end != hi)
                    || c.seen > 0 && c.next_id != n_all + c.seen
                    || hi >= u64::from(LOCAL_BIT)
                {
                    bail.store(true, Ordering::Relaxed);
                    break 'chunks;
                }
                // The chunk's parser wrote exactly these ids (and the fixer holds them): none when
                // it has no expressions.
                let held = match handed {
                    Ok(h)
                        if h.as_ref().map(Held::range)
                            == (lo < hi).then_some(lo as u32..hi as u32) =>
                    {
                        h
                    }
                    _ => {
                        bail.store(true, Ordering::Relaxed);
                        break 'chunks;
                    }
                };
                // spec 014 FR26 (`cold_proofs`): the chunk's expressions in the file are the next ids
                // there, and its parser wrote exactly those.
                let (clo, chi) = (n_cold, n_cold + c.cold_n);
                if c.cold_n > 0 && (c.cold_min != clo || c.cold_end != chi)
                    || chi >= u64::from(LOCAL_BIT)
                {
                    bail.store(true, Ordering::Relaxed);
                    break 'chunks;
                }
                let cold = match cold_handed {
                    None if c.cold_n == 0 => None,
                    Some(Ok(h))
                        if h.as_ref().map(Held::range)
                            == (clo < chi).then_some(clo as u32..chi as u32) =>
                    {
                        h
                    }
                    _ => {
                        bail.store(true, Ordering::Relaxed);
                        break 'chunks;
                    }
                };
                n = hi;
                n_cold = chi;
                n_all += c.seen;
                let placed = (lo as u32, hi as u32, held, clo as u32, chi as u32, cold);
                if btx.send((consumed as u32, c, placed)).is_err() {
                    bail.store(true, Ordering::Relaxed);
                    break 'chunks;
                }
                consumed += 1;
                records_at.store(consumed, Ordering::Release);
                let _g = gate.0.lock().unwrap_or_else(|p| p.into_inner());
                gate.1.notify_all();
            }
        }
        t_parsed = std::time::Instant::now();
        drop(btx);
        // A worker waiting for the chunks before to be interned ends on a read given up.
        {
            let _g = gate.0.lock().unwrap_or_else(|p| p.into_inner());
            gate.1.notify_all();
        }
        publisher.join().expect("publisher thread");
        t_built = build_threads
            .into_iter()
            .map(|h| h.join().expect("builder thread"))
            .max()
            .unwrap_or(t_parsed);
        drop(mtx);
        mover.join().expect("mover thread");
    });
    if bail.load(Ordering::Relaxed)
        || consumed != n_chunks
        || load.max_expr_ref.load(Ordering::Relaxed) >= n_all
        || !maps.raw_prefixes_defined()
    {
        return None;
    }
    load.dense_exprs = Some(n_all as u32);
    let t3 = std::time::Instant::now();
    // The channels that carried held ids go first: nothing holds an id once the bulk load ends.
    drop((rx, brx));
    drop(bulk);
    // The index takes as many threads as the pipeline before it ran (the parsers, the
    // records thread, the fixers and the builder), now or after the read.
    // The store's expressions, then those in the file (`cold_proofs`, spec 014 FR26).
    let n_total = if slab { n_cold } else { n };
    if opts.defer_index {
        store.bulk_publish_exprs_unindexed(n_total as u32);
    } else if store
        .bulk_index_exprs_and_publish(n_total as u32, 2 * threads)
        .is_err()
    {
        return None;
    }
    if let Some(t) = &times {
        t.write(&format!(
            "read phases: held expressions found in {t_hot:.2?}, parse and records {:.2?} (records interned in {records_busy:.2?}), builder done {:.2?} later, index {:.2?}\n",
            t_parsed - t0,
            t_built.saturating_duration_since(t_parsed),
            t3.elapsed()
        ));
    }
    let Load {
        mut decls,
        meta,
        line,
        mdata_types,
        ..
    } = load;
    // spec 014 FR26: the declarations' terms at their store ids, and the theorems' values
    // the store leaves out.
    // spec 014 FR26 (`cold_proofs`): the ids in the file before each declaration's line.
    let names_only_earlier = earlier.finish();
    let slab_bounds = match &hot {
        Some(hot) if slab => {
            let mut v = Vec::with_capacity(hot.decl_pos.len() + 1);
            v.push(cold_base as u32);
            for &p in &hot.decl_pos {
                v.push(u32::try_from(cold_base + p - hot.remap.held_before(p)).ok()?);
            }
            Some(v)
        }
        _ => None,
    };
    if let Some(hot) = &hot {
        cold::translate_decls(&mut decls, &hot.remap, &hot.decl_pos, cold_base)?;
    }
    // spec 014 FR26 (`cold_proofs`): the file takes the rest of its part.
    if slab {
        store.move_exprs_to_file(u32::MAX);
    }
    let store = if opts.defer_index {
        store.freeze_deferring_expr_index(n_total as u32, 2 * threads)
    } else {
        store.freeze()
    };
    // spec 014 FR26 (`cold_proofs`): whatever the read touched of the file leaves memory.
    if slab {
        store.evict_exprs(cold_base as u32..n_total as u32);
    }
    Some(Export {
        store,
        meta,
        decls,
        lines: line,
        mdata_types,
        slab: slab_bounds,
        names_only_earlier,
    })
}

/// Translates the expressions of chunk `k` (`c`), which `held` holds (the ids its parser wrote),
/// from export ids and chunk-relative references to store ids. False if a reference is
/// undefined, or refers to another chunk's literals, or an expression is not held.
fn fix_up(
    store: &Store,
    maps: &Maps,
    c: &Chunk,
    k: u32,
    fix: &[u32],
    held: Option<&mut Held<'_>>,
) -> bool {
    // Without binder names, the names binders and `let`s give their variables are not kept,
    // but they must be names: each looked up once while it stays in a small table of the names
    // checked last (a few names stand for most binders), by its low byte (each slot starts
    // with an id of another low byte, which no lookup there matches).
    let mut checked: [u32; 256] = std::array::from_fn(|s| s as u32 ^ 1);
    for &x in &c.binder_names {
        let slot = &mut checked[x as usize & 255];
        if *slot != x {
            if !maps.is_name(u64::from(x)) {
                return false;
            }
            *slot = x;
        }
    }
    let Some(held) = held else {
        return fix.is_empty();
    };
    let mut b = store.builder();
    let mut nb = store.builder();
    let mut lv: Vec<LevelId> = Vec::new();
    // The level lists of the constants interned last (a few lists, constants' universe
    // parameters, stand for most), by their length and export ids: lists of up to four levels.
    let mut lists: [Option<(usize, [u64; 4], u32)>; 64] = [None; 64];
    for &id in fix {
        if !held.range().contains(&id) {
            return false;
        }
        let mut r = held.read(id);
        let mut name = |x: u32| maps.name(&mut nb, u64::from(x)).map(|n| n.0);
        match r.kind {
            ExprKind::Sort => match maps.levels.get(u64::from(r.a)) {
                Some(l) => r.a = l,
                None => return false,
            },
            ExprKind::Const => {
                let Some(nm) = name(r.a) else { return false };
                if r.b != k {
                    return false;
                }
                let us = &c.ar.nums[r.c as usize..(r.c + r.d) as usize];
                let key = (us.len() <= 4).then(|| {
                    let mut ids = [0u64; 4];
                    ids[..us.len()].copy_from_slice(us);
                    let h = ids.iter().fold(us.len() as u64, |h, &x| {
                        (h ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15)
                    });
                    ((h >> 58) as usize, (us.len(), ids))
                });
                r.a = nm;
                r.b = match key.and_then(|(s, k)| lists[s].filter(|&(n, ids, _)| (n, ids) == k)) {
                    Some((_, _, ls)) => ls,
                    None => {
                        lv.clear();
                        for &u in us {
                            match maps.levels.get(u) {
                                Some(l) => lv.push(LevelId(l)),
                                None => return false,
                            }
                        }
                        let ls = b.intern_levels(&lv).0;
                        if let Some((s, (n, ids))) = key {
                            lists[s] = Some((n, ids, ls));
                        }
                        ls
                    }
                };
                r.c = 0;
                r.d = 0;
            }
            ExprKind::Lam | ExprKind::Pi | ExprKind::Let | ExprKind::Proj => match name(r.a) {
                Some(nm) => r.a = nm,
                None => return false,
            },
            ExprKind::NatLit if r.bits & 8 != 0 => {
                if r.a != k {
                    return false;
                }
                let digits = &c.ar.text[r.b as usize..(r.b + r.c) as usize];
                let Some(v) = BigUint::parse_bytes(digits.as_bytes(), 10) else {
                    return false;
                };
                r.a = b.intern_big_nat(v).0;
                r.b = 0;
                r.c = 0;
            }
            ExprKind::StrLit => {
                if r.a != k {
                    return false;
                }
                let s = &c.ar.text[r.b as usize..(r.b + r.c) as usize];
                r.a = b.intern_str(s).0;
                r.b = 0;
                r.c = 0;
            }
            // Applications, variables and small literals refer to nothing chunk-local.
            _ => continue,
        }
        held.write(id, r);
    }
    true
}

fn read_slow(
    src: &dyn Source,
    size: u64,
    threads: usize,
    binders: bool,
) -> Result<Export, ExportError> {
    let threads = threads.max(1);
    let (chunk_size, n_chunks) = chunking(size, threads);
    let store = Store::new();
    let maps = Maps::new();
    let mut load = Load::new(&store, &maps, binders);
    let next = AtomicUsize::new(0);
    let abort = AtomicBool::new(false);
    let mut result: Result<(), ExportError> = Ok(());
    std::thread::scope(|s| {
        let (tx, rx) = mpsc::sync_channel::<(usize, Chunk)>(threads * 2);
        for _ in 0..threads {
            let tx = tx.clone();
            let (next, abort) = (&next, &abort);
            s.spawn(move || {
                let mut rb = ReadBuf::default();
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= n_chunks || abort.load(Ordering::Relaxed) {
                        break;
                    }
                    let start = k as u64 * chunk_size;
                    let end = (start + chunk_size).min(size);
                    let c = parse_chunk::<false>(src, size, start, end, None, &mut rb);
                    if tx.send((k, c)).is_err() {
                        break;
                    }
                }
            });
        }
        drop(tx);
        let mut pending: BTreeMap<usize, Chunk> = BTreeMap::new();
        let mut want = 0usize;
        for (k, c) in rx {
            if result.is_err() {
                continue;
            }
            pending.insert(k, c);
            while let Some(c) = pending.remove(&want) {
                want += 1;
                if let Err(e) = load.consume(c) {
                    result = Err(e);
                    abort.store(true, Ordering::Relaxed);
                    break;
                }
            }
        }
    });
    result?;
    let Load {
        decls,
        meta,
        line,
        mdata_types,
        ..
    } = load;
    Ok(Export {
        store: store.freeze(),
        meta,
        decls,
        lines: line,
        mdata_types,
        slab: None,
        names_only_earlier: false,
    })
}

/// A map from export ids to store ids: dense for small ids, hashed beyond. Ids are
/// defined on one thread (the one interning records in file order) and may be read on
/// others: the dense part is chunks of atomics, allocated once and never moved.
struct IdMap {
    dense: Box<[std::sync::OnceLock<Box<[AtomicU32]>>]>,
    sparse: std::sync::Mutex<HashMap<u64, u32>>,
}

const DENSE_LIMIT: u64 = 1 << 28;
const NO_ID: u32 = u32::MAX;
/// Ids per chunk of the dense part.
const ID_CHUNK_BITS: u32 = 16;

impl IdMap {
    fn new() -> Self {
        IdMap {
            dense: (0..DENSE_LIMIT >> ID_CHUNK_BITS)
                .map(|_| std::sync::OnceLock::new())
                .collect(),
            sparse: std::sync::Mutex::new(HashMap::new()),
        }
    }

    #[inline(always)]
    fn get(&self, id: u64) -> Option<u32> {
        if id < DENSE_LIMIT {
            let c = self.dense[(id >> ID_CHUNK_BITS) as usize].get()?;
            let v = c[(id & ((1 << ID_CHUNK_BITS) - 1)) as usize].load(Ordering::Acquire);
            (v != NO_ID).then_some(v)
        } else {
            let m = self.sparse.lock().unwrap_or_else(|p| p.into_inner());
            m.get(&id).copied()
        }
    }

    /// Each id defined and its value.
    fn for_each(&self, mut f: impl FnMut(u64, u32)) {
        for (k, c) in self.dense.iter().enumerate() {
            if let Some(c) = c.get() {
                for (i, v) in c.iter().enumerate() {
                    let v = v.load(Ordering::Acquire);
                    if v != NO_ID {
                        f(((k as u64) << ID_CHUNK_BITS) | i as u64, v);
                    }
                }
            }
        }
        let m = self.sparse.lock().unwrap_or_else(|p| p.into_inner());
        for (&id, &v) in m.iter() {
            f(id, v);
        }
    }

    /// Inserts; false if the id was already defined. The parsers insert the names they intern
    /// (each its own chunk's) while the thread that interns records in file order inserts the
    /// rest: an id is claimed once, and its value is published (Release) to the threads that
    /// read it (Acquire) along with the store's node it names.
    #[inline(always)]
    fn insert(&self, id: u64, v: u32) -> bool {
        if id < DENSE_LIMIT {
            let c = self.dense[(id >> ID_CHUNK_BITS) as usize].get_or_init(|| {
                (0..1 << ID_CHUNK_BITS)
                    .map(|_| AtomicU32::new(NO_ID))
                    .collect()
            });
            let slot = &c[(id & ((1 << ID_CHUNK_BITS) - 1)) as usize];
            slot.compare_exchange(NO_ID, v, Ordering::Release, Ordering::Relaxed)
                .is_ok()
        } else {
            let mut m = self.sparse.lock().unwrap_or_else(|p| p.into_inner());
            m.insert(id, v).is_none()
        }
    }
}

/// The export-to-store id maps, shared by the thread that defines ids and the threads
/// that read them.
struct Maps {
    names: IdMap,
    levels: IdMap,
    exprs: IdMap,
    /// spec 014 FR71: the name records not interned yet, when names are interned only once
    /// something but a binder names them ([`Maps::lazy`]).
    raw: Option<RawNames>,
}

/// spec 014 FR71: name records kept as read, by export id: the prefix's export id, and the
/// component (a string's id in the store, or a number below 2^31 tagged with the top bit).
struct RawNames {
    pre: IdMap,
    comp: IdMap,
    /// The number components from [`RAW_BIG`] on (macro scopes'), by export id.
    big: std::sync::Mutex<HashMap<u64, u64>>,
}

/// [`RawNames::comp`]: a number component.
const RAW_NUM: u32 = 1 << 31;

/// [`RawNames::comp`]: a number component held in [`RawNames::big`] (a number from 2^31 - 2).
const RAW_BIG: u32 = u32::MAX - 1;

impl RawNames {
    /// Keeps the component of name `id` as [`RawNames::comp`] holds it: a string's id, or a number
    /// tagged with [`RAW_NUM`] (below 2^31 - 2, else [`RAW_BIG`] and the number in
    /// [`RawNames::big`]); `None` for a string not interned yet.
    fn comp_of(&self, id: u64, comp: Comp) -> Option<u32> {
        match comp {
            Comp::Sid(s) if s & RAW_NUM == 0 => Some(s),
            Comp::Num(v) if v < u64::from(RAW_BIG & !RAW_NUM) => Some(v as u32 | RAW_NUM),
            Comp::Num(v) => {
                self.big
                    .lock()
                    .unwrap_or_else(|p| p.into_inner())
                    .insert(id, v);
                Some(RAW_BIG)
            }
            _ => None,
        }
    }

    /// The component of name `id` as [`RawNames::comp_of`] kept it (`c`).
    fn view(&self, id: u64, base: NameId, c: u32) -> Option<NameView> {
        Some(if c == RAW_BIG {
            let v = *self
                .big
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .get(&id)?;
            NameView::Num(base, v)
        } else if c & RAW_NUM != 0 {
            NameView::Num(base, u64::from(c & !RAW_NUM))
        } else {
            NameView::Str(base, StrId(c))
        })
    }
}

impl Maps {
    fn new() -> Self {
        let names = IdMap::new();
        names.insert(0, NameId::ANONYMOUS.0);
        let levels = IdMap::new();
        levels.insert(0, LevelId::ZERO.0);
        Maps {
            names,
            levels,
            exprs: IdMap::new(),
            raw: None,
        }
    }

    /// spec 014 FR71: the maps of a read keeping no binder name: a name is interned only once
    /// a constant, a declaration, a universe parameter or a projection names it (with its
    /// prefixes). Mathlib's export defines 4.28 M names, 0.83 M of them so named (prefixes
    /// included): the others named only binders, which a checker never reads (80 MB of names and
    /// their index, kept for the run).
    fn lazy() -> Self {
        Maps {
            raw: Some(RawNames {
                pre: IdMap::new(),
                comp: IdMap::new(),
                big: Default::default(),
            }),
            ..Maps::new()
        }
    }

    /// Records the name `id` (prefix `pre`, component `comp`, its string interned): interned at
    /// once (`b`) without [`Maps::raw`] or when a raw record cannot hold it, else kept as read.
    /// False if `id` is defined twice, or (interned at once) its prefix is not defined.
    fn define_name(&self, b: &mut slean_term::Builder<'_>, id: u64, pre: u64, comp: Comp) -> bool {
        if let Some(raw) = &self.raw
            && let Ok(p) = u32::try_from(pre)
            && !matches!(comp, Comp::Str(_))
        {
            if id == 0 || self.names.get(id).is_some() || raw.comp.get(id).is_some() {
                return false;
            }
            let Some(c) = raw.comp_of(id, comp) else {
                return false;
            };
            return raw.comp.insert(id, c) && raw.pre.insert(id, p);
        }
        // Interned at once: its prefix first.
        let Some(prefix) = self.name(b, pre) else {
            return false;
        };
        let n = match comp {
            Comp::Sid(s) => b.intern_name(NameView::Str(prefix, StrId(s))),
            Comp::Num(v) => b.intern_name(NameView::Num(prefix, v)),
            Comp::Str(_) => unreachable!("a string component is interned first"),
        };
        if self.raw.as_ref().is_some_and(|r| r.comp.get(id).is_some()) {
            return false;
        }
        self.names.insert(id, n.0)
    }

    /// spec 014 FR71: whether every name kept as read has a defined prefix, as interning it would
    /// have checked (a name that names only binders is never interned): the slow path, which
    /// interns every name, reports one that has not.
    fn raw_prefixes_defined(&self) -> bool {
        let Some(raw) = &self.raw else {
            return true;
        };
        let mut ok = true;
        raw.pre
            .for_each(|_, pre| ok &= self.is_name(u64::from(pre)));
        ok
    }

    /// Whether the name `id` is defined (interned or kept as read).
    fn is_name(&self, id: u64) -> bool {
        self.names.get(id).is_some() || self.raw.as_ref().is_some_and(|r| r.comp.get(id).is_some())
    }

    /// The store's name for the export's name `id`, interning it (prefixes first) when it was
    /// kept as read; `None` if undefined.
    fn name(&self, b: &mut slean_term::Builder<'_>, id: u64) -> Option<NameId> {
        if let Some(n) = self.names.get(id) {
            return Some(NameId(n));
        }
        let raw = self.raw.as_ref()?;
        raw.comp.get(id)?;
        // The prefixes not interned yet, innermost last.
        let mut chain = vec![id];
        let mut base = loop {
            let at = *chain.last().expect("nonempty");
            let pre = u64::from(raw.pre.get(at)?);
            if let Some(n) = self.names.get(pre) {
                break NameId(n);
            }
            raw.comp.get(pre)?;
            if chain.len() > 1 << 20 {
                return None;
            }
            chain.push(pre);
        };
        for &at in chain.iter().rev() {
            let c = raw.comp.get(at)?;
            let n = b.intern_name(raw.view(at, base, c)?);
            // Another thread interning the same name found the same id.
            self.names.insert(at, n.0);
            base = n;
        }
        Some(base)
    }
}

/// The sequential half of reading: interns records in file order.
struct Load<'s, 'm> {
    b: Builder<'s>,
    maps: &'m Maps,
    decls: Vec<ExportDecl>,
    meta: Option<Meta>,
    /// Lines consumed so far.
    line: u64,
    lvl_scratch: Vec<LevelId>,
    /// Fast path: expressions are numbered densely, export id = store id, below this.
    dense_exprs: Option<u32>,
    /// Fast path: the largest expression id referenced, checked against the expression
    /// count once it is known.
    max_expr_ref: std::sync::atomic::AtomicU64,
    /// The export ids of the expressions that are or contain an `mdata` record (only the general
    /// parser reads them: the fast path falls back on one).
    mdata: std::collections::HashSet<u64>,
    /// [`Export::mdata_types`].
    mdata_types: Vec<NameId>,
    /// The store keeps binder names and infos ([`ReadOptions::skip_binder_names`]).
    binders: bool,
}

impl<'s, 'm> Load<'s, 'm> {
    /// spec 014 FR57: whether name `id` (export id) is `Nat` (`Some(true)`) or `String`
    /// (`Some(false)`), the types literals name.
    fn literal_type(&self, id: u64) -> Option<bool> {
        // A name kept as read (spec 014 FR71) is read from its record, not interned.
        let (top, sid) = match self.maps.names.get(id) {
            Some(n) => match self.b.name_view(NameId(n)) {
                NameView::Str(p, s) => (p == NameId::ANONYMOUS, s),
                _ => return None,
            },
            None => {
                let raw = self.maps.raw.as_ref()?;
                let c = raw.comp.get(id)?;
                if c & RAW_NUM != 0 {
                    return None;
                }
                (raw.pre.get(id)? == 0, StrId(c))
            }
        };
        match top.then(|| self.b.str(sid))? {
            "Nat" => Some(true),
            "String" => Some(false),
            _ => None,
        }
    }

    fn new(store: &'s Store, maps: &'m Maps, binders: bool) -> Self {
        Load {
            binders,
            b: store.builder(),
            maps,
            decls: Vec::new(),
            meta: None,
            line: 0,
            lvl_scratch: Vec::new(),
            dense_exprs: None,
            max_expr_ref: std::sync::atomic::AtomicU64::new(0),
            mdata: std::collections::HashSet::new(),
            mdata_types: Vec::new(),
        }
    }

    fn consume(&mut self, c: Chunk) -> Result<(), ExportError> {
        let base_line = self.line;
        let Chunk {
            recs,
            ar,
            lines,
            err: chunk_err,
            ..
        } = c;
        for (i, r) in recs.into_iter().enumerate() {
            // Line numbers are only exact up to blank lines; they serve error messages.
            if let Err(msg) = self.record(r, &ar) {
                return err(Some(base_line + i as u64 + 1), msg);
            }
        }
        if let Some((l, msg)) = chunk_err {
            return err(Some(base_line + l + 1), msg);
        }
        self.line += lines;
        Ok(())
    }

    #[inline]
    fn name(&mut self, id: u64) -> Result<NameId, String> {
        self.maps
            .name(&mut self.b, id)
            .ok_or_else(|| format!("reference to undefined name {id}"))
    }

    #[inline]
    fn level(&self, id: u64) -> Result<LevelId, String> {
        self.maps
            .levels
            .get(id)
            .map(LevelId)
            .ok_or_else(|| format!("reference to undefined level {id}"))
    }

    #[inline]
    fn expr(&self, id: u64) -> Result<ExprId, String> {
        if let Some(n) = self.dense_exprs {
            return if id < u64::from(n) {
                if id > self.max_expr_ref.load(Ordering::Relaxed) {
                    self.max_expr_ref.store(id, Ordering::Relaxed);
                }
                Ok(ExprId(id as u32))
            } else {
                Err(format!("reference to undefined expression {id}"))
            };
        }
        self.maps
            .exprs
            .get(id)
            .map(ExprId)
            .ok_or_else(|| format!("reference to undefined expression {id}"))
    }

    fn names(&mut self, ids: &[u64]) -> Result<Vec<NameId>, String> {
        ids.iter().map(|&i| self.name(i)).collect()
    }

    fn u32(v: u64, what: &str) -> Result<u32, String> {
        u32::try_from(v).map_err(|_| format!("{what} {v} is too large"))
    }

    /// A binder's name and info as the store keeps them: the export's
    /// ([`ReadOptions::skip_binder_names`] unset), or anonymous and the default.
    fn binder(
        &mut self,
        n: u64,
        bi: crate::ndjson::BinderInfo,
    ) -> Result<(NameId, BinderInfo), String> {
        let n = self.name(n)?;
        Ok(if self.binders {
            (n, BinderInfo::from_bits(bi as u8))
        } else {
            (NameId::ANONYMOUS, BinderInfo::Default)
        })
    }

    fn cval(&mut self, c: &CVal) -> Result<ConstantVal, String> {
        self.cval_of(c.name, &c.lps, c.ty)
    }

    fn cval_of(&mut self, name: u64, lps: &[u64], ty: u64) -> Result<ConstantVal, String> {
        let name = self.name(name)?;
        if self.mdata.contains(&ty) {
            self.mdata_types.push(name);
        }
        Ok(ConstantVal {
            name,
            level_params: self.names(lps)?,
            ty: self.expr(ty)?,
        })
    }

    fn record(&mut self, r: Rec, ar: &Arenas) -> Result<(), String> {
        match r {
            Rec::Name { id, pre, comp } => {
                let comp = match comp {
                    Comp::Str(s) => Comp::Sid(self.b.intern_str(ar.str(s)).0),
                    c => c,
                };
                if !self.maps.is_name(pre) {
                    return Err(format!("reference to undefined name {pre}"));
                }
                if !self.maps.define_name(&mut self.b, id, pre, comp) {
                    return Err(format!("name {id} is defined twice"));
                }
            }
            Rec::Level { id, l } => {
                let l = match l {
                    LRec::Succ(a) => {
                        let a = self.level(a)?;
                        self.b.mk_succ(a)
                    }
                    LRec::Max(a, b) => {
                        let (a, b) = (self.level(a)?, self.level(b)?);
                        self.b.mk_max(a, b)
                    }
                    LRec::IMax(a, b) => {
                        let (a, b) = (self.level(a)?, self.level(b)?);
                        self.b.mk_imax(a, b)
                    }
                    LRec::Param(n) => {
                        let n = self.name(n)?;
                        self.b.mk_param(n)
                    }
                };
                if !self.maps.levels.insert(id, l.0) {
                    return Err(format!("level {id} is defined twice"));
                }
            }
            Rec::Expr { id, e } => {
                if self.has_mdata(&e) {
                    self.mdata.insert(id);
                }
                let e = self.expr_rec(e, ar)?;
                if !self.maps.exprs.insert(id, e.0) {
                    return Err(format!("expression {id} is defined twice"));
                }
            }
            Rec::Decl(d) => {
                let d = self.decl(*d)?;
                self.decls.push(d);
            }
            Rec::FastDecl(f) => {
                let cval = self.cval_of(f.name, ar.nums(f.lps), f.ty)?;
                let value = self.expr(f.value)?;
                let all = self.names(ar.nums(f.all))?;
                self.decls.push(ExportDecl::Constant(match f.def {
                    Some((hints, safety)) => ConstantInfo::Defn(DefinitionVal {
                        cval,
                        value,
                        hints: hints_of(hints),
                        safety: safety_of(safety),
                        all,
                    }),
                    None => ConstantInfo::Thm(TheoremVal { cval, value, all }),
                }));
            }
            Rec::Meta(m) => {
                if self.meta.is_some() {
                    return Err("more than one meta record".into());
                }
                let m = *m;
                self.meta = Some(Meta {
                    exporter_name: m.exporter_name,
                    exporter_version: m.exporter_version,
                    format_version: m.format_version,
                    lean_version: m.lean_version,
                    lean_githash: m.lean_githash,
                });
            }
        }
        Ok(())
    }

    /// Whether the expression record `e` is or contains an `mdata` record.
    fn has_mdata(&self, e: &ERec) -> bool {
        let kids: &[u64] = match e {
            ERec::MData(_) => return true,
            _ if self.mdata.is_empty() => return false,
            ERec::App(f, a) => &[*f, *a],
            ERec::Lam(_, t, b, _) | ERec::Pi(_, t, b, _) => &[*t, *b],
            ERec::Let(_, t, v, b, _) => &[*t, *v, *b],
            ERec::Proj(_, _, x) => &[*x],
            _ => &[],
        };
        kids.iter().any(|k| self.mdata.contains(k))
    }

    #[inline]
    fn expr_rec(&mut self, e: ERec, ar: &Arenas) -> Result<ExprId, String> {
        Ok(match e {
            ERec::BVar(i) => {
                let i = Self::u32(i, "bound variable index")?;
                self.b.mk_bvar(i)
            }
            ERec::Sort(l) => {
                let l = self.level(l)?;
                self.b.mk_sort(l)
            }
            ERec::Const(n, us) => {
                let n = self.name(n)?;
                self.lvl_scratch.clear();
                for &u in ar.nums(us) {
                    let l = self.level(u)?;
                    self.lvl_scratch.push(l);
                }
                let ls = self.b.intern_levels(&self.lvl_scratch);
                self.b.mk_const(n, ls)
            }
            ERec::App(f, a) => {
                let (f, a) = (self.expr(f)?, self.expr(a)?);
                self.b.mk_app(f, a)
            }
            // Without binder names, as the bulk load reads them; the names must still be names.
            ERec::Lam(n, t, b, bi) => {
                let (n, bi) = self.binder(n, bi)?;
                let (t, b) = (self.expr(t)?, self.expr(b)?);
                self.b.mk_lam(n, t, b, bi)
            }
            ERec::Pi(n, t, b, bi) => {
                let (n, bi) = self.binder(n, bi)?;
                let (t, b) = (self.expr(t)?, self.expr(b)?);
                self.b.mk_pi(n, t, b, bi)
            }
            ERec::Let(n, t, v, b, nd) => {
                let (n, _) = self.binder(n, crate::ndjson::BinderInfo::Default)?;
                let (t, v, b) = (self.expr(t)?, self.expr(v)?, self.expr(b)?);
                self.b.mk_let(n, t, v, b, nd)
            }
            ERec::Proj(s, i, e) => {
                let (s, e) = (self.name(s)?, self.expr(e)?);
                let i = Self::u32(i, "projection index")?;
                self.b.mk_proj(s, i, e)
            }
            ERec::NatSmall(v) => self.b.mk_nat_small(v),
            ERec::NatBig(s) => {
                let v = BigUint::parse_bytes(ar.str(s).as_bytes(), 10)
                    .ok_or_else(|| "invalid natural number literal".to_string())?;
                self.b.mk_nat_lit(&v)
            }
            ERec::Str(s) => self.b.mk_str_lit(ar.str(s)),
            ERec::MData(e) => self.expr(e)?,
        })
    }

    fn decl(&mut self, d: DRec) -> Result<ExportDecl, String> {
        Ok(match d {
            DRec::Axiom { cval, is_unsafe } => {
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: self.cval(&cval)?,
                    is_unsafe,
                }))
            }
            DRec::Def {
                cval,
                value,
                hints,
                safety,
                all,
            } => ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                cval: self.cval(&cval)?,
                value: self.expr(value)?,
                hints: hints_of(hints),
                safety: safety_of(safety),
                all: self.names(&all)?,
            })),
            DRec::Thm { cval, value, all } => ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
                cval: self.cval(&cval)?,
                value: self.expr(value)?,
                all: self.names(&all)?,
            })),
            DRec::Opaque {
                cval,
                value,
                is_unsafe,
                all,
            } => ExportDecl::Constant(ConstantInfo::Opaque(OpaqueVal {
                cval: self.cval(&cval)?,
                value: self.expr(value)?,
                is_unsafe,
                all: self.names(&all)?,
            })),
            DRec::Quot { cval, kind } => ExportDecl::Constant(ConstantInfo::Quot(QuotVal {
                cval: self.cval(&cval)?,
                kind: quot_kind_of(kind),
            })),
            DRec::Inductive { types, ctors, recs } => {
                let mut tv = Vec::with_capacity(types.len());
                for t in types {
                    tv.push(InductiveVal {
                        cval: self.cval(&t.cval)?,
                        num_params: Self::u32(t.num_params, "numParams")?,
                        num_indices: Self::u32(t.num_indices, "numIndices")?,
                        all: self.names(&t.all)?,
                        ctors: self.names(&t.ctors)?,
                        num_nested: Self::u32(t.num_nested, "numNested")?,
                        is_rec: t.is_rec,
                        is_unsafe: t.is_unsafe,
                        is_reflexive: t.is_reflexive,
                    });
                }
                let mut cv = Vec::with_capacity(ctors.len());
                for c in ctors {
                    cv.push(ConstructorVal {
                        cval: self.cval(&c.cval)?,
                        induct: self.name(c.induct)?,
                        cidx: Self::u32(c.cidx, "cidx")?,
                        num_params: Self::u32(c.num_params, "numParams")?,
                        num_fields: Self::u32(c.num_fields, "numFields")?,
                        is_unsafe: c.is_unsafe,
                    });
                }
                let mut rv = Vec::with_capacity(recs.len());
                for r in recs {
                    let mut rules = Vec::with_capacity(r.rules.len());
                    for rule in &r.rules {
                        rules.push(RecursorRule {
                            ctor: self.name(rule.ctor)?,
                            nfields: Self::u32(rule.nfields, "nfields")?,
                            rhs: self.expr(rule.rhs)?,
                        });
                    }
                    rv.push(RecursorVal {
                        cval: self.cval(&r.cval)?,
                        all: self.names(&r.all)?,
                        num_params: Self::u32(r.num_params, "numParams")?,
                        num_indices: Self::u32(r.num_indices, "numIndices")?,
                        num_motives: Self::u32(r.num_motives, "numMotives")?,
                        num_minors: Self::u32(r.num_minors, "numMinors")?,
                        rules,
                        k: r.k,
                        is_unsafe: r.is_unsafe,
                    });
                }
                ExportDecl::Inductive {
                    types: tv,
                    ctors: cv,
                    recs: rv,
                }
            }
        })
    }
}

#[cfg(test)]
mod tests;

pub(crate) mod cold;

/// spec 014 FR57, found as the fast path reads ([`Export::names_only_earlier`]): whether every
/// declaration's terms name only constants declared before it (an inductive block's also its
/// own), by the export's ids in file order: the first expression naming each constant (a literal
/// names its type, `Nat` or `String`; a projection its structure) comes after every root of the
/// declarations up to the constant's own (up to the one before, for a block's), and every
/// constant named is declared. The kernel's pass over the store's nodes finds the same of a store
/// whose ids are the export's, but not of one whose proofs' ids come after every held one
/// (`cold_proofs`, FR26).
struct EarlierOnly {
    ok: bool,
    /// By name (export ids): the first expression naming it (`u32::MAX`: none).
    first: Vec<u32>,
    /// By name (export ids): declared.
    declared: Vec<bool>,
    /// The first natural and string literals (`u64::MAX`: none), and whether `Nat` and `String`
    /// are declared.
    nat_lit: u64,
    str_lit: u64,
    nat: bool,
    string: bool,
    /// One past the largest root of the declarations so far.
    upto: u64,
    /// A declaration's roots and names (scratch).
    roots: Vec<u64>,
    names: Vec<u64>,
}

impl EarlierOnly {
    fn new() -> Self {
        EarlierOnly {
            ok: true,
            first: Vec::new(),
            declared: Vec::new(),
            nat_lit: u64::MAX,
            str_lit: u64::MAX,
            nat: false,
            string: false,
            upto: 0,
            roots: Vec::new(),
            names: Vec::new(),
        }
    }

    /// The expressions a chunk names, before its declarations: those after a declaration's line
    /// have ids past its roots.
    fn named(&mut self, c: &Chunk) {
        if !self.ok {
            return;
        }
        for &(n, x) in &c.named {
            let n = n as usize;
            if n >= self.first.len() {
                self.first.resize(n + 1, u32::MAX);
            }
            self.first[n] = self.first[n].min(x);
        }
        self.nat_lit = self.nat_lit.min(c.nat_lit);
        self.str_lit = self.str_lit.min(c.str_lit);
    }

    /// The next declaration's record; `lit` tells `Nat` (`Some(true)`) and `String`
    /// (`Some(false)`) among names.
    fn decl(&mut self, r: &Rec, lit: impl Fn(u64) -> Option<bool>) {
        if !self.ok {
            return;
        }
        let (mut roots, mut names) = (
            std::mem::take(&mut self.roots),
            std::mem::take(&mut self.names),
        );
        roots.clear();
        names.clear();
        let block = match r {
            Rec::FastDecl(f) => {
                roots.extend([f.ty, f.value]);
                names.push(f.name);
                false
            }
            Rec::Decl(d) => match &**d {
                DRec::Axiom { cval, .. } | DRec::Quot { cval, .. } => {
                    roots.push(cval.ty);
                    names.push(cval.name);
                    false
                }
                DRec::Def { cval, value, .. }
                | DRec::Thm { cval, value, .. }
                | DRec::Opaque { cval, value, .. } => {
                    roots.extend([cval.ty, *value]);
                    names.push(cval.name);
                    false
                }
                DRec::Inductive { types, ctors, recs } => {
                    roots.extend(types.iter().map(|t| t.cval.ty));
                    roots.extend(ctors.iter().map(|c| c.cval.ty));
                    for r in recs {
                        roots.push(r.cval.ty);
                        roots.extend(r.rules.iter().map(|x| x.rhs));
                    }
                    names.extend(types.iter().map(|t| t.cval.name));
                    names.extend(ctors.iter().map(|c| c.cval.name));
                    names.extend(recs.iter().map(|r| r.cval.name));
                    true
                }
            },
            _ => {
                self.roots = roots;
                self.names = names;
                return;
            }
        };
        let before = self.upto;
        for &x in &roots {
            self.upto = self.upto.max(x.saturating_add(1));
        }
        let bound = if block { before } else { self.upto };
        for &n in &names {
            let first = self
                .first
                .get(n as usize)
                .map_or(u64::MAX, |&f| u64::from(f));
            let lit_first = match lit(n) {
                Some(true) => {
                    self.nat = true;
                    self.nat_lit
                }
                Some(false) => {
                    self.string = true;
                    self.str_lit
                }
                None => u64::MAX,
            };
            if first.min(lit_first) < bound {
                self.ok = false;
            }
            let n = n as usize;
            if n >= self.declared.len() {
                self.declared.resize(n + 1, false);
            }
            self.declared[n] = true;
        }
        self.roots = roots;
        self.names = names;
    }

    /// The answer once every chunk is read.
    fn finish(&self) -> bool {
        self.ok
            && (self.first.iter().enumerate())
                .all(|(n, &f)| f == u32::MAX || self.declared.get(n).copied().unwrap_or(false))
            && (self.nat_lit == u64::MAX || self.nat)
            && (self.str_lit == u64::MAX || self.string)
    }
}
