//! The kernel's reader of the lean4export NDJSON format (format 3.x). Lean v4.35 and later
//! ship the exporter as `leanexport`. Lines are decoded by this crate's codec ([`crate::ndjson::fast`],
//! [`crate::ndjson::parse`]), which slean's `leanexport` writes with ([`crate::ndjson::write`]; spec 014 FR11).
//!
//! [`ExportFile::read`] parses the file on several threads and interns everything into a
//! [`slean_term::Store`], returning it frozen together with the declarations in file
//! order. Export ids need not be dense or ascending; every reference must point to an
//! object defined on an earlier line. An `mdata` node holds an empty map, whatever the file
//! says is in it, as Lean's own reader makes it (`LeanExport/Parse.lean`, `parseExprMdata`).

#![warn(missing_docs)]

use crate::ndjson::{fast, parse};

use crate::ndjson::{Arenas, Comp, DRec, ERec, LRec, Rec, Text};
use slean_term::decl::*;
use slean_term::*;
use slean_term::{ExprKind, RawExpr};
use std::collections::HashMap;
use std::fmt;
use std::fs::File;
use std::io::Read as _;
use std::path::Path;
use std::sync::PoisonError;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::time::{Duration, Instant};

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

/// A parsed export. Only [`read_with`] makes one, and it checks what it reads (spec 014 FR21).
#[non_exhaustive]
pub struct Export {
    /// Every name, level and expression of the file.
    pub store: Frozen,
    /// The `meta` record, if the file has one.
    pub meta: Option<Meta>,
    /// The declarations, in file order.
    pub decls: Vec<ExportDecl>,
    /// The number of lines read.
    pub lines: u64,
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
    /// The store keeps no binder name or binder info (of a `Lam`, a `Pi` or a `let`: they read
    /// back anonymous and the default, spec 014 DEC-20), for a checker, which reads neither;
    /// the names must still be names. An elaborator needs them (implicit arguments).
    pub skip_binder_names: bool,
}

/// An export to read, as often as anyone asks. A file is read where it lies; what gives its bytes only once (a pipe,
/// `/dev/stdin`, a named pipe) is held.
pub struct ExportFile {
    bytes: Box<dyn Source>,
    size: u64,
}

impl fmt::Debug for ExportFile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ExportFile({} bytes)", self.size)
    }
}

impl ExportFile {
    /// The one at `path`.
    pub fn open(path: &Path) -> std::io::Result<ExportFile> {
        let mut file = File::open(path)?;
        let at = file.metadata()?;
        // (a file system that doesn't know a file's size says 0)
        if at.is_file() && at.len() > 0 {
            let (bytes, size) = (Box::new(FileSource(file)), at.len());
            return Ok(ExportFile { bytes, size });
        }
        let mut held = Vec::new();
        file.read_to_end(&mut held)?;
        let size = held.len() as u64;
        let bytes = Box::new(held);
        Ok(ExportFile { bytes, size })
    }

    /// Reads it.
    pub fn read(&self, opts: ReadOptions) -> Result<Export, ExportError> {
        read_source(&*self.bytes, self.size, opts)
    }
}

/// Reads an export held in memory.
pub fn read_bytes(data: &[u8]) -> Result<Export, ExportError> {
    read_source(
        &SliceSource(data),
        data.len() as u64,
        ReadOptions::default(),
    )
}

trait Source: Send + Sync {
    /// Reads up to `buf.len()` bytes at `offset`; returns the number read (0 at EOF).
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize>;
}

/// A file read.
struct FileSource(File);

impl Source for FileSource {
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize> {
        crate::file::read_at(&self.0, buf, offset)
    }
}

struct SliceSource<'a>(&'a [u8]);

impl Source for Vec<u8> {
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize> {
        SliceSource(self).read_at(buf, offset)
    }
}

impl Source for SliceSource<'_> {
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize> {
        let off = offset.min(self.0.len() as u64) as usize;
        let n = buf.len().min(self.0.len() - off);
        buf[..n].copy_from_slice(&self.0[off..off + n]);
        Ok(n)
    }
}

/// The records of one chunk of the file.
#[derive(Default)]
struct Chunk {
    /// The lines read, each of them right.
    lines: u64,
    /// What is wrong with the next one.
    err: Option<String>,
    /// The records that are interned in file order ([`Stage::Records`]), each with how many of the
    /// chunk's lines come before its own.
    recs: Vec<(u64, Rec)>,
    ar: Arenas,
    /// The expressions [`fix_up`] translates (all but applications, variables, small literals and
    /// metadata, which refer to nothing chunk-local), in id order.
    fix: Vec<u32>,
    /// What the chunk's lines define, and what they refer to.
    names: Ids,
    levels: Ids,
    exprs: Ids,
}

/// spec 014 FR21: the names (or the levels, or the expressions) that a chunk's lines define, and those
/// they refer to. An id is a place ([`Renumber`]), how many of its kind come before it, so a line
/// refers to an earlier one exactly when the id is below the number defined so far: by the chunks
/// before, which whoever interns records in file order knows ([`InOrder`]), and by the chunk itself.
///
/// What an expression refers to among the expressions is not counted here: the store takes none that
/// refers to an id not below its own ([`Store::bulk_build_exprs_ready`]).
#[derive(Clone, Copy, Default)]
struct Ids {
    /// How many the chunk has defined so far, and the first one's id.
    seen: u64,
    first: u64,
    /// How many the chunks before must define for each reference to be to an earlier line.
    need: u64,
}

impl Ids {
    /// The line being read refers to `id`.
    #[inline(always)]
    fn refer(&mut self, id: u64) {
        self.need = self
            .need
            .max(id.saturating_add(1).saturating_sub(self.seen));
    }

    /// The `n` lines being read define the ids from `first` on: false if they do not follow the ones
    /// defined before.
    #[inline(always)]
    fn define(&mut self, first: u64, n: u64) -> bool {
        if self.seen == 0 {
            self.first = first;
        }
        let next = self.first.wrapping_add(self.seen);
        self.seen += n;
        first == next
    }

    /// Whether the chunk's records follow the `before` defined by the chunks before it, and its
    /// lines refer only to earlier ones.
    fn follow(&self, before: u64) -> bool {
        (self.seen == 0 || self.first == before) && self.need <= before
    }
}

/// What is wrong when an id is not the place of what it stands for. Nobody reads this: the file is
/// then read again with its ids turned into places, and [`Renumber`] says what is wrong, if anything.
const MISPLACED: &str = "an id is not the place of what it stands for";

/// An id as the store has it.
#[inline(always)]
fn id32(id: u64) -> Result<u32, &'static str> {
    match u32::try_from(id) {
        Ok(x) if x < LOCAL_BIT => Ok(x),
        _ => Err(MISPLACED),
    }
}

/// A number the store keeps in 32 bits (`what` says which).
fn u32_of(v: u64, what: &str) -> Result<u32, String> {
    u32::try_from(v).map_err(|_| format!("{what} {v} is too large"))
}

/// What the parsers write into while they parse.
struct Target<'s> {
    store: &'s Store,
    /// The id maps, for the names a parser interns itself.
    maps: &'s Maps,
    /// The store keeps binder names ([`ReadOptions::skip_binder_names`]).
    binders: bool,
    /// The empty map, which each metadata node holds.
    mdata: MDataId,
}

/// Where the expression records of one chunk are written. The store's claims say which ids are
/// written (spec 014 FR21): of a malformed file that defines an id in two chunks, no two threads
/// write one slot of the store, which is plain memory.
#[derive(Clone, Copy)]
struct Placer<'s> {
    to: &'s Target<'s>,
    /// The chunk's index (literal and level-list references are chunk-relative
    /// until the fix-up pass).
    chunk: u32,
    /// The chunk's writer: the ids it claims (each id once, by any parser), handed over with
    /// the chunk when they are all of one range.
    writer: &'s BulkWriter<'s>,
}

/// Writes an expression record at its id, with the file's ids for names and levels and
/// chunk-relative references for level lists and literals (see [`fix_up`]). An error if the id does
/// not follow that of the chunk's expression before, or a line had it before.
#[inline(always)]
fn place(p: Placer<'_>, id: u64, mut e: ERec, chunk: &mut Chunk) -> Result<(), String> {
    let Chunk {
        ar,
        fix,
        names,
        levels,
        exprs,
        ..
    } = chunk;
    expr_refs(&mut e, ar, &mut |of, id| match of {
        Of::Name => names.refer(*id),
        Of::Level => levels.refer(*id),
        Of::Expr => {}
    });
    let (kind, bits, a, b, c, d) = match e {
        ERec::BVar(i) => {
            let i = u32_of(i, "bound variable index")?;
            (ExprKind::BVar, 0, i, 0, 0, 0)
        }
        ERec::Sort(l) => (ExprKind::Sort, 0, id32(l)?, 0, 0, 0),
        ERec::Const(n, us) => (ExprKind::Const, 0, id32(n)?, p.chunk, us.start, us.len),
        ERec::App(f, x) => (ExprKind::App, 0, id32(f)?, id32(x)?, 0, 0),
        ERec::Lam(n, t, bd, bi) => {
            let (n, t, bd) = (id32(n)?, id32(t)?, id32(bd)?);
            (ExprKind::Lam, bi as u8, n, t, bd, 0)
        }
        ERec::Pi(n, t, bd, bi) => {
            let (n, t, bd) = (id32(n)?, id32(t)?, id32(bd)?);
            (ExprKind::Pi, bi as u8, n, t, bd, 0)
        }
        ERec::Let(n, t, v, bd, nd) => {
            let (n, t, v, bd) = (id32(n)?, id32(t)?, id32(v)?, id32(bd)?);
            (ExprKind::Let, if nd { 4 } else { 0 }, n, t, v, bd)
        }
        ERec::Proj(s, i, x) => {
            let i = u32_of(i, "projection index")?;
            (ExprKind::Proj, 0, id32(s)?, i, id32(x)?, 0)
        }
        ERec::NatSmall(v) => (ExprKind::NatLit, 0, v as u32, (v >> 32) as u32, 0, 0),
        ERec::NatBig(s) => (ExprKind::NatLit, 8, p.chunk, s.start, s.len, 0),
        ERec::Str(s) => (ExprKind::StrLit, 0, p.chunk, s.start, s.len, 0),
        ERec::MData(x) => (ExprKind::MData, 0, p.to.mdata.0, id32(x)?, 0, 0),
    };
    let raw = RawExpr {
        kind,
        bits,
        a,
        b,
        c,
        d,
    };
    if !exprs.define(id, 1) || !p.writer.claim_write(id, raw) {
        return Err(MISPLACED.into());
    }
    // Without binder names (spec 014 DEC-20), binders and `let`s are not rewritten.
    let binder = matches!(kind, ExprKind::Lam | ExprKind::Pi | ExprKind::Let);
    if !(matches!(kind, ExprKind::App | ExprKind::BVar | ExprKind::MData)
        || (binder && !p.to.binders)
        || (kind == ExprKind::NatLit && bits & 8 == 0))
    {
        fix.push(id as u32);
    }
    Ok(())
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

/// The lines that start in the bytes `start..end`, up to the first that is wrong. With a `placer`,
/// their expressions are written into the store at their ids, and an id that is no place is wrong.
/// Without, every record is kept as it is read.
fn parse_chunk(
    src: &dyn Source,
    size: u64,
    (start, end): (u64, u64),
    placer: Option<Placer<'_>>,
    rb: &mut ReadBuf,
) -> Chunk {
    let mut chunk = Chunk::default();
    chunk.err = parse_lines(src, size, (start, end), placer, rb, &mut chunk).err();
    chunk
}

fn parse_lines(
    src: &dyn Source,
    size: u64,
    (start, end): (u64, u64),
    placer: Option<Placer<'_>>,
    rb: &mut ReadBuf,
    chunk: &mut Chunk,
) -> Result<(), String> {
    let read_start = start.saturating_sub(1);
    // Names are interned as they are parsed (see below).
    let mut names = placer.map(|p| (p.to.store.builder(), p));
    rb.len = 0;
    read_range(src, rb, read_start, (end - read_start) as usize + (1 << 16))?;
    // The first line of a chunk starts right after a newline (or at the file start).
    let mut pos = if start == 0 {
        0
    } else {
        match memchr(b'\n', rb.bytes(), 0) {
            Some(i) => i + 1,
            None => return Ok(()),
        }
    };
    let end_rel = (end - read_start) as usize;
    chunk.recs.reserve((end - start) as usize / 48);
    let mut batch = Batch::default();
    while pos < end_rel && (read_start + pos as u64) < size {
        // Applications first (nine lines in ten), and binders where their names are not kept,
        // straight into the store: a run of them at a time.
        if let Some(p) = placer {
            let limit = end_rel.min(size.saturating_sub(read_start) as usize);
            let from = pos;
            pos = batch.lines(&rb.bytes()[..], pos, limit, p, chunk)?;
            if pos > from {
                continue;
            }
        }
        // Binders next (one line in eight), read in a window as applications are.
        if let Some(p) = placer
            && let Some((id, e, nl)) = fast::binder_line(&rb.bytes()[pos..])
        {
            place(p, id, e, chunk)?;
            chunk.lines += 1;
            pos += nl + 1;
            continue;
        }
        // Names (one line in eighteen) read in a window of bytes, their strings interned straight
        // from the line (spec 014 FR11).
        if let Some((b, p)) = names.as_mut()
            && let Some((id, pre, comp, nl)) = fast::name_line(&rb.bytes()[pos..])
        {
            let comp = Comp::of(comp, |s| Text::Id(b.intern_str(s).0));
            name_rec(chunk, b, p, id, pre, comp)?;
            chunk.lines += 1;
            pos += nl + 1;
            continue;
        }
        // Constants (one line in fifty) read in a window of bytes too.
        if let Some(p) = placer
            && let Some((id, e, nl)) = fast::const_line(&rb.bytes()[pos..], &mut chunk.ar)
        {
            place(p, id, e, chunk)?;
            chunk.lines += 1;
            pos += nl + 1;
            continue;
        }
        // The common records parse straight from the buffer, finding their newline as
        // they end; any other line is found with a scan and parsed in full.
        let (rec, end) = match fast::fast_record(&rb.bytes()[pos..], &mut chunk.ar) {
            Some((r, nl)) => (Rec::from(r), pos + nl),
            None => {
                let end = line_end(src, size, rb, read_start, pos, LINE_MOST)?;
                let line = &rb.bytes()[pos..end];
                let ar = &mut chunk.ar;
                let rec = match fast::fast_line(line, ar) {
                    Some(r) => Rec::from(r),
                    None => match fast::decl_line(line, ar) {
                        Some(d) => Rec::FastDecl(d),
                        None => parse::parse_line(line, ar)
                            .map_err(|e| format!("{} (at byte {})", e.msg, e.at))?,
                    },
                };
                (rec, end)
            }
        };
        // The metadata is the first line (Lean's reader reads it as nothing else, and refuses it
        // anywhere else).
        if matches!(rec, Rec::Meta(_)) && (start, chunk.lines) != (0, 0) {
            return Err("metadata after the first line".into());
        }
        match (rec, &mut names) {
            (Rec::Expr { id, e }, Some((_, p))) => place(*p, id, e, chunk)?,
            (Rec::Name { id, pre, comp }, Some((b, p))) => {
                let comp = comp.interned(&chunk.ar, |s| b.intern_str(s).0);
                name_rec(chunk, b, p, id, pre, comp)?;
            }
            (r, Some(_)) => keep(chunk, chunk.lines, r)?,
            (r, None) => chunk.recs.push((chunk.lines, r)),
        }
        chunk.lines += 1;
        pos = end + 1;
    }
    Ok(())
}

/// Expressions of consecutive lines with consecutive ids, `first` on, read before they are claimed
/// and written: applications, and binders where their names are not kept.
struct Batch {
    first: u64,
    len: usize,
    run: [(ExprKind, u32, u32); Batch::MOST],
}

impl Default for Batch {
    fn default() -> Self {
        Batch {
            first: 0,
            len: 0,
            run: [(ExprKind::App, 0, 0); Batch::MOST],
        }
    }
}

impl Batch {
    const MOST: usize = 64;

    /// Adds the expression `id`, with the children `x` and `y`.
    #[inline(always)]
    fn push(&mut self, id: u64, kind: ExprKind, x: u64, y: u64) -> Result<(), &'static str> {
        if self.len == 0 {
            self.first = id;
        }
        if id != self.first.wrapping_add(self.len as u64) || (x | y) >= u64::from(LOCAL_BIT) {
            return Err(MISPLACED);
        }
        self.run[self.len] = (kind, x as u32, y as u32);
        self.len += 1;
        Ok(())
    }

    /// Reads the lines of `bytes` from `pos` on that are applications, or binders whose names are not
    /// kept, and start before `limit`; writes them into the store, their ids claimed a word of the
    /// claims at a time ([`BulkWriter::claim_write_run`]); and says where they end.
    #[inline(always)]
    fn lines(
        &mut self,
        bytes: &[u8],
        mut pos: usize,
        limit: usize,
        p: Placer<'_>,
        chunk: &mut Chunk,
    ) -> Result<usize, &'static str> {
        // The largest id of a name that a binder gives (0 is defined in any file).
        let mut named = 0u64;
        while pos < limit {
            self.len = 0;
            loop {
                // Applications, a run at a time.
                while self.len < Batch::MOST
                    && pos < limit
                    && let Some((id, f, a, nl)) = fast::app_line(&bytes[pos..])
                {
                    self.push(id, ExprKind::App, f, a)?;
                    pos += nl + 1;
                }
                if p.to.binders {
                    break;
                }
                // Then binders, a run at a time.
                let before = self.len;
                while self.len < Batch::MOST
                    && pos < limit
                    && let Some((id, e, nl)) = fast::binder_line(&bytes[pos..])
                {
                    let (kind, name, ty, body) = match e {
                        ERec::Lam(n, t, b, _) => (ExprKind::Lam, n, t, b),
                        ERec::Pi(n, t, b, _) => (ExprKind::Pi, n, t, b),
                        _ => unreachable!("binder_line reads binders"),
                    };
                    self.push(id, kind, ty, body)?;
                    named = named.max(name);
                    pos += nl + 1;
                }
                if self.len == before {
                    break;
                }
            }
            if self.len == 0 {
                break;
            }
            let n = self.len as u64;
            if !chunk.exprs.define(self.first, n)
                || !p.writer.claim_write_run(self.first, &self.run[..self.len])
            {
                return Err(MISPLACED);
            }
            chunk.lines += n;
        }
        chunk.names.refer(named);
        Ok(pos)
    }
}

/// A name record read by a parser, its text interned. While the
/// thread interning records in file order is behind (`help`), the parser interns the name too
/// when its prefix is already interned (by any thread), and leaves the rest to that thread.
#[inline(always)]
fn name_rec(
    chunk: &mut Chunk,
    b: &mut slean_term::Builder<'_>,
    p: &Placer<'_>,
    id: u64,
    pre: u64,
    comp: Comp,
) -> Result<(), &'static str> {
    if p.to.maps.raw.is_none() && p.to.maps.names.get(pre).is_none() {
        return keep(chunk, chunk.lines, Rec::Name { id, pre, comp });
    }
    // (That the prefix is an earlier line's is known once the chunks before are read, `Ids`. Until
    // then it has a smaller id at least, so that no name is among its own prefixes.)
    chunk.names.refer(pre);
    let defined = chunk.names.define(id, 1) && pre < id && p.to.maps.define_name(b, id, pre, comp);
    defined.then_some(()).ok_or(MISPLACED)
}

/// Keeps a record, with `line` lines of the chunk before it, for whoever interns records in
/// file order.
fn keep(chunk: &mut Chunk, line: u64, mut r: Rec) -> Result<(), &'static str> {
    let Chunk {
        recs,
        ar,
        names,
        levels,
        exprs,
        ..
    } = chunk;
    refs(&mut r, ar, &mut |of, id| match of {
        Of::Name => names.refer(*id),
        Of::Level => levels.refer(*id),
        Of::Expr => exprs.refer(*id),
    });
    let defined = match &r {
        Rec::Name { id, .. } => names.define(*id, 1),
        Rec::Level { id, .. } => levels.define(*id, 1),
        Rec::Expr { .. } => false,
        Rec::Decl(_) | Rec::FastDecl(_) | Rec::Meta(_) => true,
    };
    recs.push((line, r));
    defined.then_some(()).ok_or(MISPLACED)
}

/// What an id stands for.
#[derive(Clone, Copy)]
enum Of {
    Name,
    Level,
    Expr,
}

/// Calls `f` with each id by which the line of `r` refers to an earlier one. These are all the places
/// where a record has such an id.
fn refs(r: &mut Rec, ar: &mut Arenas, f: &mut impl FnMut(Of, &mut u64)) {
    fn names(ids: &mut [u64], f: &mut impl FnMut(Of, &mut u64)) {
        ids.iter_mut().for_each(|n| f(Of::Name, n));
    }
    match r {
        Rec::Name { pre, .. } => f(Of::Name, pre),
        Rec::Level { l, .. } => match l {
            LRec::Succ(a) => f(Of::Level, a),
            LRec::Max(a, b) | LRec::IMax(a, b) => {
                f(Of::Level, a);
                f(Of::Level, b);
            }
            LRec::Param(n) => f(Of::Name, n),
        },
        Rec::Expr { e, .. } => expr_refs(e, ar, f),
        Rec::FastDecl(d) => {
            f(Of::Name, &mut d.name);
            names(ar.nums_mut(d.lps), f);
            f(Of::Expr, &mut d.ty);
            f(Of::Expr, &mut d.value);
            names(ar.nums_mut(d.all), f);
        }
        Rec::Decl(d) => {
            let empty = DRec::Inductive {
                types: Vec::new(),
                ctors: Vec::new(),
                recs: Vec::new(),
            };
            let Ok(there) = std::mem::replace(&mut **d, empty).map(&mut Each(f));
            **d = there;
        }
        Rec::Meta(_) => {}
    }
}

/// [`refs`] of a declaration: its names and terms are ids, and `map` comes by all of them.
struct Each<'f, F>(&'f mut F);

impl<F: FnMut(Of, &mut u64)> Parts<u64, u64, u64> for Each<'_, F> {
    type Name = u64;
    type Expr = u64;
    type Count = u64;
    type Error = std::convert::Infallible;
    fn name(&mut self, mut n: u64) -> Result<u64, Self::Error> {
        self.0(Of::Name, &mut n);
        Ok(n)
    }
    fn expr(&mut self, mut e: u64) -> Result<u64, Self::Error> {
        self.0(Of::Expr, &mut e);
        Ok(e)
    }
    fn count(&mut self, c: u64, _: &'static str) -> Result<u64, Self::Error> {
        Ok(c)
    }
}

/// [`refs`] of an expression.
#[inline(always)]
fn expr_refs(e: &mut ERec, ar: &mut Arenas, f: &mut impl FnMut(Of, &mut u64)) {
    match e {
        ERec::Sort(l) => f(Of::Level, l),
        ERec::Const(n, us) => {
            f(Of::Name, n);
            ar.nums_mut(*us).iter_mut().for_each(|u| f(Of::Level, u));
        }
        ERec::App(x, y) => {
            f(Of::Expr, x);
            f(Of::Expr, y);
        }
        ERec::Lam(n, t, b, _) | ERec::Pi(n, t, b, _) => {
            f(Of::Name, n);
            f(Of::Expr, t);
            f(Of::Expr, b);
        }
        ERec::Let(n, t, v, b, _) => {
            f(Of::Name, n);
            f(Of::Expr, t);
            f(Of::Expr, v);
            f(Of::Expr, b);
        }
        ERec::Proj(s, _, x) => {
            f(Of::Name, s);
            f(Of::Expr, x);
        }
        ERec::MData(x) => f(Of::Expr, x),
        ERec::BVar(_) | ERec::NatSmall(_) | ERec::NatBig(_) | ERec::Str(_) => {}
    }
}

/// spec 014 FR21: the ids of a file turned into places. The place of a name, a level or an expression
/// is how many of its kind come before it in the file, the anonymous name and level zero counted.
/// Exporters use places for ids, and the read relies on it: it writes an expression at its id while
/// the chunks before are still being parsed, and tells an earlier line from a later one by the id
/// ([`Ids`]). The format allows any ids, though, so a file that has others is read with this, which
/// gives each chunk its places, one chunk after another, before anything of it is written. It says
/// which line is wrong where there is none: a line that refers to what no earlier line defines, or
/// defines what one did.
struct Renumber {
    names: Places,
    levels: Places,
    exprs: Places,
}

impl Renumber {
    fn new() -> Self {
        Renumber {
            names: Places::new("name", true),
            levels: Places::new("level", true),
            exprs: Places::new("expression", false),
        }
    }

    /// The file's next chunk as [`parse_chunk`] gives it with a placer, made from the one it gave
    /// without.
    fn place(&mut self, read: Chunk, p: Placer<'_>) -> Chunk {
        let mut chunk = Chunk {
            lines: read.lines,
            err: read.err,
            ar: read.ar,
            ..Chunk::default()
        };
        for (line, mut r) in read.recs {
            let placed = match self.renumber(&mut r, &mut chunk.ar) {
                Ok(()) => match r {
                    Rec::Expr { id, e } => place(p, id, e, &mut chunk),
                    r => keep(&mut chunk, line, r).map_err(String::from),
                },
                Err(msg) => Err(msg),
            };
            if let Err(msg) = placed {
                (chunk.lines, chunk.err) = (line, Some(msg));
                break;
            }
        }
        chunk
    }

    /// Turns the ids of `r`, the next line, into places.
    fn renumber(&mut self, r: &mut Rec, ar: &mut Arenas) -> Result<(), String> {
        let mut found = Ok(());
        refs(r, ar, &mut |of, id| {
            if found.is_ok() {
                found = match of {
                    Of::Name => self.names.refer(id),
                    Of::Level => self.levels.refer(id),
                    Of::Expr => self.exprs.refer(id),
                };
            }
        });
        found?;
        match r {
            Rec::Name { id, .. } => self.names.define(id),
            Rec::Level { id, .. } => self.levels.define(id),
            Rec::Expr { id, .. } => self.exprs.define(id),
            Rec::Decl(_) | Rec::FastDecl(_) | Rec::Meta(_) => Ok(()),
        }
    }
}

/// The places of the names, the levels or the expressions (`what`) defined so far, by their ids.
struct Places {
    what: &'static str,
    /// How many there are.
    len: u32,
    of: IdMap,
}

impl Places {
    /// With the id 0 defined, or no id.
    fn new(what: &'static str, zero: bool) -> Self {
        let of = IdMap::new();
        if zero {
            of.insert(0, 0);
        }
        Places {
            what,
            len: u32::from(zero),
            of,
        }
    }

    /// The place of what `id` stands for.
    fn refer(&self, id: &mut u64) -> Result<(), String> {
        let place = self.of.get(*id);
        *id = u64::from(place.ok_or_else(|| format!("reference to undefined {} {id}", self.what))?);
        Ok(())
    }

    /// Gives `id` the next place.
    fn define(&mut self, id: &mut u64) -> Result<(), String> {
        if self.len >= LOCAL_BIT {
            return Err(format!("more than {} {}s", self.len, self.what));
        }
        if !self.of.insert(*id, self.len) {
            return Err(format!("{} {id} is defined twice", self.what));
        }
        *id = u64::from(self.len);
        self.len += 1;
        Ok(())
    }
}

/// The bytes a line has at most, and some 1 MiB: the strings and lists of a chunk's lines (16 MiB,
/// then what is left of its last line) have 32-bit places in its [`Arenas`], and one past them would
/// be read as another (spec 014 FR82).
const LINE_MOST: u32 = u32::MAX - (64 << 20);

/// Where the line at `pos` of `rb`, which holds the file from `read_start` on, ends: at its newline
/// or the file's end, reading more as it runs past the buffer. An error for one of `most` bytes or
/// more.
fn line_end(
    src: &dyn Source,
    size: u64,
    rb: &mut ReadBuf,
    read_start: u64,
    pos: usize,
    most: u32,
) -> Result<usize, String> {
    loop {
        if let Some(i) = memchr(b'\n', rb.bytes(), pos) {
            return Ok(i);
        }
        let have = read_start + rb.len as u64;
        if have >= size {
            return Ok(rb.len);
        }
        if slean_term::number(rb.len - pos, most).is_none() {
            return Err(format!("a line of {most} bytes or more"));
        }
        read_range(src, rb, have, 1 << 20)?;
    }
}

#[inline]
fn memchr(c: u8, s: &[u8], from: usize) -> Option<usize> {
    memchr::memchr(c, s.get(from..)?).map(|i| i + from)
}

fn read_source(src: &dyn Source, size: u64, opts: ReadOptions) -> Result<Export, ExportError> {
    let read = |renumber| read_with(src, size, CHUNK, opts, renumber);
    // An error means that some id is not a place, or that some line is wrong. Which one of the two,
    // and of which line, the read that turns ids into places says.
    let e = read(false).or_else(|_| read(true))?;
    // spec 014 FR21: the first line is the metadata.
    if e.meta.is_none() && size > 0 {
        return err(Some(1), "the first line is not the export's metadata");
    }
    Ok(e)
}

/// spec 014 DEC-5: how many chunks are parsed ahead of the records that are interned in file order. Without a bound all of
/// the file was, and every chunk's records and buffers held: the Mathlib export at -j 64 read in 1.47 s with a peak of
/// 2.9 GB, and with a bound in 0.95 s and 2.5 GB. (It takes as long with a half and with four times as many, on 16
/// threads as on 174: some 25 that parse give whoever interns the records enough to do.)
const AHEAD: usize = 64;

/// The bytes of a chunk. (With four times as many each the Mathlib export takes as long, on one thread as on 64.)
const CHUNK: u64 = 1 << 20;

/// What's done with each chunk, one after the other (spec 014 DEC-5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Stage {
    /// Its lines are parsed, and its expressions written into the store at their ids.
    Parse,
    /// Its names, levels and declarations are interned: after those of the chunk before.
    Records,
    /// Its expressions' names, levels and literals are translated: a name or level is defined before its uses, so
    /// they're all there once the records up to this chunk's are.
    FixUp,
    /// Its expressions can be read by whoever builds others: after those of the chunk before.
    Publish,
    /// The cached data of its expressions is computed where their children have theirs.
    Build,
    /// And of the rest: once the chunk before is built.
    Rest,
}

impl Stage {
    const ALL: [Stage; 6] = {
        use Stage::*;
        [Parse, Records, FixUp, Publish, Build, Rest]
    };
}

/// All that's done for a read, in the order in which it's begun where several can begin.
struct Steps {
    all: Vec<(Stage, usize)>,
    /// Where each stage of each chunk is among them.
    at: Vec<[usize; Stage::ALL.len()]>,
    /// A chunk is parsed only once the records of the one so many before it are interned.
    ahead: usize,
}

impl Steps {
    /// Those of `n` chunks. The records of a chunk come before what's left of the one before it: all others wait for these.
    fn new(n: usize, ahead: usize) -> Steps {
        let mut all = Vec::with_capacity(Stage::ALL.len() * n);
        let mut at = vec![[0; Stage::ALL.len()]; n];
        for row in 0..=n {
            for stage in Stage::ALL {
                let k = match stage {
                    Stage::Parse | Stage::Records => Some(row).filter(|k| *k < n),
                    _ => row.checked_sub(1),
                };
                if let Some(k) = k {
                    at[k][stage as usize] = all.len();
                    all.push((stage, k));
                }
            }
        }
        Steps { all, at, ahead }
    }

    /// The steps that the `i`th comes after.
    fn needs(&self, i: usize) -> impl Iterator<Item = usize> + use<> {
        let (stage, k) = self.all[i];
        let of = |stage: Stage, k: usize| self.at[k][stage as usize];
        let after_the_last_one = k.checked_sub(1).map(|b| of(stage, b));
        let needs = match stage {
            Stage::Parse => {
                let records = |b| of(Stage::Records, b);
                [k.checked_sub(self.ahead).map(records), None]
            }
            Stage::Records => [Some(of(Stage::Parse, k)), after_the_last_one],
            Stage::FixUp => [Some(of(Stage::Records, k)), None],
            Stage::Publish => [Some(of(Stage::FixUp, k)), after_the_last_one],
            Stage::Build => [Some(of(Stage::Publish, k)), None],
            Stage::Rest => [Some(of(Stage::Build, k)), after_the_last_one],
        };
        needs.into_iter().flatten()
    }
}

/// What one stage of a chunk leaves for the next.
#[derive(Default)]
struct Handed<'b> {
    c: Chunk,
    /// The expressions that it wrote: whoever is at the chunk reads and rewrites them.
    held: Option<Held<'b>>,
    /// The same, once they're as they stay.
    written: Option<Written<'b>>,
    /// Whether these are all of one range.
    is_one_range: bool,
    /// The ids of its expressions.
    ids: std::ops::Range<u32>,
    /// Those that aren't built yet.
    rest: Vec<u32>,
}

impl<'b> Handed<'b> {
    /// The chunk has what `writer` wrote.
    fn has(&mut self, writer: BulkWriter<'b>) {
        let its = writer.finish();
        self.is_one_range = its.is_ok();
        self.held = its.ok().flatten();
    }
}

/// What the records of one chunk leave for those of the next.
struct InOrder<'s, 'm> {
    load: Load<'s, 'm>,
    renumber: Option<Renumber>,
    /// The chunks consumed so far, their lines and expressions, and their names and levels (id 0 is the anonymous name, and
    /// level zero).
    chunks: usize,
    lines: u64,
    exprs: u64,
    names: u64,
    levels: u64,
    /// What is wrong with the first line that is wrong.
    wrong: Option<String>,
    /// The time that it took to intern them, and when that was done.
    busy: Duration,
    done: Instant,
}

impl InOrder<'_, '_> {
    /// Interns the records of the chunk `c`, the next one. `None`: something is wrong.
    fn takes(&mut self, c: &mut Chunk) -> Option<std::ops::Range<u32>> {
        // spec 014 FR21: the chunk's ids are the next places, and each of its lines refers to
        // earlier ones only.
        let follows = c.names.follow(self.names)
            && c.levels.follow(self.levels)
            && c.exprs.follow(self.exprs);
        if !follows {
            return None;
        }
        let began = Instant::now();
        for (line, r) in std::mem::take(&mut c.recs) {
            if let Err(msg) = self.load.record(r, &c.ar) {
                (c.lines, c.err) = (line, Some(msg));
                break;
            }
        }
        self.done = Instant::now();
        self.busy += self.done - began;
        self.lines += c.lines;
        if let Some(msg) = c.err.take() {
            self.wrong = Some(msg);
            return None;
        }
        self.names += c.names.seen;
        self.levels += c.levels.seen;
        let from = self.exprs;
        self.exprs += c.exprs.seen;
        self.chunks += 1;
        // (each below the bound that the bulk load began with, which is below 2^32)
        Some(from as u32..self.exprs as u32)
    }
}

/// The export `src`, in chunks of `chunk` bytes: expressions are written in parallel straight into the store at their ids while
/// parsing, names and levels are interned in order, and the names, levels
/// and literals of each chunk's expressions are translated and their cached data computed once the
/// chunk's records are interned, while later chunks are still parsed ([`Stage`]); the store then
/// builds its index in bulk.
///
/// The file's ids must be places, or `renumber` turns them into places first ([`Renumber`]). An error is
/// of the first line that is wrong with `renumber`; without, it may be any of what is wrong.
fn read_with(
    src: &dyn Source,
    size: u64,
    chunk: u64,
    opts: ReadOptions,
    renumber: bool,
) -> Result<Export, ExportError> {
    let times = slean_base::log("read-times");
    let t0 = Instant::now();
    let n_chunks = size.div_ceil(chunk).max(1) as usize;
    let store = Store::new();
    // Mathlib's export holds a name for every 1.5 KB and a string for every 14 KB: growing the
    // index's tables as they came cost 0.4 G instructions. Without binder names, a name for every
    // 7.6 KB is interned (spec 014 FR71): room for six times as many held 36 MB of table.
    let room = if opts.skip_binder_names {
        size / 4096
    } else {
        size / 1024
    };
    store.reserve_index(room as usize, (size / 8192) as usize, 0);
    // The shortest expression line (`{"bvar":0,"ie":5}` and a newline) has 18 bytes:
    // an over-estimate of the expression count, for one contiguous block.
    let reserve = (size / 18).min(u64::from(LOCAL_BIT) - 1) as u32 + 1;
    store.reserve_exprs(reserve);
    let binders = !opts.skip_binder_names;
    let bulk = store.bulk_exprs((size / 18 + 1).min(LOCAL_BIT.into()), binders);
    // spec 014 FR71: without binder names, a name is interned once something else names it.
    let maps = if opts.skip_binder_names {
        Maps::lazy()
    } else {
        Maps::new()
    };
    let mut load = Load::new(&store, &maps);
    let mdata = load.b.intern_mdata(KVMap(Vec::new()));
    let to = Target {
        store: &store,
        maps: &maps,
        binders,
        mdata,
    };
    let in_order = slean_base::sync::Mutex::new(InOrder {
        load,
        renumber: renumber.then(Renumber::new),
        chunks: 0,
        lines: 0,
        exprs: 0,
        names: 1,
        levels: 1,
        wrong: None,
        busy: Duration::ZERO,
        done: t0,
    });
    // (each is locked by one step at a time, for the next one comes after it)
    let handed: Vec<slean_base::sync::Mutex<Handed<'_>>> =
        (0..n_chunks).map(|_| Default::default()).collect();
    // One step: `None` where something is wrong.
    let step = |rb: &mut ReadBuf, stage: Stage, k: usize| -> Option<()> {
        let mut now = lock(&handed[k]);
        let now = &mut *now;
        let writer = bulk.writer();
        let placer = Placer {
            to: &to,
            chunk: k as u32,
            writer: &writer,
        };
        match stage {
            Stage::Parse => {
                let from = k as u64 * chunk;
                let bytes = (from, (from + chunk).min(size));
                now.c = parse_chunk(src, size, bytes, (!renumber).then_some(placer), rb);
                now.has(writer);
                // (the lines before a wrong one are read again)
                (now.c.err.is_none() || renumber).then_some(())
            }
            Stage::Records => {
                let mut all = lock(&in_order);
                if let Some(ids) = &mut all.renumber {
                    now.c = ids.place(std::mem::take(&mut now.c), placer);
                    now.has(writer);
                }
                now.ids = all.takes(&mut now.c)?;
                // The chunk's parser wrote exactly these ids: none when it has no expressions.
                let held = now.held.as_ref().map(Held::range);
                let its = (!now.ids.is_empty()).then(|| now.ids.clone());
                (now.is_one_range && held == its).then_some(())
            }
            Stage::FixUp => {
                let c = std::mem::take(&mut now.c);
                let is_right = fix_up(&store, &maps, &c, k as u32, &c.fix, now.held.as_mut());
                now.written = now.held.take().map(Held::written);
                is_right.then_some(())
            }
            Stage::Publish => match now.written.take() {
                Some(its) => bulk.publish(its).then_some(()),
                None => Some(()),
            },
            Stage::Build => {
                let built = store.bulk_build_exprs_ready(now.ids.start, now.ids.end);
                now.rest = built.ok()?;
                Some(())
            }
            Stage::Rest => {
                let rest = std::mem::take(&mut now.rest);
                let built = store.bulk_build_exprs_rest(now.ids.start, now.ids.end, &rest);
                built.ok()
            }
        }
    };
    let bail = AtomicBool::new(false);
    let steps = Steps::new(n_chunks, AHEAD);
    slean_base::desks::steps(
        slean_base::desks::Kind::default(),
        steps.all.len(),
        |i| steps.needs(i),
        ReadBuf::default,
        |rb, i| {
            let (stage, k) = steps.all[i];
            if !bail.load(Ordering::Relaxed) && step(rb, stage, k).is_none() {
                bail.store(true, Ordering::Relaxed);
            }
        },
    );
    let t_built = Instant::now();
    // What holds ids goes first: nothing holds one once the bulk load ends.
    drop(handed);
    let all = in_order
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
    if bail.load(Ordering::Relaxed) || all.chunks != n_chunks {
        return match all.wrong {
            Some(msg) => err(Some(all.lines + 1), msg),
            None => err(None, MISPLACED),
        };
    }
    drop(bulk);
    let (n, lines) = (all.exprs as u32, all.lines);
    let Load { decls, meta, .. } = all.load;
    let t3 = Instant::now();
    // The index is built now or after the read.
    if opts.defer_index {
        store.bulk_publish_exprs_unindexed(n);
    } else {
        store.bulk_index_exprs_and_publish(n);
    }
    if let Some(t) = &times {
        t.write(&format!(
            "read phases: parse and records {:.2?} (records interned in {:.2?}), builder done {:.2?} later, index {:.2?}\n",
            all.done - t0,
            all.busy,
            t_built.saturating_duration_since(all.done),
            t3.elapsed()
        ));
    }
    let store = if opts.defer_index {
        store.freeze_deferring_expr_index(n)
    } else {
        store.freeze()
    };
    Ok(Export {
        store,
        meta,
        decls,
        lines,
    })
}

fn lock<T>(m: &slean_base::sync::Mutex<T>) -> slean_base::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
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
                let v = Natural::from_decimal(digits.as_bytes());
                let Some(v) = v.filter(|v| v.to_u64().is_none()) else {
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

/// A map from ids to 32-bit numbers, a store's ids or places: dense for small ids, hashed beyond.
/// Several threads may define ids while others read them: the dense part is chunks of
/// atomics, allocated once and never moved.
struct IdMap {
    dense: Box<[slean_base::sync::OnceLock<Box<[AtomicU32]>>]>,
    sparse: slean_base::sync::Mutex<HashMap<u64, u32>>,
}

const DENSE_LIMIT: u64 = 1 << 28;
const NO_ID: u32 = u32::MAX;
/// Ids per chunk of the dense part.
const ID_CHUNK_BITS: u32 = 16;

impl IdMap {
    fn new() -> Self {
        IdMap {
            dense: (0..DENSE_LIMIT >> ID_CHUNK_BITS)
                .map(|_| slean_base::sync::OnceLock::new())
                .collect(),
            sparse: slean_base::sync::Mutex::new(HashMap::new()),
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
            let new = !m.contains_key(&id);
            m.entry(id).or_insert(v);
            new
        }
    }
}

/// The store's names and levels by their ids in the file, shared by the thread that defines ids and
/// the threads that read them.
struct Maps {
    names: IdMap,
    levels: IdMap,
    /// spec 014 FR71: the name records not interned yet, when names are interned only once
    /// something but a binder names them ([`Maps::lazy`]).
    raw: Option<RawNames>,
}

/// spec 014 FR71: name records kept as read, by id: the prefix's id, and the component (a string's
/// id in the store, or a number below 2^31 tagged with the top bit).
struct RawNames {
    pre: IdMap,
    comp: IdMap,
    /// The number components from [`RAW_BIG`] on (macro scopes'), by id.
    big: slean_base::sync::Mutex<HashMap<u64, NameNumber>>,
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
        let number = match comp {
            Comp::Str(Text::Id(s)) => return (s & RAW_NUM == 0).then_some(s),
            Comp::Num(v) if v < u64::from(RAW_BIG & !RAW_NUM) => return Some(v as u32 | RAW_NUM),
            Comp::Num(v) => NameNumber::Small(v),
            Comp::Big(Text::Id(digits)) => NameNumber::Big(StrId(digits)),
            Comp::Str(Text::At(_)) | Comp::Big(Text::At(_)) => return None,
        };
        let mut big = self.big.lock().unwrap_or_else(|p| p.into_inner());
        big.insert(id, number);
        Some(RAW_BIG)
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
            NameView::Num(base, NameNumber::Small(u64::from(c & !RAW_NUM)))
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

    /// Records the name `id` (prefix `pre`, component `comp`, its string interned): kept as read where
    /// names are ([`Maps::raw`]), interned at once (`b`) otherwise. False if `id` is defined twice, or
    /// its prefix is not defined.
    fn define_name(&self, b: &mut Builder<'_>, id: u64, pre: u64, comp: Comp) -> bool {
        if let Some(raw) = &self.raw {
            let (Some(c), Ok(pre)) = (raw.comp_of(id, comp), u32::try_from(pre)) else {
                return false;
            };
            return id != 0 && raw.comp.insert(id, c) && raw.pre.insert(id, pre);
        }
        let Some(prefix) = self.names.get(pre).map(NameId) else {
            return false;
        };
        let n = match comp {
            Comp::Str(Text::Id(s)) => NameView::Str(prefix, StrId(s)),
            Comp::Num(v) => NameView::Num(prefix, NameNumber::Small(v)),
            Comp::Big(Text::Id(digits)) => NameView::Num(prefix, NameNumber::Big(StrId(digits))),
            Comp::Str(Text::At(_)) | Comp::Big(Text::At(_)) => {
                unreachable!("a name's text is interned first")
            }
        };
        self.names.insert(id, b.intern_name(n).0)
    }

    /// The store's name for the file's name `id`, interning it (prefixes first) when it was
    /// kept as read; `None` if undefined.
    fn name(&self, b: &mut Builder<'_>, id: u64) -> Option<NameId> {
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
            // (a smaller id: this ends)
            if pre >= at {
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

/// The sequential half of reading: interns names and levels and makes the declarations, in file
/// order. (Their expressions are where the parsers wrote them.)
struct Load<'s, 'm> {
    b: Builder<'s>,
    maps: &'m Maps,
    decls: Vec<ExportDecl>,
    meta: Option<Meta>,
}

impl<'s, 'm> Load<'s, 'm> {
    fn new(store: &'s Store, maps: &'m Maps) -> Self {
        Load {
            b: store.builder(),
            maps,
            decls: Vec::new(),
            meta: None,
        }
    }

    #[inline]
    fn name_of(&mut self, id: u64) -> Result<NameId, String> {
        Ok(self.maps.name(&mut self.b, id).ok_or(MISPLACED)?)
    }

    #[inline]
    fn level(&self, id: u64) -> Result<LevelId, String> {
        Ok(LevelId(self.maps.levels.get(id).ok_or(MISPLACED)?))
    }

    /// (That an earlier line defines it is known: [`Ids::follow`].)
    #[inline]
    fn expr_of(&self, id: u64) -> Result<ExprId, String> {
        Ok(ExprId(id32(id)?))
    }

    fn names(&mut self, ids: &[u64]) -> Result<Vec<NameId>, String> {
        ids.iter().map(|&i| self.name_of(i)).collect()
    }

    fn cval_of(&mut self, name: u64, lps: &[u64], ty: u64) -> Result<ConstantVal, String> {
        Ok(ConstantVal {
            name: self.name_of(name)?,
            level_params: self.names(lps)?,
            ty: self.expr_of(ty)?,
        })
    }

    fn record(&mut self, r: Rec, ar: &Arenas) -> Result<(), String> {
        match r {
            Rec::Name { id, pre, comp } => {
                let comp = comp.interned(ar, |s| self.b.intern_str(s).0);
                if !self.maps.define_name(&mut self.b, id, pre, comp) {
                    return Err(MISPLACED.into());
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
                        let n = self.name_of(n)?;
                        self.b.mk_param(n)
                    }
                };
                if !self.maps.levels.insert(id, l.0) {
                    return Err(MISPLACED.into());
                }
            }
            // (its parser wrote it into the store: `place`)
            Rec::Expr { .. } => return Err(MISPLACED.into()),
            Rec::Decl(d) => {
                let d = (*d).map(self)?;
                self.decls.push(d);
            }
            Rec::FastDecl(f) => {
                let cval = self.cval_of(f.name, ar.nums(f.lps), f.ty)?;
                let value = self.expr_of(f.value)?;
                let all = self.names(ar.nums(f.all))?;
                self.decls.push(ExportDecl::Constant(match f.def {
                    Some((hints, safety)) => ConstantInfo::Defn(DefinitionVal {
                        cval,
                        value,
                        hints,
                        safety,
                        all,
                    }),
                    None => ConstantInfo::Thm(TheoremVal { cval, value, all }),
                }));
            }
            Rec::Meta(m) => {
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
}

/// A declaration of the file into the store: the names and terms that its numbers stand for, and its counts in 32 bits.
impl Parts<u64, u64, u64> for Load<'_, '_> {
    type Name = NameId;
    type Expr = ExprId;
    type Count = u32;
    type Error = String;
    fn name(&mut self, n: u64) -> Result<NameId, String> {
        self.name_of(n)
    }
    fn expr(&mut self, e: u64) -> Result<ExprId, String> {
        self.expr_of(e)
    }
    fn count(&mut self, c: u64, what: &'static str) -> Result<u32, String> {
        u32_of(c, what)
    }
}

#[cfg(test)]
mod tests;
