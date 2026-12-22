//! A pack's compact encoding (spec 017 FR52, DEC-9): the download and cold-storage form of the same
//! logical bytes. Each section is split into streams of its structural fields (derived fields,
//! offsets and padding left out: counts stand for offsets), each stream one zstd frame of at most
//! an 8 MiB window. Unpacking ([`decode`]) decompresses the streams, rebuilds every row, and
//! recomputes the derived fields (names', levels' and expressions' hashes, flags, loose bound
//! variable ranges and support masks) children first with slean-term's own node functions, the
//! ones its store interns with: no store, no hash-consing index. The result is the raw pack byte
//! for byte: its content id, which the compact pack records, is checked, and [`encode`] refuses a
//! pack it would not give back exactly.
//!
//! Streams, by section:
//! - names: kinds, prefixes as `self - prefix` (children first: small), string ids, numbers;
//! - levels: kinds, child levels as `self - child`, parameter and metavariable names;
//! - expressions: a tag (the view's kind, binder info, `nonDep`), child expressions as
//!   `self - child`, then the other references by their table (names, levels, level lists,
//!   strings, big naturals, metadata, free variables) and the scalars (bound variable indexes,
//!   small literals, projection indexes);
//! - offset tables (strings, level lists, big naturals, metadata, syntax, lists): lengths, data;
//! - values: kinds, tags, reference counts, scalar lengths; their references split by space
//!   (values as `owner - target`, names, expressions, the others, small scalars, wide scalars);
//! - constants: one stream per field (the module delta-coded);
//! - any other section: its bytes.
//!
//! Every stream is read with its bounds checked and every rebuilt reference is checked where the
//! derived pass reads it: a corrupt compact pack is an [`Error`], never a panic or an
//! out-of-bounds read.

use crate::format::*;
use crate::raw::{Backing, Error as PackError, Pack};
use crate::terms::TermTables;
use crate::write::{self, Placed};
use slean_term::{
    BinderInfo, ContentHashes, ExprId, ExprNode, ExprView, FVarId, LEVEL_HAS_MVAR, LEVEL_HAS_PARAM,
    LevelId, LevelNode, LevelView, LevelsId, MDataId, NameId, NameNode, NameView, NatId, NodeEnv,
    StrId, SyntaxId,
};
use std::fmt;
use std::sync::Arc;

/// Why a pack cannot be encoded or a compact pack decoded.
#[derive(Debug)]
pub enum Error {
    /// The pack's header, directory or a table.
    Pack(PackError),
    /// A compact pack's streams or rows break their layout.
    Corrupt(String),
    /// zstd refused a stream.
    Zstd(String),
    /// A pack this encoding would not give back byte for byte (its rows are not canonical).
    NotExact(String),
    /// The file a compact pack is decoded into could not be sized or mapped.
    Output(std::io::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Pack(e) => write!(f, "{e}"),
            Error::Corrupt(m) => write!(f, "compact pack: {m}"),
            Error::Zstd(m) => write!(f, "compact pack: zstd: {m}"),
            Error::NotExact(m) => write!(f, "compact pack: not exact: {m}"),
            Error::Output(e) => write!(f, "compact pack: its raw file: {e}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<PackError> for Error {
    fn from(e: PackError) -> Error {
        Error::Pack(e)
    }
}

type Result<T> = std::result::Result<T, Error>;

fn corrupt(m: impl Into<String>) -> Error {
    Error::Corrupt(m.into())
}

/// The zstd level of a release's or the CDN's compact packs.
pub const RELEASE_LEVEL: i32 = 19;

/// A stream's zstd window: at most 8 MiB (elan's limit for the archives that carry packs).
const WINDOW_LOG: u32 = 23;

/// How a stream is stored.
const AS_IS: u8 = 0;
const ZSTD: u8 = 1;

// ---- Little helpers ----------------------------------------------------------------------

fn put_var(out: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().expect("4 bytes"))
}

fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().expect("8 bytes"))
}

/// A stream read with its bounds checked.
struct Reader<'a> {
    b: &'a [u8],
    pos: usize,
    what: &'static str,
}

impl<'a> Reader<'a> {
    fn new(b: &'a [u8], what: &'static str) -> Reader<'a> {
        Reader { b, pos: 0, what }
    }

    fn err(&self) -> Error {
        corrupt(format!("{} stream cut short", self.what))
    }

    fn byte(&mut self) -> Result<u8> {
        let c = *self.b.get(self.pos).ok_or_else(|| self.err())?;
        self.pos += 1;
        Ok(c)
    }

    fn var(&mut self) -> Result<u64> {
        let mut v = 0u64;
        for shift in (0..64).step_by(7) {
            let c = self.byte()?;
            // (the tenth byte holds the 64th bit alone)
            if shift == 63 && c > 1 {
                break;
            }
            v |= u64::from(c & 0x7f) << shift;
            if c & 0x80 == 0 {
                return Ok(v);
            }
        }
        Err(corrupt(format!("{} stream: a varint too long", self.what)))
    }

    fn var32(&mut self) -> Result<u32> {
        u32::try_from(self.var()?)
            .map_err(|_| corrupt(format!("{}: a count past 32 bits", self.what)))
    }

    fn done(&self) -> Result<()> {
        if self.pos == self.b.len() {
            Ok(())
        } else {
            Err(corrupt(format!("{} stream: bytes left over", self.what)))
        }
    }
}

/// u32 words as four byte planes (all low bytes, then the next, ...): references that are mostly
/// small leave long runs of zero bytes for zstd.
fn put_planes(v: &[u32]) -> Vec<u8> {
    let n = v.len();
    let mut out = vec![0u8; n * 4];
    for (i, x) in v.iter().enumerate() {
        let b = x.to_le_bytes();
        for p in 0..4 {
            out[p * n + i] = b[p];
        }
    }
    out
}

/// [`put_planes`]'s words, in order: de-interleaved once when made (one pass the compiler
/// vectorizes), then read one by one with a bound check only; or a chunk's cursor over words
/// de-interleaved once for every chunk ([`Planes::at`]).
struct Planes<'w> {
    words: std::borrow::Cow<'w, [u32]>,
    next: usize,
    what: &'static str,
}

/// [`put_planes`]'s bytes as their words.
fn plane_words(b: &[u8], what: &'static str) -> Result<Vec<u32>> {
    if b.len() % 4 != 0 {
        return Err(corrupt(format!("{what} planes: not whole words")));
    }
    let n = b.len() / 4;
    let (p0, rest) = b.split_at(n);
    let (p1, rest) = rest.split_at(n);
    let (p2, p3) = rest.split_at(n);
    Ok(p0
        .iter()
        .zip(p1)
        .zip(p2)
        .zip(p3)
        .map(|(((&a, &b), &c), &d)| u32::from_le_bytes([a, b, c, d]))
        .collect())
}

impl Planes<'static> {
    fn new(b: &[u8], what: &'static str) -> Result<Planes<'static>> {
        Ok(Planes {
            words: std::borrow::Cow::Owned(plane_words(b, what)?),
            next: 0,
            what,
        })
    }
}

impl<'w> Planes<'w> {
    /// A cursor over `words` from word `next` on.
    fn at(words: &'w [u32], next: usize, what: &'static str) -> Planes<'w> {
        Planes {
            words: std::borrow::Cow::Borrowed(words),
            next,
            what,
        }
    }

    #[inline]
    fn next(&mut self) -> Result<u32> {
        let w = *self
            .words
            .get(self.next)
            .ok_or_else(|| corrupt(format!("{} stream cut short", self.what)))?;
        self.next += 1;
        Ok(w)
    }

    fn done(&self) -> Result<()> {
        if self.next == self.words.len() {
            Ok(())
        } else {
            Err(corrupt(format!("{} stream: words left over", self.what)))
        }
    }
}

// ---- Streams -----------------------------------------------------------------------------

/// The largest chunk of a stream compressed on its own: a stream past it is cut into chunks of
/// it, each its own zstd frame, so that one stream's chunks compress and decompress on many
/// threads (a chunk is one window: cutting at it loses only the matches across a cut).
const CHUNK: usize = 1 << WINDOW_LOG;

/// A stream cut into chunks ([`CHUNK`]): the chunk count (u32), then per chunk its length, its
/// stored length (u32 each) and how it is stored, then the chunks' stored bytes in order.
const CHUNKS: u8 = 2;

/// What a compressor at the release level holds: tables of about 100 MB, so that one per thread of
/// a many-core machine took the core's encode to a 7.7 GB peak (spec 010 FR58: as many compress at
/// once as the memory's room holds; a decompressor holds next to nothing: decoding runs on every
/// thread).
const COMPRESSOR_BYTES: u64 = 100 << 20;

/// One chunk compressed at `level`, or kept as it is when zstd does not make it smaller.
fn compress_one(s: &[u8], level: i32) -> Result<(u8, Vec<u8>)> {
    if s.is_empty() {
        return Ok((AS_IS, Vec::new()));
    }
    let mut c = zstd::bulk::Compressor::new(level).map_err(|e| Error::Zstd(e.to_string()))?;
    c.set_parameter(zstd::zstd_safe::CParameter::WindowLog(WINDOW_LOG))
        .map_err(|e| Error::Zstd(e.to_string()))?;
    let z = c.compress(s).map_err(|e| Error::Zstd(e.to_string()))?;
    Ok(if z.len() < s.len() {
        (ZSTD, z)
    } else {
        (AS_IS, s.to_vec())
    })
}

/// Every section's streams compressed in one pool of threads (a stream past [`CHUNK`] as its
/// chunks), then each section's bytes: the stream count (u32), then per stream its length, its
/// stored length (u64 each) and how it is stored, then the streams' stored bytes in order.
fn pack_sections(sections: &[Vec<Vec<u8>>], level: i32) -> Result<Vec<Vec<u8>>> {
    // (section, stream, chunk range)
    let mut jobs: Vec<(usize, usize, std::ops::Range<usize>)> = Vec::new();
    for (i, streams) in sections.iter().enumerate() {
        for (j, s) in streams.iter().enumerate() {
            if s.len() <= CHUNK {
                jobs.push((i, j, 0..s.len()));
            } else {
                jobs.extend(
                    (0..s.len())
                        .step_by(CHUNK)
                        .map(|a| (i, j, a..(a + CHUNK).min(s.len()))),
                );
            }
        }
    }
    let mut done = slean_base::concurrency::par_map_with_mem(jobs.len(), COMPRESSOR_BYTES, |k| {
        let (i, j, ref r) = jobs[k];
        compress_one(&sections[i][j][r.clone()], level)
    })
    .into_iter();
    let mut out = Vec::with_capacity(sections.len());
    for streams in sections {
        let mut b = Vec::new();
        b.extend_from_slice(&(streams.len() as u32).to_le_bytes());
        let mut bodies = Vec::with_capacity(streams.len());
        for s in streams {
            let (how, body) = if s.len() <= CHUNK {
                done.next().expect("a job per chunk")?
            } else {
                let n = s.len().div_ceil(CHUNK);
                let mut table = Vec::with_capacity(4 + 9 * n);
                table.extend_from_slice(&(n as u32).to_le_bytes());
                let mut frames = Vec::new();
                for c in 0..n {
                    let (how, z) = done.next().expect("a job per chunk")?;
                    let raw = (s.len() - c * CHUNK).min(CHUNK) as u32;
                    table.extend_from_slice(&raw.to_le_bytes());
                    table.extend_from_slice(&(z.len() as u32).to_le_bytes());
                    table.push(how);
                    frames.push(z);
                }
                for z in frames {
                    table.extend_from_slice(&z);
                }
                (CHUNKS, table)
            };
            b.extend_from_slice(&(s.len() as u64).to_le_bytes());
            b.extend_from_slice(&(body.len() as u64).to_le_bytes());
            b.push(how);
            bodies.push(body);
        }
        for z in bodies {
            b.extend_from_slice(&z);
        }
        out.push(b);
    }
    Ok(out)
}

/// A section's stream table: each stream's length (at most `cap`), how it is stored, and where
/// its stored bytes are in `b`.
fn stream_table(
    b: &[u8],
    want: usize,
    cap: u64,
) -> Result<Vec<(usize, u8, std::ops::Range<usize>)>> {
    if b.len() < 4 {
        return Err(corrupt("a section without its stream table"));
    }
    let n = u32_at(b, 0) as usize;
    if n != want {
        return Err(corrupt(format!(
            "a section of {n} streams, its kind has {want}"
        )));
    }
    let table_end = n
        .checked_mul(17)
        .and_then(|t| t.checked_add(4))
        .filter(|&e| e <= b.len())
        .ok_or_else(|| corrupt("a stream table past its section"))?;
    let mut entries = Vec::with_capacity(n);
    let mut at = table_end;
    for i in 0..n {
        let e = 4 + 17 * i;
        let (len, stored, how) = (u64_at(b, e), u64_at(b, e + 8), b[e + 16]);
        // No zstd frame expands past 2^17 times its size (a block of runs), nor a stream past
        // its bound: a crafted length is refused before anything is allocated for it.
        if len > cap || len > stored.saturating_mul(1 << 17).saturating_add(1 << 20) {
            return Err(corrupt(format!(
                "a stream of {len} bytes in a section of at most {cap}"
            )));
        }
        let end = usize::try_from(stored)
            .ok()
            .and_then(|s| at.checked_add(s))
            .filter(|&e| e <= b.len())
            .ok_or_else(|| corrupt("a stream past its section"))?;
        entries.push((len as usize, how, at..end));
        at = end;
    }
    if at != b.len() {
        return Err(corrupt("bytes after a section's streams"));
    }
    Ok(entries)
}

/// A stream's chunks: how each is stored, where its stored bytes are (`at` is where the stream's
/// stored bytes start in the pack) and its length; one chunk unless it is stored as [`CHUNKS`].
fn chunks_of(
    how: u8,
    s: &[u8],
    at: usize,
    len: usize,
) -> Result<Vec<(u8, std::ops::Range<usize>, usize)>> {
    if how != CHUNKS {
        return Ok(vec![(how, at..at + s.len(), len)]);
    }
    let bad = || corrupt("a stream's chunk table");
    if s.len() < 4 {
        return Err(bad());
    }
    let n = u32_at(s, 0) as usize;
    let table_end = n
        .checked_mul(9)
        .and_then(|t| t.checked_add(4))
        .filter(|&e| e <= s.len())
        .ok_or_else(bad)?;
    let mut out = Vec::with_capacity(n);
    let (mut from, mut total) = (table_end, 0usize);
    for c in 0..n {
        let e = 4 + 9 * c;
        let (raw, stored, how) = (u32_at(s, e) as usize, u32_at(s, e + 4) as usize, s[e + 8]);
        if raw > CHUNK || !matches!(how, AS_IS | ZSTD) {
            return Err(bad());
        }
        let end = from
            .checked_add(stored)
            .filter(|&x| x <= s.len())
            .ok_or_else(bad)?;
        out.push((how, at + from..at + end, raw));
        from = end;
        total += raw;
    }
    if from != s.len() || total != len {
        return Err(bad());
    }
    Ok(out)
}

/// One chunk's bytes, written into `dst` (exactly its length once decompressed).
fn decompress_into(how: u8, s: &[u8], dst: &mut [u8]) -> Result<()> {
    match how {
        AS_IS if s.len() == dst.len() => {
            dst.copy_from_slice(s);
            Ok(())
        }
        ZSTD => {
            let mut d = zstd::bulk::Decompressor::new().map_err(|e| Error::Zstd(e.to_string()))?;
            d.set_parameter(zstd::zstd_safe::DParameter::WindowLogMax(WINDOW_LOG))
                .map_err(|e| Error::Zstd(e.to_string()))?;
            let n = d
                .decompress_to_buffer(s, dst)
                .map_err(|e| Error::Zstd(e.to_string()))?;
            if n != dst.len() {
                return Err(corrupt("a stream shorter than its length"));
            }
            Ok(())
        }
        _ => Err(corrupt("a stream stored in an unknown way")),
    }
}

/// Every section's streams of `pack`, decompressed in one pool of threads, chunk by chunk. A
/// stream is at most four times its raw section (planes and varints of its rows), so a crafted
/// length cannot exhaust memory.
fn unpack_sections(pack: &Pack) -> Result<Vec<Vec<Vec<u8>>>> {
    let bytes = pack.bytes();
    // Per section, per stream: its length and its chunks.
    let mut tables = Vec::with_capacity(pack.sections.len());
    for s in &pack.sections {
        let cap = s.logical.saturating_mul(4).max(1 << 16);
        let b = &bytes[s.range.clone()];
        let mut streams = Vec::new();
        for (len, how, r) in stream_table(b, stream_count(s.kind), cap)? {
            let at = s.range.start + r.start;
            streams.push((len, chunks_of(how, &b[r], at, len)?));
        }
        tables.push(streams);
    }
    let mut out: Vec<Vec<Vec<u8>>> = tables
        .iter()
        .map(|t| t.iter().map(|(len, _)| vec![0u8; *len]).collect())
        .collect();
    // Every chunk's destination, a disjoint piece of its stream.
    let mut jobs: Vec<(
        u8,
        std::ops::Range<usize>,
        slean_base::sync::Mutex<Option<&mut [u8]>>,
    )> = Vec::new();
    for (t, streams) in tables.iter().zip(out.iter_mut()) {
        for ((_, chunks), buf) in t.iter().zip(streams.iter_mut()) {
            let mut rest: &mut [u8] = buf;
            for (how, src, raw) in chunks {
                let (dst, tail) = std::mem::take(&mut rest).split_at_mut(*raw);
                rest = tail;
                jobs.push((*how, src.clone(), slean_base::sync::Mutex::new(Some(dst))));
            }
        }
    }
    let done = slean_base::concurrency::par_map(jobs.len(), |k| {
        let (how, ref src, ref dst) = jobs[k];
        let dst = dst.lock().expect("a job").take().expect("each job once");
        decompress_into(how, &bytes[src.clone()], dst)
    });
    done.into_iter().collect::<Result<Vec<()>>>()?;
    drop(jobs);
    Ok(out)
}

// ---- Section codecs ----------------------------------------------------------------------

/// The streams of each section kind.
fn stream_count(kind: SectionKind) -> usize {
    use SectionKind as K;
    match kind {
        K::Name => 4,
        K::Level => 3,
        K::Expr => 11,
        K::Str | K::Levels | K::Nat | K::MData | K::Syntax | K::List => 2,
        K::Value => 4,
        K::ValueRefs => 7,
        K::Const => 8,
        // Derived from the module and constant rows and the IR parts: rebuilt at unpack.
        K::Index | K::IrIndex => 0,
        _ => 1,
    }
}

const ROW: usize = 24;

/// spec 017 DEC-11: the length of an expression row ([`slean_term::rows`]).
const XROW: usize = slean_term::rows::ROW;

fn rows24(b: &[u8], rows: u64, what: &str) -> Result<usize> {
    let n = usize::try_from(rows).map_err(|_| corrupt(format!("{what}: rows past memory")))?;
    if n.checked_mul(ROW) != Some(b.len()) {
        return Err(corrupt(format!("{what}: {n} rows in {} bytes", b.len())));
    }
    Ok(n)
}

/// An all-zero row: a hole the store left (an id reserved, never written).
fn is_hole(r: &[u8]) -> bool {
    r.iter().all(|&b| b == 0)
}

fn encode_names(b: &[u8], rows: u64) -> Result<Vec<Vec<u8>>> {
    let n = rows24(b, rows, "names")?;
    let (mut kinds, mut pre, mut strs, mut nums) =
        (Vec::with_capacity(n), Vec::new(), Vec::new(), Vec::new());
    for i in 0..n {
        let r: &[u8; 24] = b[i * ROW..i * ROW + ROW].try_into().expect("24 bytes");
        if is_hole(r) {
            kinds.push(3);
            continue;
        }
        let node =
            NameNode::from_le_bytes(r).ok_or_else(|| Error::NotExact(format!("name {i}")))?;
        match node.view() {
            NameView::Anonymous => kinds.push(0),
            NameView::Str(p, s) => {
                kinds.push(1);
                pre.push((i as u32).wrapping_sub(p.0));
                strs.push(s.0);
            }
            NameView::Num(p, v) => {
                kinds.push(2);
                pre.push((i as u32).wrapping_sub(p.0));
                put_var(&mut nums, v);
            }
        }
    }
    Ok(vec![kinds, put_planes(&pre), put_planes(&strs), nums])
}

/// A name row's structural fields, or `None` for a hole.
fn decode_names(s: &[Vec<u8>], rows: u64) -> Result<Vec<Option<NameView>>> {
    let n = usize::try_from(rows).map_err(|_| corrupt("names: rows past memory"))?;
    if s[0].len() != n {
        return Err(corrupt("names: kinds"));
    }
    let (mut pre, mut strs, mut nums) = (
        Planes::new(&s[1], "name prefixes")?,
        Planes::new(&s[2], "name strings")?,
        Reader::new(&s[3], "name numbers"),
    );
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let prefix = |d: u32| NameId((i as u32).wrapping_sub(d));
        out.push(match s[0][i] {
            0 => Some(NameView::Anonymous),
            1 => Some(NameView::Str(prefix(pre.next()?), StrId(strs.next()?))),
            2 => Some(NameView::Num(prefix(pre.next()?), nums.var()?)),
            3 => None,
            k => return Err(corrupt(format!("name {i}: kind {k}"))),
        });
    }
    pre.done()?;
    strs.done()?;
    nums.done()?;
    Ok(out)
}

fn encode_levels(b: &[u8], rows: u64) -> Result<Vec<Vec<u8>>> {
    let n = rows24(b, rows, "levels")?;
    let (mut kinds, mut kids, mut names) = (Vec::with_capacity(n), Vec::new(), Vec::new());
    for i in 0..n {
        let r: &[u8; 24] = b[i * ROW..i * ROW + ROW].try_into().expect("24 bytes");
        if is_hole(r) {
            kinds.push(6);
            continue;
        }
        let node =
            LevelNode::from_le_bytes(r).ok_or_else(|| Error::NotExact(format!("level {i}")))?;
        let me = i as u32;
        match node.view() {
            LevelView::Zero => kinds.push(0),
            LevelView::Succ(l) => {
                kinds.push(1);
                kids.push(me.wrapping_sub(l.0));
            }
            LevelView::Max(x, y) => {
                kinds.push(2);
                kids.push(me.wrapping_sub(x.0));
                kids.push(me.wrapping_sub(y.0));
            }
            LevelView::IMax(x, y) => {
                kinds.push(3);
                kids.push(me.wrapping_sub(x.0));
                kids.push(me.wrapping_sub(y.0));
            }
            LevelView::Param(p) => {
                kinds.push(4);
                names.push(p.0);
            }
            LevelView::MVar(m) => {
                kinds.push(5);
                names.push(m.0);
            }
        }
    }
    Ok(vec![kinds, put_planes(&kids), put_planes(&names)])
}

fn decode_levels(s: &[Vec<u8>], rows: u64) -> Result<Vec<Option<LevelView>>> {
    let n = usize::try_from(rows).map_err(|_| corrupt("levels: rows past memory"))?;
    if s[0].len() != n {
        return Err(corrupt("levels: kinds"));
    }
    let (mut kids, mut names) = (
        Planes::new(&s[1], "level children")?,
        Planes::new(&s[2], "level names")?,
    );
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let me = i as u32;
        let mut kid = || kids.next().map(|d| LevelId(me.wrapping_sub(d)));
        out.push(match s[0][i] {
            0 => Some(LevelView::Zero),
            1 => Some(LevelView::Succ(kid()?)),
            2 => {
                let x = kid()?;
                Some(LevelView::Max(x, kid()?))
            }
            3 => {
                let x = kid()?;
                Some(LevelView::IMax(x, kid()?))
            }
            4 => Some(LevelView::Param(NameId(names.next()?))),
            5 => Some(LevelView::MVar(NameId(names.next()?))),
            6 => None,
            k => return Err(corrupt(format!("level {i}: kind {k}"))),
        });
    }
    kids.done()?;
    names.done()?;
    Ok(out)
}

/// The expression streams, in order: tags, child expressions, names, levels, level lists,
/// strings, big naturals, metadata, free variables, scalars, and the holes' ids (rare; kept apart
/// so that the tag stream needs no hole tag but 0xff).
fn encode_exprs(b: &[u8], rows: u64) -> Result<Vec<Vec<u8>>> {
    let n32 = u32::try_from(rows).map_err(|_| corrupt("exprs: rows past memory"))?;
    let n = n32 as usize;
    // spec 017 DEC-11: the 16-byte rows and their cold table (a decode writes no other: the
    // 24-byte rows of packs written before them are not encoded).
    if n.checked_mul(24) == Some(b.len()) {
        return Err(Error::NotExact(
            "exprs: 24-byte rows (a pack written before spec 017 DEC-11)".into(),
        ));
    }
    let sec = slean_term::rows::ExprSection::parse(b, n32).map_err(Error::NotExact)?;
    let mut tags = Vec::with_capacity(n);
    let mut w: [Vec<u32>; 8] = Default::default();
    let mut scal = Vec::new();
    let mut holes = Vec::new();
    for i in 0..n {
        if is_hole(&b[i * XROW..i * XROW + XROW]) {
            if sec.cold(i as u32).is_some() {
                return Err(Error::NotExact(format!(
                    "expr {i}: a hole with cold fields"
                )));
            }
            put_var(&mut holes, i as u64);
            tags.push(0xff);
            continue;
        }
        let view = sec
            .view(i as u32)
            .ok_or_else(|| Error::NotExact(format!("expr {i}")))?;
        let me = i as u32;
        let [selfr, name, level, list, strs, nat, mdata, fvar] = &mut w;
        let mut s = |e: ExprId| selfr.push(me.wrapping_sub(e.0));
        match view {
            ExprView::BVar(k) => {
                tags.push(0);
                put_var(&mut scal, u64::from(k));
            }
            ExprView::FVar(f) => {
                tags.push(1);
                fvar.push(f.0);
            }
            ExprView::MVar(m) => {
                tags.push(2);
                name.push(m.0);
            }
            ExprView::Sort(l) => {
                tags.push(3);
                level.push(l.0);
            }
            ExprView::Const(c, ls) => {
                tags.push(4);
                name.push(c.0);
                list.push(ls.0);
            }
            ExprView::App(f, a) => {
                tags.push(5);
                s(f);
                s(a);
            }
            ExprView::Lam(x, t, body, bi) => {
                tags.push(6 | (bi as u8) << 4);
                name.push(x.0);
                s(t);
                s(body);
            }
            ExprView::Pi(x, t, body, bi) => {
                tags.push(7 | (bi as u8) << 4);
                name.push(x.0);
                s(t);
                s(body);
            }
            ExprView::Let(x, t, v, body, nondep) => {
                tags.push(8 | u8::from(nondep) << 4);
                name.push(x.0);
                s(t);
                s(v);
                s(body);
            }
            ExprView::NatSmall(v) => {
                tags.push(9);
                put_var(&mut scal, v);
            }
            ExprView::NatBig(k) => {
                tags.push(10);
                nat.push(k.0);
            }
            ExprView::Str(k) => {
                tags.push(11);
                strs.push(k.0);
            }
            ExprView::MData(m, e) => {
                tags.push(12);
                mdata.push(m.0);
                s(e);
            }
            ExprView::Proj(st, k, e) => {
                tags.push(13);
                name.push(st.0);
                put_var(&mut scal, u64::from(k));
                s(e);
            }
        }
    }
    let mut out = vec![tags];
    for v in &w {
        out.push(put_planes(v));
    }
    out.push(scal);
    out.push(holes);
    Ok(out)
}

/// `rows + 1` u32 offsets, then the data (an offset counts `unit` bytes: 1, or 4 for a list's
/// u32 ids): the lengths and the data.
fn encode_offsets(b: &[u8], rows: u64, unit: usize, what: &str) -> Result<Vec<Vec<u8>>> {
    let n = usize::try_from(rows).map_err(|_| corrupt(format!("{what}: rows")))?;
    let off_len = n
        .checked_add(1)
        .and_then(|k| k.checked_mul(4))
        .filter(|&l| l <= b.len())
        .ok_or_else(|| Error::NotExact(format!("{what}: offsets past the section")))?;
    let mut lens = Vec::with_capacity(n);
    if u32_at(b, 0) != 0 {
        return Err(Error::NotExact(format!("{what}: offsets starting past 0")));
    }
    for i in 0..n {
        let (a, z) = (u32_at(b, 4 * i), u32_at(b, 4 * i + 4));
        if z < a {
            return Err(Error::NotExact(format!("{what}: offsets going back")));
        }
        put_var(&mut lens, u64::from(z - a));
    }
    if (u32_at(b, 4 * n) as usize).checked_mul(unit) != Some(b.len() - off_len) {
        return Err(Error::NotExact(format!("{what}: data not its offsets'")));
    }
    Ok(vec![lens, b[off_len..].to_vec()])
}

const VALUE_ROW: usize = 12;

/// Each value row's reference count and scalar length, from a raw value table.
fn value_counts(b: &[u8], rows: u64, refs: u64, scalars: u64) -> Result<Vec<(u32, u32)>> {
    let n = usize::try_from(rows).map_err(|_| corrupt("values: rows"))?;
    if n.checked_mul(VALUE_ROW) != Some(b.len()) {
        return Err(Error::NotExact("values: rows".into()));
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let r = &b[i * VALUE_ROW..i * VALUE_ROW + VALUE_ROW];
        if r[2] != 0 || r[3] != 0 {
            return Err(Error::NotExact(format!("value {i}: padding")));
        }
        let (ra, sa) = (u32_at(r, 4), u32_at(r, 8));
        let (rz, sz) = if i + 1 < n {
            let s = &b[(i + 1) * VALUE_ROW..];
            (u64::from(u32_at(s, 4)), u64::from(u32_at(s, 8)))
        } else {
            (refs, scalars)
        };
        // (the last row's end is its section's, which spec 017 FR71 keeps to 32 bits)
        let len = |z: u64, a: u32| z.checked_sub(a.into()).and_then(|l| u32::try_from(l).ok());
        let (Some(r), Some(s)) = (len(rz, ra), len(sz, sa)) else {
            return Err(Error::NotExact(format!("value {i}: ranges")));
        };
        if i == 0 && (ra != 0 || sa != 0) {
            return Err(Error::NotExact(format!("value {i}: ranges")));
        }
        out.push((r, s));
    }
    Ok(out)
}

fn encode_values(b: &[u8], counts: &[(u32, u32)]) -> Vec<Vec<u8>> {
    let n = counts.len();
    let (mut kinds, mut tags, mut nrefs, mut nscal) = (
        Vec::with_capacity(n),
        Vec::with_capacity(n),
        Vec::new(),
        Vec::new(),
    );
    for (i, &(r, s)) in counts.iter().enumerate() {
        kinds.push(b[i * VALUE_ROW]);
        tags.push(b[i * VALUE_ROW + 1]);
        put_var(&mut nrefs, u64::from(r));
        put_var(&mut nscal, u64::from(s));
    }
    vec![kinds, tags, nrefs, nscal]
}

/// The value references' streams' indexes.
const R_SPACE: usize = 0;
const R_VALUE: usize = 1;
const R_NAME: usize = 2;
const R_EXPR: usize = 3;
const R_OTHER: usize = 4;
const R_SMALL: usize = 5;
const R_WIDE: usize = 6;

fn encode_value_refs(b: &[u8], rows: u64, counts: &[(u32, u32)]) -> Result<Vec<Vec<u8>>> {
    let n = usize::try_from(rows).map_err(|_| corrupt("value references: rows"))?;
    if n.checked_mul(4)
        .is_none_or(|w| w > b.len() || (b.len() - w) % 8 != 0)
    {
        return Err(Error::NotExact("value references: words".into()));
    }
    let mut space = Vec::with_capacity(n);
    let (mut val, mut name, mut expr, mut other) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut small = Vec::new();
    let mut j = 0usize;
    for (owner, &(c, _)) in counts.iter().enumerate() {
        for _ in 0..c {
            if j >= n {
                return Err(Error::NotExact(
                    "value references: fewer than the rows count".into(),
                ));
            }
            let w = u32_at(b, 4 * j);
            j += 1;
            let (sp, v) = ((w >> ref32::PAYLOAD_BITS) as u8, w & ref32::MAX_INDEX);
            space.push(sp);
            match sp {
                0 => put_var(&mut small, u64::from(v)),
                1 => val.push((owner as u32).wrapping_sub(v)),
                2 => name.push(v),
                4 => expr.push(v),
                _ => other.push(v),
            }
        }
    }
    if j != n {
        return Err(Error::NotExact(
            "value references: more than the rows count".into(),
        ));
    }
    Ok(vec![
        space,
        put_planes(&val),
        put_planes(&name),
        put_planes(&expr),
        put_planes(&other),
        small,
        b[4 * n..].to_vec(),
    ])
}

const CONST_ROW: usize = 32;

fn encode_consts(b: &[u8], rows: u64) -> Result<Vec<Vec<u8>>> {
    let n = usize::try_from(rows).map_err(|_| corrupt("consts: rows"))?;
    if n.checked_mul(CONST_ROW) != Some(b.len()) {
        return Err(Error::NotExact("consts: rows".into()));
    }
    let mut cols: [Vec<u32>; 6] = Default::default();
    let (mut module, mut pad) = (Vec::new(), Vec::new());
    let mut last = 0u32;
    for i in 0..n {
        let r = &b[i * CONST_ROW..i * CONST_ROW + CONST_ROW];
        for (c, o) in [(0, 0), (1, 4), (2, 8), (3, 12), (4, 16), (5, 20)] {
            cols[c].push(u32_at(r, o));
        }
        let m = u32_at(r, 24);
        put_var(&mut module, u64::from(m.wrapping_sub(last)));
        last = m;
        pad.push(u32_at(r, 28));
    }
    let mut out: Vec<Vec<u8>> = cols.iter().map(|c| put_planes(c)).collect();
    out.push(module);
    out.push(put_planes(&pad));
    Ok(out)
}

// ---- The derived pass --------------------------------------------------------------------

/// The hashes and nodes the derived pass has computed so far (children first).
#[derive(Default)]
struct Derived {
    strs: Vec<u64>,
    nats: Vec<u64>,
    names: Vec<NameNode>,
    levels: Vec<(u64, u8)>,
    lists: Vec<(u64, u8)>,
    syntaxes: Vec<u64>,
    mdatas: Vec<u64>,
}

/// The derived pass's environment for expression `i`: the side tables' hashes, and the
/// expression rows written before it, read back by value (no second copy of the nodes).
struct ExprEnv<'a> {
    d: &'a Derived,
    rows: &'a [u8],
    /// What a hole reads as: no live row refers to one (a reference to one fails the id check).
    hole: ExprNode,
}

impl NodeEnv for ExprEnv<'_> {
    #[inline]
    fn e(&self, e: ExprId) -> ExprNode {
        let o = e.0 as usize * XROW;
        ExprNode::from_le_bytes(self.rows[o..o + XROW].try_into().expect("16 bytes"))
            .unwrap_or(self.hole)
    }
    fn level_info(&self, l: LevelId) -> (u64, u8) {
        self.d.levels[l.0 as usize]
    }
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.d.lists[ls.0 as usize]
    }
}

impl ExprEnv<'_> {
    /// The row of expression `v` (read back from its row and its cold fields): its cached data
    /// computed from its children's rows, built before it.
    fn build_row(&self, v: ExprView) -> [u8; XROW] {
        ExprNode::build(v, self).0.to_le_bytes()
    }
}

struct ExprEnvV2<'a> {
    d: &'a Derived,
    rows: &'a [u8],
    /// What a hole reads as: no live row refers to one (a reference to one fails the id check).
    hole: ExprNode,
}

impl NodeEnv for ExprEnvV2<'_> {
    #[inline]
    fn e(&self, e: ExprId) -> ExprNode {
        use slean_term::rows_v2::RowEnv;
        slean_term::rows_v2::node_of_row(&self.row(e)).unwrap_or(self.hole)
    }
    fn level_info(&self, l: LevelId) -> (u64, u8) {
        self.d.levels[l.0 as usize]
    }
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.d.lists[ls.0 as usize]
    }
}

impl slean_term::rows_v2::RowEnv for ExprEnvV2<'_> {
    #[inline]
    fn row(&self, e: ExprId) -> [u8; ROW] {
        let o = e.0 as usize * ROW;
        self.rows[o..o + ROW].try_into().expect("24 bytes")
    }
    fn name_hash(&self, n: NameId) -> u64 {
        self.d.names[n.0 as usize].hash()
    }
    fn level_hash(&self, l: LevelId) -> u64 {
        self.d.levels[l.0 as usize].0
    }
    fn levels_hash(&self, ls: LevelsId) -> u64 {
        self.d.lists[ls.0 as usize].0
    }
    fn str_hash(&self, s: StrId) -> u64 {
        self.d.strs[s.0 as usize]
    }
    fn nat_hash(&self, n: NatId) -> u64 {
        self.d.nats[n.0 as usize]
    }
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.d.mdatas[m.0 as usize]
    }
}

impl ExprEnvV2<'_> {
    /// The row of the expression whose view `v` (read back from its row) gives: its cached data
    /// computed from its children's rows, built before it.
    fn build_row(&self, v: ExprView) -> [u8; ROW] {
        let (node, _) = ExprNode::build(v, self);
        slean_term::rows_v2::build_row(v, &node, self)
    }
}

impl ContentHashes for Derived {
    fn name_hash(&self, n: NameId) -> u64 {
        self.names[n.0 as usize].hash()
    }
    fn str_hash(&self, s: StrId) -> u64 {
        self.strs[s.0 as usize]
    }
    fn nat_hash(&self, n: NatId) -> u64 {
        self.nats[n.0 as usize]
    }
    fn syntax_hash(&self, s: SyntaxId) -> u64 {
        self.syntaxes[s.0 as usize]
    }
}

fn check(id: u32, len: usize, what: &str, at: usize) -> Result<()> {
    if (id as usize) < len {
        Ok(())
    } else {
        Err(corrupt(format!(
            "{what} {at}: a reference to row {id} of {len}"
        )))
    }
}

fn check_expr_refs(v: &ExprView, i: usize, counts: [usize; 6]) -> Result<()> {
    let [names, levels, lists, strs, nats, mdatas] = counts;
    let e = |x: ExprId| {
        if (x.0 as usize) < i {
            Ok(())
        } else {
            Err(corrupt(format!("expr {i}: a child {} not before it", x.0)))
        }
    };
    let n = |x: NameId| check(x.0, names, "expr", i);
    match *v {
        ExprView::BVar(_) | ExprView::NatSmall(_) => Ok(()),
        // A pack's free variables are their `FVarId` names.
        ExprView::FVar(f) => n(NameId(f.0)),
        ExprView::MVar(m) => n(m),
        ExprView::Sort(l) => check(l.0, levels, "expr", i),
        ExprView::Const(c, ls) => {
            n(c)?;
            check(ls.0, lists, "expr", i)
        }
        ExprView::App(f, a) => {
            e(f)?;
            e(a)
        }
        ExprView::Lam(x, t, b, _) | ExprView::Pi(x, t, b, _) => {
            n(x)?;
            e(t)?;
            e(b)
        }
        ExprView::Let(x, t, v, b, _) => {
            n(x)?;
            e(t)?;
            e(v)?;
            e(b)
        }
        ExprView::NatBig(k) => check(k.0, nats, "expr", i),
        ExprView::Str(k) => check(k.0, strs, "expr", i),
        ExprView::MData(m, x) => {
            check(m.0, mdatas, "expr", i)?;
            e(x)
        }
        ExprView::Proj(s, _, x) => {
            n(s)?;
            e(x)
        }
    }
}

fn level_flags(l: &LevelNode) -> u8 {
    (if l.has_param() { LEVEL_HAS_PARAM } else { 0 })
        | (if l.has_mvar() { LEVEL_HAS_MVAR } else { 0 })
}

/// A hole's row in the raw tables.
const HOLE: [u8; 24] = [0; 24];

// ---- Encode and decode -------------------------------------------------------------------

/// The compact encoding of the raw pack `raw` at zstd `level` ([`RELEASE_LEVEL`] for releases),
/// checked to decode back to `raw` byte for byte.
pub fn encode(raw: &Pack, level: i32) -> Result<Vec<u8>> {
    let entry = |k: SectionKind| raw.sections.iter().find(|s| s.kind == k);
    let bytes = raw.bytes();
    let value_counts = match (
        entry(SectionKind::Value),
        entry(SectionKind::ValueRefs),
        entry(SectionKind::ValueScalars),
    ) {
        (Some(v), Some(r), Some(s)) => Some(value_counts(
            &bytes[v.range.clone()],
            v.rows,
            r.rows,
            s.range.len() as u64,
        )?),
        _ => None,
    };
    let streams: Vec<Result<Vec<Vec<u8>>>> = raw
        .sections
        .iter()
        .map(|s| {
            let b = &bytes[s.range.clone()];
            use SectionKind as K;
            let streams = match s.kind {
                K::Name => encode_names(b, s.rows)?,
                K::Level => encode_levels(b, s.rows)?,
                K::Expr => encode_exprs(b, s.rows)?,
                K::Str => encode_offsets(b, s.rows, 1, "strings")?,
                K::Levels => encode_offsets(b, s.rows, 1, "level lists")?,
                K::Nat => encode_offsets(b, s.rows, 1, "naturals")?,
                K::MData => encode_offsets(b, s.rows, 1, "metadata")?,
                K::Syntax => encode_offsets(b, s.rows, 1, "syntax")?,
                K::List => encode_offsets(b, s.rows, 4, "lists")?,
                K::Value => encode_values(
                    b,
                    value_counts
                        .as_deref()
                        .ok_or_else(|| Error::NotExact("values without their references".into()))?,
                ),
                K::ValueRefs => encode_value_refs(
                    b,
                    s.rows,
                    value_counts
                        .as_deref()
                        .ok_or_else(|| Error::NotExact("references without their values".into()))?,
                )?,
                K::Const => encode_consts(b, s.rows)?,
                K::Index => {
                    let of = |k: K| entry(k).map_or(&[][..], |e| &bytes[e.range.clone()]);
                    let want = crate::index::index_bytes(of(K::Name), of(K::Module), of(K::Const))?;
                    if want != b {
                        return Err(Error::NotExact("an index that is not its rows'".into()));
                    }
                    Vec::new()
                }
                K::IrIndex => {
                    if crate::index::ir_index_of(raw)? != b {
                        return Err(Error::NotExact("an IR index that is not its parts'".into()));
                    }
                    Vec::new()
                }
                _ => vec![b.to_vec()],
            };
            debug_assert_eq!(streams.len(), stream_count(s.kind));
            Ok(streams)
        })
        .collect();
    let streams: Vec<Vec<Vec<u8>>> = streams.into_iter().collect::<Result<_>>()?;
    let encoded = pack_sections(&streams, level)?;
    drop(streams);
    let placed: Vec<Placed<'_>> = raw
        .sections
        .iter()
        .zip(&encoded)
        .map(|(s, e)| Placed {
            kind: s.kind,
            level: s.level,
            codec: Codec::Compact,
            rows: s.rows,
            logical: s.range.len() as u64,
            id: s.id,
            bytes: e,
        })
        .collect();
    let out = write::container(
        raw.profile,
        Codec::Compact,
        &raw.toolchain,
        &raw.content_id,
        &placed,
    );
    // Exactness: what decode gives back must be the pack itself.
    let back = decode(&out)?;
    if back != bytes {
        let at = back
            .iter()
            .zip(bytes)
            .position(|(a, b)| a != b)
            .unwrap_or(back.len().min(bytes.len()));
        return Err(Error::NotExact(format!(
            "the decoded pack differs at byte {at}"
        )));
    }
    Ok(out)
}

/// Whether `b` is a pack in the compact encoding.
pub fn is_compact(b: &[u8]) -> bool {
    crate::raw::is_pack(b) && b.len() > 13 && b[13] == Codec::Compact as u8
}

// ---- Decoding, straight into the raw pack ------------------------------------------------

/// The largest raw pack [`decode`] writes: a compact pack claiming more is refused before
/// anything is allocated for it.
pub const MAX_RAW: u64 = 1 << 36;

/// A section's bytes in the raw pack being written, filled in order.
struct Out<'a> {
    b: &'a mut [u8],
    at: usize,
    what: &'static str,
}

impl<'a> Out<'a> {
    fn new(b: &'a mut [u8], what: &'static str) -> Out<'a> {
        Out { b, at: 0, what }
    }

    #[inline]
    fn put(&mut self, x: &[u8]) -> Result<()> {
        let end = self.at + x.len();
        let what = self.what;
        self.b
            .get_mut(self.at..end)
            .ok_or_else(|| corrupt(format!("{what}: rows past the section's length")))?
            .copy_from_slice(x);
        self.at = end;
        Ok(())
    }

    /// [`Out::put`] for a row of a size known at compile time: a few stores, no call.
    #[inline(always)]
    fn row<const N: usize>(&mut self, x: [u8; N]) -> Result<()> {
        let end = self.at + N;
        let Some(dst) = self.b.get_mut(self.at..end) else {
            return Err(corrupt(format!(
                "{}: rows past the section's length",
                self.what
            )));
        };
        dst.copy_from_slice(&x);
        self.at = end;
        Ok(())
    }

    fn done(self) -> Result<()> {
        if self.at == self.b.len() {
            Ok(())
        } else {
            Err(corrupt(format!(
                "{}: rows short of the section's length",
                self.what
            )))
        }
    }
}

/// [`encode_exprs`]'s streams, read a row at a time.
struct ExprCursor<'s> {
    tags: &'s [u8],
    selfr: Planes<'s>,
    name: Planes<'s>,
    level: Planes<'s>,
    list: Planes<'s>,
    strs: Planes<'s>,
    nat: Planes<'s>,
    mdata: Planes<'s>,
    fvar: Planes<'s>,
    scal: Reader<'s>,
    holes: Reader<'s>,
    next_hole: u64,
}

/// The expression streams, their byte planes read out into words once (each plane's bytes freed
/// then: an unpack's peak holds each once), for chunks of rows to read on their own
/// ([`ExprStreams::chunks`]).
struct ExprStreams<'s> {
    tags: &'s [u8],
    /// Children, names, levels, level lists, strings, naturals, metadata, free variables.
    planes: [Vec<u32>; 8],
    scal: &'s [u8],
    holes: &'s [u8],
}

/// What each plane of [`ExprStreams`] holds, for its errors.
const EXPR_PLANES: [&str; 8] = [
    "expr children",
    "expr names",
    "expr levels",
    "expr level lists",
    "expr strings",
    "expr naturals",
    "expr metadata",
    "expr free variables",
];

/// Where a chunk of rows starts in the expression streams: its first row, the words it starts at
/// in each plane, the scalars (varints) and holes before it.
#[derive(Clone, Copy, Default)]
struct ExprChunk {
    row: usize,
    words: [usize; 8],
    scalars: usize,
    holes: usize,
}

/// The words of each plane, the scalars and the holes a row of tag `t` takes ([`ExprCursor::next`]
/// reads them); nothing for a tag it refuses.
fn expr_takes(t: u8) -> ([u8; 8], u8, u8) {
    if t == 0xff {
        return ([0; 8], 0, 1);
    }
    let (c, n, l, ls, st, na, md, fv) = (0, 1, 2, 3, 4, 5, 6, 7);
    let mut w = [0u8; 8];
    let mut scal = 0;
    match t & 0x0f {
        0 | 9 => scal = 1,
        1 => w[fv] = 1,
        2 => w[n] = 1,
        3 => w[l] = 1,
        4 => {
            w[n] = 1;
            w[ls] = 1;
        }
        5 => w[c] = 2,
        6 | 7 => {
            w[n] = 1;
            w[c] = 2;
        }
        8 => {
            w[n] = 1;
            w[c] = 3;
        }
        10 => w[na] = 1,
        11 => w[st] = 1,
        12 => {
            w[md] = 1;
            w[c] = 1;
        }
        13 => {
            w[n] = 1;
            w[c] = 1;
            scal = 1;
        }
        _ => {}
    }
    (w, scal, 0)
}

/// The byte offset of each varint of `b` whose index `at` names (ascending; the varints before it
/// counted by their last bytes, on many threads); the length of `b` for an index past its last.
fn varint_offsets(b: &[u8], at: &[usize], what: &str) -> Result<Vec<usize>> {
    const BLOCK: usize = 1 << 20;
    let blocks: Vec<&[u8]> = b.chunks(BLOCK).collect();
    let ends = slean_base::concurrency::par_map(blocks.len(), |k| {
        blocks[k].iter().filter(|&&c| c & 0x80 == 0).count()
    });
    // `before[k]`: the varints ended before block `k`.
    let mut before = Vec::with_capacity(blocks.len() + 1);
    let mut total = 0usize;
    for e in &ends {
        before.push(total);
        total += e;
    }
    before.push(total);
    at.iter()
        .map(|&k| {
            if k == 0 {
                return Ok(0);
            }
            if k > total {
                return Err(corrupt(format!("{what} stream cut short")));
            }
            // The block holding the `k`th varint's last byte, then that byte.
            let blk = before.partition_point(|&e| e < k) - 1;
            let mut seen = before[blk];
            for (j, &c) in blocks[blk].iter().enumerate() {
                if c & 0x80 == 0 {
                    seen += 1;
                    if seen == k {
                        return Ok(blk * BLOCK + j + 1);
                    }
                }
            }
            Err(corrupt(format!("{what} stream cut short")))
        })
        .collect()
}

impl<'s> ExprStreams<'s> {
    fn new(s: &'s mut [Vec<u8>], rows: u64) -> Result<ExprStreams<'s>> {
        let n = usize::try_from(rows).map_err(|_| corrupt("exprs: rows past memory"))?;
        let [
            tags,
            selfr,
            name,
            level,
            list,
            strs,
            nat,
            mdata,
            fvar,
            scal,
            holes,
        ] = s
        else {
            return Err(corrupt("exprs: streams"));
        };
        if tags.len() != n {
            return Err(corrupt("exprs: tags"));
        }
        let bytes = [selfr, name, level, list, strs, nat, mdata, fvar];
        let words =
            slean_base::concurrency::par_map(8, |k| plane_words(&bytes[k][..], EXPR_PLANES[k]));
        let mut planes: [Vec<u32>; 8] = Default::default();
        for (k, w) in words.into_iter().enumerate() {
            planes[k] = w?;
        }
        for b in bytes {
            *b = Vec::new();
        }
        Ok(ExprStreams {
            tags: &tags[..],
            planes,
            scal: &scal[..],
            holes: &holes[..],
        })
    }

    /// The rows cut into chunks of `size`, each placed in every stream (from the tags of the rows
    /// before it), then a last entry for the streams' ends; with the scalars' and holes' byte
    /// offsets of each.
    fn chunks(&self, size: usize) -> Result<(Vec<ExprChunk>, Vec<usize>, Vec<usize>)> {
        let n = self.tags.len();
        let parts: Vec<&[u8]> = self.tags.chunks(size).collect();
        let takes = slean_base::concurrency::par_map(parts.len(), |c| {
            let mut t = ExprChunk::default();
            for &tag in parts[c] {
                let (w, scal, hole) = expr_takes(tag);
                for k in 0..8 {
                    t.words[k] += w[k] as usize;
                }
                t.scalars += scal as usize;
                t.holes += hole as usize;
            }
            t
        });
        let mut chunks = Vec::with_capacity(parts.len() + 1);
        let mut at = ExprChunk::default();
        for (c, t) in takes.iter().enumerate() {
            at.row = c * size;
            chunks.push(at);
            for k in 0..8 {
                at.words[k] += t.words[k];
            }
            at.scalars += t.scalars;
            at.holes += t.holes;
        }
        at.row = n;
        chunks.push(at);
        for (k, w) in self.planes.iter().enumerate() {
            if at.words[k] != w.len() {
                return Err(corrupt(format!(
                    "{} stream: not the words its rows take",
                    EXPR_PLANES[k]
                )));
            }
        }
        let scal_at: Vec<usize> = chunks.iter().map(|c| c.scalars).collect();
        let holes_at: Vec<usize> = chunks.iter().map(|c| c.holes).collect();
        let scal_at = varint_offsets(self.scal, &scal_at, "expr scalars")?;
        let holes_at = varint_offsets(self.holes, &holes_at, "expr holes")?;
        if *scal_at.last().expect("an end") != self.scal.len() {
            return Err(corrupt("expr scalars stream: bytes left over"));
        }
        Ok((chunks, scal_at, holes_at))
    }

    /// A cursor at `chunk`, the scalars at byte `scal_at` and the holes at byte `holes_at` (the next
    /// hole read from there).
    fn cursor(&self, chunk: &ExprChunk, scal_at: usize, holes_at: usize) -> Result<ExprCursor<'_>> {
        let mut holes = Reader {
            b: self.holes,
            pos: holes_at,
            what: "expr holes",
        };
        let next_hole = if holes_at < self.holes.len() {
            holes.var()?
        } else {
            u64::MAX
        };
        let p = |k: usize| Planes::at(&self.planes[k], chunk.words[k], EXPR_PLANES[k]);
        Ok(ExprCursor {
            tags: self.tags,
            selfr: p(0),
            name: p(1),
            level: p(2),
            list: p(3),
            strs: p(4),
            nat: p(5),
            mdata: p(6),
            fvar: p(7),
            scal: Reader {
                b: self.scal,
                pos: scal_at,
                what: "expr scalars",
            },
            holes,
            next_hole,
        })
    }
}

impl<'s> ExprCursor<'s> {
    /// Row `i`'s view (rows are read in order), or `None` for a hole.
    #[inline]
    fn next(&mut self, i: usize) -> Result<Option<ExprView>> {
        let me = i as u32;
        let t = self.tags[i];
        if t == 0xff {
            if self.next_hole != i as u64 {
                return Err(corrupt(format!("expr {i}: a hole not listed")));
            }
            self.next_hole = if self.holes.pos < self.holes.b.len() {
                self.holes.var()?
            } else {
                u64::MAX
            };
            return Ok(None);
        }
        let hi = t >> 4;
        if (hi != 0 && !matches!(t & 0x0f, 6..=8)) || hi > 3 || (t & 0x0f == 8 && hi > 1) {
            return Err(corrupt(format!("expr {i}: tag bits {t:#x}")));
        }
        let selfr = &mut self.selfr;
        let mut kid = || selfr.next().map(|d| ExprId(me.wrapping_sub(d)));
        Ok(Some(match t & 0x0f {
            0 => ExprView::BVar(self.scal.var32()?),
            1 => ExprView::FVar(FVarId(self.fvar.next()?)),
            2 => ExprView::MVar(NameId(self.name.next()?)),
            3 => ExprView::Sort(LevelId(self.level.next()?)),
            4 => ExprView::Const(NameId(self.name.next()?), LevelsId(self.list.next()?)),
            5 => {
                let f = kid()?;
                ExprView::App(f, kid()?)
            }
            6 | 7 => {
                let x = NameId(self.name.next()?);
                let ty = kid()?;
                let body = kid()?;
                let bi = BinderInfo::from_bits(hi);
                if t & 0x0f == 6 {
                    ExprView::Lam(x, ty, body, bi)
                } else {
                    ExprView::Pi(x, ty, body, bi)
                }
            }
            8 => {
                let x = NameId(self.name.next()?);
                let (ty, v) = (kid()?, kid()?);
                ExprView::Let(x, ty, v, kid()?, hi != 0)
            }
            9 => ExprView::NatSmall(self.scal.var()?),
            10 => ExprView::NatBig(NatId(self.nat.next()?)),
            11 => ExprView::Str(StrId(self.strs.next()?)),
            12 => {
                let m = MDataId(self.mdata.next()?);
                ExprView::MData(m, kid()?)
            }
            13 => {
                let st = NameId(self.name.next()?);
                let k = self.scal.var32()?;
                ExprView::Proj(st, k, kid()?)
            }
            k => return Err(corrupt(format!("expr {i}: tag {k}"))),
        }))
    }

    /// Whether the cursor stopped where `end` (the next chunk, or the streams' ends) starts, its
    /// next hole the one there.
    fn ends_at(&self, end: &ExprChunk, scal_at: usize, next_hole: u64) -> Result<()> {
        let planes = [
            &self.selfr,
            &self.name,
            &self.level,
            &self.list,
            &self.strs,
            &self.nat,
            &self.mdata,
            &self.fvar,
        ];
        for (k, p) in planes.iter().enumerate() {
            if p.next != end.words[k] {
                return Err(corrupt(format!("{} stream: words left over", p.what)));
            }
        }
        if self.scal.pos != scal_at {
            return Err(corrupt("expr scalars stream: bytes left over"));
        }
        if self.next_hole != next_hole {
            return Err(corrupt("exprs: a hole past the table"));
        }
        Ok(())
    }
}

fn decode_offsets(
    s: &[Vec<u8>],
    rows: u64,
    unit: u64,
    what: &'static str,
    out: &mut [u8],
) -> Result<()> {
    let n = usize::try_from(rows).map_err(|_| corrupt(format!("{what}: rows")))?;
    // Every length takes a byte at least.
    if n > s[0].len() {
        return Err(corrupt(format!("{what}: more rows than lengths")));
    }
    let mut o = Out::new(out, what);
    let mut lens = Reader::new(&s[0], what);
    let mut at = 0u64;
    o.row(0u32.to_le_bytes())?;
    for _ in 0..n {
        at = at
            .checked_add(lens.var()?)
            .ok_or_else(|| corrupt(format!("{what}: offsets past 64 bits")))?;
        let a = u32::try_from(at).map_err(|_| corrupt(format!("{what}: offsets past 32 bits")))?;
        o.row(a.to_le_bytes())?;
    }
    lens.done()?;
    if at.checked_mul(unit) != Some(s[1].len() as u64) {
        return Err(corrupt(format!("{what}: lengths are not the data's")));
    }
    o.put(&s[1])?;
    o.done()
}

/// The value table, and each row's reference count, the references' and the scalars' totals.
fn decode_values(s: &[Vec<u8>], rows: u64, out: &mut [u8]) -> Result<(Vec<u32>, u64, u64)> {
    let n = usize::try_from(rows).map_err(|_| corrupt("values: rows"))?;
    if s[0].len() != n || s[1].len() != n {
        return Err(corrupt("values: kinds or tags"));
    }
    let (mut nrefs, mut nscal) = (
        Reader::new(&s[2], "value counts"),
        Reader::new(&s[3], "value scalar lengths"),
    );
    let mut o = Out::new(out, "values");
    let mut counts = Vec::with_capacity(n);
    let (mut ra, mut sa) = (0u64, 0u64);
    for i in 0..n {
        let (r, sc) = (nrefs.var32()?, nscal.var32()?);
        let (a, b) = (
            u32::try_from(ra).map_err(|_| corrupt("values: references past 32 bits"))?,
            u32::try_from(sa).map_err(|_| corrupt("values: scalars past 32 bits"))?,
        );
        let mut row = [0u8; VALUE_ROW];
        row[0] = s[0][i];
        row[1] = s[1][i];
        row[4..8].copy_from_slice(&a.to_le_bytes());
        row[8..12].copy_from_slice(&b.to_le_bytes());
        o.row(row)?;
        counts.push(r);
        ra += u64::from(r);
        sa += u64::from(sc);
    }
    nrefs.done()?;
    nscal.done()?;
    o.done()?;
    Ok((counts, ra, sa))
}

fn decode_value_refs(s: &[Vec<u8>], rows: u64, counts: &[u32], out: &mut [u8]) -> Result<()> {
    let n = usize::try_from(rows).map_err(|_| corrupt("value references: rows"))?;
    if s[R_SPACE].len() != n {
        return Err(corrupt("value references: spaces"));
    }
    let mut val = Planes::new(&s[R_VALUE], "value references")?;
    let mut name = Planes::new(&s[R_NAME], "value names")?;
    let mut expr = Planes::new(&s[R_EXPR], "value expressions")?;
    let mut other = Planes::new(&s[R_OTHER], "value other references")?;
    let mut small = Reader::new(&s[R_SMALL], "value scalars");
    if counts.iter().map(|&c| u64::from(c)).sum::<u64>() != n as u64 {
        return Err(corrupt("value references: not their rows' counts"));
    }
    let mut o = Out::new(out, "value references");
    let mut spaces = s[R_SPACE].iter();
    let mut j = 0usize;
    for (owner, &c) in counts.iter().enumerate() {
        for _ in 0..c {
            // The counts sum to the spaces' length (checked above).
            let sp = *spaces.next().expect("a space per reference");
            j += 1;
            let v = match sp {
                0 => u32::try_from(small.var()?)
                    .ok()
                    .filter(|&x| x <= ref32::MAX_INDEX)
                    .ok_or_else(|| corrupt("value references: a scalar too big"))?,
                1 => (owner as u32).wrapping_sub(val.next()?) & ref32::MAX_INDEX,
                2 => name.next()?,
                4 => expr.next()?,
                3 | 5..=7 => other.next()?,
                _ => return Err(corrupt("value references: a space past 3 bits")),
            };
            if v > ref32::MAX_INDEX {
                return Err(corrupt("value references: an index past 29 bits"));
            }
            o.row(((u32::from(sp) << ref32::PAYLOAD_BITS) | v).to_le_bytes())?;
        }
    }
    if j != n {
        return Err(corrupt("value references: fewer than their spaces"));
    }
    for p in [&val, &name, &expr, &other] {
        p.done()?;
    }
    small.done()?;
    if s[R_WIDE].len() % 8 != 0 {
        return Err(corrupt("value references: wide scalars"));
    }
    o.put(&s[R_WIDE])?;
    o.done()
}

fn decode_consts(s: &[Vec<u8>], rows: u64, out: &mut [u8]) -> Result<()> {
    let n = usize::try_from(rows).map_err(|_| corrupt("consts: rows"))?;
    if s[0].len() / 4 != n {
        return Err(corrupt("consts: rows are not the names'"));
    }
    let mut cols = Vec::with_capacity(6);
    for (c, what) in s[..6].iter().zip([
        "const names",
        "const kinds",
        "const level parameters",
        "const types",
        "const values",
        "const extras",
    ]) {
        cols.push(Planes::new(c, what)?);
    }
    let mut module = Reader::new(&s[6], "const modules");
    let mut pad = Planes::new(&s[7], "const padding")?;
    let mut o = Out::new(out, "consts");
    let mut last = 0u32;
    for _ in 0..n {
        let mut row = [0u8; CONST_ROW];
        for (k, c) in cols.iter_mut().enumerate() {
            row[4 * k..4 * k + 4].copy_from_slice(&c.next()?.to_le_bytes());
        }
        last = last.wrapping_add(module.var32()?);
        row[24..28].copy_from_slice(&last.to_le_bytes());
        row[28..32].copy_from_slice(&pad.next()?.to_le_bytes());
        o.row(row)?;
    }
    for c in &cols {
        c.done()?;
    }
    module.done()?;
    pad.done()?;
    o.done()
}

/// The side tables the derived pass hashes, read through [`TermTables`]' checked readers.
struct Side {
    strs: Vec<u64>,
    nats: Vec<u64>,
    lists: Vec<Vec<LevelId>>,
    syntaxes: Vec<slean_term::SyntaxNode>,
    mdatas: Vec<slean_term::KVMap>,
}

impl Side {
    fn read(t: &TermTables<'_>) -> Result<Side> {
        let [n_strs, n_lists, n_nats, n_mdatas, n_syntaxes] = t.side_counts();
        let mut s = Side {
            strs: Vec::with_capacity(n_strs as usize),
            nats: Vec::with_capacity(n_nats as usize),
            lists: Vec::with_capacity(n_lists as usize),
            syntaxes: Vec::with_capacity(n_syntaxes as usize),
            mdatas: Vec::with_capacity(n_mdatas as usize),
        };
        for i in 0..n_strs {
            s.strs.push(slean_term::hash::lean_string_hash(t.str(i)?));
        }
        for i in 0..n_nats {
            s.nats.push(slean_term::big_nat_hash(&t.nat(i)?));
        }
        for i in 0..n_lists {
            s.lists.push(t.levels(i)?);
        }
        for i in 0..n_syntaxes {
            s.syntaxes.push(t.syntax(i)?);
        }
        for i in 0..n_mdatas {
            s.mdatas.push(t.mdata(i)?);
        }
        Ok(s)
    }
}

/// The raw pack a compact pack `b` encodes, written in place (its header, its directory, each
/// section rebuilt where it goes), its content id checked.
pub fn decode(b: &[u8]) -> Result<Vec<u8>> {
    decode_owned(b.to_vec())
}

/// [`decode`] of compact bytes it owns (no copy of them).
pub fn decode_owned(b: Vec<u8>) -> Result<Vec<u8>> {
    decode_cut(Arc::new(b), Cut::threads(), false, in_memory)
}

/// A decode's raw pack held in the process's memory, its pages touched on every thread.
fn in_memory(len: usize) -> Result<Vec<u8>> {
    let mut out = vec![0u8; len];
    touch_pages(&mut out);
    Ok(out)
}

/// spec 017 FR67: [`decode`] of the compact pack `b` into `file` (new, opened to read and write,
/// named by this process alone, and renamed into place only once the mapping given back is
/// dropped), written through a shared mapping of it; with `slots`, laid out with an empty section
/// of each [`crate::lake_traces::SLOTS`] kind it lacks, last, as
/// [`crate::lake_traces::write_with_slots`] would rewrite it (DEC-10), so that a CDN object
/// installs without a second copy of its raw pack. The raw pack, several times the compact one
/// (Mathlib v4.37.0's 447 MB object: 2.65 GB), is the page cache's to write back and evict, not
/// the process's memory. Decoded into memory, it held 6.35 GB at its peak, past what a 6 GB box
/// gives and near an 8 GB laptop's.
pub fn decode_into_file(
    b: Backing,
    file: &std::fs::File,
    slots: bool,
) -> Result<slean_olean::archive::WritableMap> {
    decode_cut(b, Cut::threads(), slots, |len| {
        slean_olean::archive::set_len_reserved(file, len as u64).map_err(Error::Output)?;
        slean_olean::archive::map_writable(file).map_err(Error::Output)
    })
}

/// How [`derive`] cuts the expression rows for its threads: the rows of each chunk read on its
/// own, and the fewest rows of one depth built on many threads (each thread taking that many at a
/// time). The bytes decoded are the same however they are cut.
#[derive(Clone, Copy)]
struct Cut {
    rows: usize,
    depth: usize,
    /// The rows of each run whose depths a thread takes ([`depths`]).
    depth_run: usize,
}

impl Cut {
    /// The cut every decode uses (Mathlib's package pack: 95 chunks, 140 depths of its 1221 built
    /// on many threads). Its depths are taken in runs of 2^20 rows on 8 threads or more, where
    /// [`depths`]'s rounds (8 for Mathlib, most of them taking most runs again) beat one thread
    /// taking every row in order (1.1 s), and in one run on fewer.
    fn threads() -> Cut {
        let threads = slean_base::concurrency::budget();
        Cut {
            rows: 1 << 20,
            depth: 1 << 14,
            depth_run: if threads >= 8 { 1 << 20 } else { usize::MAX },
        }
    }
}

/// [`decode_owned`] with the expression rows cut by `cut`, into the bytes `alloc` gives for the raw
/// pack's length (zero: every byte of the raw pack is written); with `slots`, an empty section of
/// each [`crate::lake_traces::SLOTS`] kind the pack lacks, last ([`decode_into_file`]).
fn decode_cut<O>(
    b: Backing,
    cut: Cut,
    slots: bool,
    alloc: impl FnOnce(usize) -> Result<O>,
) -> Result<O>
where
    O: AsRef<[u8]> + AsMut<[u8]> + Send + Sync + 'static,
{
    let pack = Pack::open_compact(b)?;
    let mut lens = Vec::with_capacity(pack.sections.len());
    let mut total = 0u64;
    for s in &pack.sections {
        total = total
            .checked_add(s.logical)
            .filter(|&t| t <= MAX_RAW)
            .ok_or_else(|| corrupt("raw sections past the size limit"))?;
        lens.push(s.logical as usize);
    }
    // The slots after the sections, of no bytes: outside the content id (DEC-10).
    let trailing: Vec<SectionKind> = crate::lake_traces::SLOTS
        .iter()
        .copied()
        .filter(|k| slots && !pack.sections.iter().any(|s| s.kind == *k))
        .collect();
    lens.extend(trailing.iter().map(|_| 0));
    let mut streams = unpack_sections(&pack)?;
    let (offsets, len) = write::layout(&lens);
    let entries = |hashes: Option<&[[u8; 32]]>| -> Vec<write::Entry> {
        let slot = |kind| write::Entry {
            kind,
            level: 0,
            codec: Codec::Raw,
            rows: 0,
            logical: 0,
            stored: 0,
            id: write::section_id(&[]),
        };
        pack.sections
            .iter()
            .enumerate()
            .map(|(i, s)| write::Entry {
                kind: s.kind,
                level: s.level,
                codec: Codec::Raw,
                rows: s.rows,
                logical: s.logical,
                stored: s.logical,
                id: hashes.map_or([0; 16], |h| h[i][..16].try_into().expect("16 bytes")),
            })
            .chain(trailing.iter().map(|&k| slot(k)))
            .collect()
    };
    let mut out = alloc(len)?;
    // The head without ids for now: the side tables are read below through a raw reader, which
    // reads the directory's layout and never its ids.
    let h = write::head(
        pack.profile,
        Codec::Raw,
        &pack.toolchain,
        &[0; 32],
        &entries(None),
        &offsets,
    );
    out.as_mut()[..h.len()].copy_from_slice(&h);
    use SectionKind as K;
    let find = |k: K| pack.sections.iter().position(|s| s.kind == k);
    {
        let mut parts = split_sections(out.as_mut(), &offsets, &lens);
        if find(K::ValueRefs).is_some() && find(K::Value).is_none() {
            return Err(corrupt("value references without their values"));
        }
        for (i, s) in pack.sections.iter().enumerate() {
            let Some(o) = parts[i].take() else { continue };
            let st = &streams[i];
            match s.kind {
                // Decoded below.
                K::Name | K::Level | K::Index | K::IrIndex | K::Value | K::ValueRefs => {
                    parts[i] = Some(o)
                }
                // Its rows decoded below; a split section's cold table's count, bits and ranks
                // now, from its tags (the side tables' reader below reads the section's layout).
                // A section of 24-byte rows (a pk2.1 object's) has none.
                K::Expr => {
                    if s.rows.checked_mul(ROW as u64) != Some(s.logical) {
                        write_expr_index(st, s.rows, &mut *o)?;
                    }
                    parts[i] = Some(o)
                }
                K::Str => decode_offsets(st, s.rows, 1, "strings", o)?,
                K::Levels => decode_offsets(st, s.rows, 1, "level lists", o)?,
                K::Nat => decode_offsets(st, s.rows, 1, "naturals", o)?,
                K::MData => decode_offsets(st, s.rows, 1, "metadata", o)?,
                K::Syntax => decode_offsets(st, s.rows, 1, "syntax", o)?,
                K::List => decode_offsets(st, s.rows, 4, "lists", o)?,
                K::Const => decode_consts(st, s.rows, o)?,
                _ => {
                    let mut w = Out::new(o, "a section");
                    w.put(&st[0])?;
                    w.done()?;
                }
            }
            if !matches!(
                s.kind,
                K::Name | K::Level | K::Expr | K::Value | K::ValueRefs
            ) {
                streams[i] = Vec::new();
            }
        }
    }
    let terms = (find(K::Name), find(K::Level), find(K::Expr));
    if terms.0.is_some() != terms.1.is_some() || terms.1.is_some() != terms.2.is_some() {
        return Err(corrupt("a term table without the others"));
    }
    // The side tables through the raw reader (the term tables and the values still zero, of their
    // final sizes).
    let side = match terms {
        (Some(_), Some(_), Some(_)) => {
            let shared = Arc::new(out);
            let side = {
                let tmp = Pack::open(shared.clone())?;
                Side::read(&TermTables::of(&tmp)?)?
            };
            out = Arc::try_unwrap(shared).map_err(|_| corrupt("the pack is still read"))?;
            Some(side)
        }
        _ => None,
    };
    {
        // The value table (its references decoded by owner) on a thread of its own while the
        // term rows are derived: neither reads what the other writes.
        let mut parts = split_sections(out.as_mut(), &offsets, &lens);
        let values = find(K::Value).map(|vi| {
            let ri = find(K::ValueRefs);
            let streams = (
                std::mem::take(&mut streams[vi]),
                ri.map(|ri| std::mem::take(&mut streams[ri])),
            );
            let outs = (
                parts[vi].take().expect("a part"),
                ri.map(|ri| parts[ri].take().expect("a part")),
            );
            (vi, ri, streams, outs)
        });
        let scalars = find(K::ValueScalars).map(|si| pack.sections[si].logical);
        let sections = &pack.sections;
        // spec 010 FR58: on a helper the process's budget lends, else one after the other.
        let (valued, derived) = slean_base::concurrency::join(
            move || -> Result<()> {
                let Some((vi, ri, (vs, rs), (vo, ro))) = values else {
                    return Ok(());
                };
                let ri = ri.ok_or_else(|| corrupt("values without their references"))?;
                let (counts, nrefs, nscal) = decode_values(&vs, sections[vi].rows, vo)?;
                if sections[ri].rows != nrefs {
                    return Err(corrupt("value counts are not the references' rows"));
                }
                if scalars.is_some_and(|l| l != nscal) {
                    return Err(corrupt("value scalar lengths are not the scalars'"));
                }
                let (rs, ro) = (rs.expect("references"), ro.expect("references"));
                decode_value_refs(&rs, nrefs, &counts, ro)
            },
            || match (terms, side) {
                ((Some(ni), Some(li), Some(ei)), Some(side)) => derive(
                    cut,
                    &pack,
                    &mut streams,
                    side,
                    (ni, parts[ni].take().expect("a part")),
                    (li, parts[li].take().expect("a part")),
                    (ei, parts[ei].take().expect("a part")),
                ),
                _ => Ok(()),
            },
        );
        derived.and(valued)?;
    }
    if let Some(xi) = find(K::Index) {
        let of =
            |k: K| find(k).map_or(&[][..], |i| &out.as_ref()[offsets[i]..offsets[i] + lens[i]]);
        let idx = crate::index::index_bytes(of(K::Name), of(K::Module), of(K::Const))?;
        if idx.len() != lens[xi] {
            return Err(corrupt("an index of another length than its section's"));
        }
        out.as_mut()[offsets[xi]..offsets[xi] + lens[xi]].copy_from_slice(&idx);
    }
    if let Some(xi) = find(K::IrIndex) {
        // Through the raw reader: the pack is whole but for this section (still zero).
        let shared = Arc::new(out);
        let idx = crate::index::ir_index_of(&Pack::open(shared.clone())?)?;
        out = Arc::try_unwrap(shared).map_err(|_| corrupt("the pack is still read"))?;
        if idx.len() != lens[xi] {
            return Err(corrupt("an IR index of another length than its section's"));
        }
        out.as_mut()[offsets[xi]..offsets[xi] + lens[xi]].copy_from_slice(&idx);
    }
    drop(streams);
    let hashes = write::section_hashes(
        offsets
            .iter()
            .zip(&lens)
            .map(|(&o, &l)| &out.as_ref()[o..o + l]),
    );
    let id = write::content_id_of(
        pack.profile,
        &pack.toolchain,
        pack.sections
            .iter()
            .zip(&hashes)
            .map(|(s, h)| (s.kind, s.level, s.rows, s.logical, h)),
    );
    if id != pack.content_id {
        return Err(corrupt(
            "the decoded sections are not the pack's content id",
        ));
    }
    let h = write::head(
        pack.profile,
        Codec::Raw,
        &pack.toolchain,
        &id,
        &entries(Some(&hashes)),
        &offsets,
    );
    out.as_mut()[..h.len()].copy_from_slice(&h);
    Ok(out)
}

/// Each section's bytes in `out`, at `offsets` with lengths `lens`.
fn split_sections<'a>(
    out: &'a mut [u8],
    offsets: &[usize],
    lens: &[usize],
) -> Vec<Option<&'a mut [u8]>> {
    let mut parts = Vec::with_capacity(offsets.len());
    let mut rest = out;
    let mut at = 0usize;
    for (&o, &l) in offsets.iter().zip(lens) {
        let (_, tail) = rest.split_at_mut(o - at);
        let (part, tail) = tail.split_at_mut(l);
        parts.push(Some(part));
        rest = tail;
        at = o + l;
    }
    parts
}

/// The term tables' rows, written into their sections: every derived field computed children
/// first from the structural fields and the side tables, each reference checked first.
fn derive(
    cut: Cut,
    pack: &Pack,
    streams: &mut [Vec<Vec<u8>>],
    side: Side,
    (ni, names_out): (usize, &mut [u8]),
    (li, levels_out): (usize, &mut [u8]),
    (ei, exprs_out): (usize, &mut [u8]),
) -> Result<()> {
    let names = decode_names(&streams[ni], pack.sections[ni].rows)?;
    let levels = decode_levels(&streams[li], pack.sections[li].rows)?;
    streams[ni] = Vec::new();
    streams[li] = Vec::new();
    let mut d = Derived {
        strs: side.strs,
        nats: side.nats,
        ..Derived::default()
    };
    let mut o = Out::new(names_out, "names");
    d.names.reserve(names.len());
    for (i, v) in names.iter().enumerate() {
        let Some(v) = *v else {
            o.row(HOLE)?;
            d.names.push(NameNode::default());
            continue;
        };
        match v {
            NameView::Anonymous => {}
            NameView::Str(p, s) => {
                if p.0 as usize >= i {
                    return Err(corrupt(format!("name {i}: a prefix not before it")));
                }
                check(s.0, d.strs.len(), "name", i)?;
            }
            NameView::Num(p, _) => {
                if p.0 as usize >= i {
                    return Err(corrupt(format!("name {i}: a prefix not before it")));
                }
            }
        }
        let n = NameNode::build(
            v,
            |p| d.names[p.0 as usize].hash(),
            |s| d.strs[s.0 as usize],
        );
        o.row(n.to_le_bytes())?;
        d.names.push(n);
    }
    o.done()?;
    let mut o = Out::new(levels_out, "levels");
    for (i, v) in levels.iter().enumerate() {
        let Some(v) = *v else {
            o.row(HOLE)?;
            d.levels.push((0, 0));
            continue;
        };
        match v {
            LevelView::Succ(l) if l.0 as usize >= i => {
                return Err(corrupt(format!("level {i}: a child not before it")));
            }
            LevelView::Max(x, y) | LevelView::IMax(x, y)
                if x.0 as usize >= i || y.0 as usize >= i =>
            {
                return Err(corrupt(format!("level {i}: a child not before it")));
            }
            LevelView::Param(n) | LevelView::MVar(n) => check(n.0, d.names.len(), "level", i)?,
            _ => {}
        }
        let l = LevelNode::build(
            v,
            |c| d.levels[c.0 as usize],
            |n| d.names[n.0 as usize].hash(),
        );
        o.row(l.to_le_bytes())?;
        d.levels.push((l.hash(), level_flags(&l)));
    }
    o.done()?;
    for (i, ls) in side.lists.iter().enumerate() {
        for l in ls {
            check(l.0, d.levels.len(), "level list", i)?;
        }
        d.lists.push(slean_term::levels_hash_flags_with(
            ls.iter().map(|l| d.levels[l.0 as usize]),
        ));
    }
    for s in &side.syntaxes {
        let h = slean_term::syntax_hash(s, &d);
        d.syntaxes.push(h);
    }
    for m in &side.mdatas {
        let h = slean_term::kvmap_hash(m, &d);
        d.mdatas.push(h);
    }
    let counts = [
        d.names.len(),
        d.levels.len(),
        d.lists.len(),
        d.strs.len(),
        d.nats.len(),
        d.mdatas.len(),
    ];
    let rows = pack.sections[ei].rows;
    if rows.checked_mul(ROW as u64) == Some(exprs_out.len() as u64) {
        return derive_rows_v2(cut, &mut streams[ei], rows, &d, counts, exprs_out);
    }
    let exprs = ExprStreams::new(&mut streams[ei], rows)?;
    let n = usize::try_from(rows).map_err(|_| corrupt("exprs: rows past memory"))?;
    let n32 = u32::try_from(n).map_err(|_| corrupt("exprs: rows past memory"))?;
    // spec 017 DEC-11: the rows, then the cold table, whose count, bits and ranks
    // [`write_expr_index`] wrote from the tags; the entries are written with the rows' views.
    let (rows_out, cold_out) = exprs_out.split_at_mut(XROW * n);
    let entries_at = slean_term::rows::entries_at(n32) - XROW * n;
    // The entries, the cold table's tag after them.
    let tag_at = cold_out.len() - 4;
    let (_, entries_out) = cold_out[..tag_at].split_at_mut(entries_at);
    // A bound variable builds from no child: what a hole reads as.
    let hole = ExprNode::build(
        ExprView::BVar(0),
        &ExprEnv {
            d: &d,
            rows: &[],
            hole: ExprNode::default(),
        },
    )
    .0;
    // The rows are built by depth on many threads (spec 017 FR52): a row's children all have a
    // lower depth, so they are built before it. First each row's view is read and checked, in
    // chunks of rows on many threads (each chunk placed in every stream by the tags before it), and
    // kept in its own row (its fields, [`slean_term::rows::split_view`]) and its cold table entry
    // until it is built; then each row's depth is taken ([`depths`]): 0 for a hole, else one more
    // than its deepest child's.
    let (chunks, scal_at, holes_at) = exprs.chunks(cut.rows)?;
    {
        // Each chunk's rows and its rows' entries (the tags before it say where they start).
        let mut parts: Vec<slean_base::sync::Mutex<Option<(&mut [u8], &mut [u8])>>> = Vec::new();
        let mut rest: &mut [u8] = rows_out;
        // [`write_expr_index`] checked the entries are as many as the tags' cold rows.
        let mut rest_entries: &mut [u8] = entries_out;
        for w in chunks.windows(2) {
            let (part, tail) = std::mem::take(&mut rest).split_at_mut((w[1].row - w[0].row) * XROW);
            rest = tail;
            let colds = exprs.tags[w[0].row..w[1].row]
                .iter()
                .filter(|&&t| cold_tag(t))
                .count();
            let (es, etail) = std::mem::take(&mut rest_entries).split_at_mut(8 * colds);
            rest_entries = etail;
            parts.push(slean_base::sync::Mutex::new(Some((part, es))));
        }
        let read = slean_base::concurrency::par_map(parts.len(), |c| -> Result<u64> {
            let (part, es) = parts[c]
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .expect("each part once");
            let mut cur = exprs.cursor(&chunks[c], scal_at[c], holes_at[c])?;
            let mut k = 0usize;
            for (j, row) in part.chunks_exact_mut(XROW).enumerate() {
                let i = chunks[c].row + j;
                let Some(v) = cur.next(i)? else {
                    row.fill(0);
                    continue;
                };
                check_expr_refs(&v, i, counts)?;
                let (r, cold) = slean_term::rows::split_view(&v);
                row.copy_from_slice(&r);
                if let Some(cold) = cold {
                    if 8 * k >= es.len() {
                        return Err(corrupt(format!("expr {i}: cold fields past the table")));
                    }
                    slean_term::rows::write_entry(es, k, cold);
                    k += 1;
                }
            }
            if 8 * k != es.len() {
                return Err(corrupt("exprs: cold fields not the tags'"));
            }
            // The hole after the chunk, which the next chunk reads first.
            let end = &chunks[c + 1];
            let next_hole = if holes_at[c + 1] < exprs.holes.len() {
                Reader {
                    b: exprs.holes,
                    pos: holes_at[c + 1],
                    what: "expr holes",
                }
                .var()?
            } else {
                u64::MAX
            };
            cur.ends_at(end, scal_at[c + 1], next_hole)?;
            Ok(cur.holes.pos as u64)
        });
        let ends = read.into_iter().collect::<Result<Vec<u64>>>()?;
        if ends.last().map_or(!exprs.holes.is_empty(), |&p| {
            p as usize != exprs.holes.len()
        }) {
            return Err(corrupt("expr holes stream: bytes left over"));
        }
    }
    let cold = slean_term::rows::ColdIndex::parse(cold_out, n32)
        .map_err(|e| corrupt(format!("exprs: {e}")))?;
    // Expression `i`'s view from its row's fields and its cold table entry.
    let view_of = |rows: &[u8], i: usize| -> ExprView {
        slean_term::rows::join_view(
            rows[i * XROW..(i + 1) * XROW].try_into().expect("16 bytes"),
            cold.get(i as u32),
        )
        .expect("a row its view wrote")
    };
    let depth = depths(n, exprs.tags, cut.depth_run, |i| {
        view_children(&view_of(rows_out, i))
    });
    let deepest = depth.iter().copied().max().unwrap_or(0);
    drop(exprs);
    // The rows of each depth, in row order (a counting sort).
    let mut starts = vec![0usize; deepest as usize + 2];
    for &dep in &depth {
        starts[dep as usize + 1] += 1;
    }
    for k in 1..starts.len() {
        starts[k] += starts[k - 1];
    }
    let mut next = starts.clone();
    let mut order = vec![0u32; n];
    for (i, &dep) in depth.iter().enumerate() {
        order[next[dep as usize]] = i as u32;
        next[dep as usize] += 1;
    }
    drop((depth, next));
    for dep in 1..=deepest as usize {
        let rows = &order[starts[dep]..starts[dep + 1]];
        if rows.len() < cut.depth {
            for &i in rows {
                let v = view_of(rows_out, i as usize);
                let (done, rest) = rows_out.split_at_mut(i as usize * XROW);
                let env = ExprEnv {
                    d: &d,
                    rows: done,
                    hole,
                };
                let built = env.build_row(v);
                rest[..XROW].copy_from_slice(&built);
            }
            continue;
        }
        let chunks: Vec<&[u32]> = rows.chunks(cut.depth).collect();
        // Built on many threads reading the rows of lower depths, then each chunk's rows written
        // back on many threads too, into the part of the rows from its first row on.
        let built = {
            let env = ExprEnv {
                d: &d,
                rows: rows_out,
                hole,
            };
            slean_base::concurrency::par_map(chunks.len(), |c| {
                chunks[c]
                    .iter()
                    .map(|&i| env.build_row(view_of(env.rows, i as usize)))
                    .collect::<Vec<[u8; XROW]>>()
            })
        };
        let mut parts: Vec<Option<(&mut [u8], usize)>> = Vec::with_capacity(chunks.len());
        let mut rest: &mut [u8] = rows_out;
        let mut at = 0usize;
        for (c, chunk) in chunks.iter().enumerate() {
            let first = chunk[0] as usize;
            let end = chunks.get(c + 1).map_or(n, |next| next[0] as usize);
            let (_, tail) = std::mem::take(&mut rest).split_at_mut((first - at) * XROW);
            let (part, tail) = tail.split_at_mut((end - first) * XROW);
            parts.push(Some((part, first)));
            rest = tail;
            at = end;
        }
        let parts: Vec<slean_base::sync::Mutex<Option<(&mut [u8], usize)>>> = parts
            .into_iter()
            .map(slean_base::sync::Mutex::new)
            .collect();
        slean_base::concurrency::par_map(chunks.len(), |c| {
            let (part, first) = parts[c]
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .expect("each part once");
            for (&i, row) in chunks[c].iter().zip(&built[c]) {
                let o = (i as usize - first) * XROW;
                part[o..o + XROW].copy_from_slice(row);
            }
        });
    }
    Ok(())
}

/// [`derive`]'s expressions for a section of the 24-byte rows of the packs written before spec
/// 017 DEC-11 (pk2.1's objects, which the CDN still serves): built as then, byte for byte, so the
/// object's content id holds.
fn derive_rows_v2(
    cut: Cut,
    streams: &mut [Vec<u8>],
    rows: u64,
    d: &Derived,
    counts: [usize; 6],
    exprs_out: &mut [u8],
) -> Result<()> {
    let exprs = ExprStreams::new(streams, rows)?;
    let n = u32::try_from(rows).map_err(|_| corrupt("exprs: rows past memory"))? as usize;
    if n.checked_mul(ROW) != Some(exprs_out.len()) {
        return Err(corrupt("exprs: rows are not the section's length"));
    }
    // A bound variable builds from no child: what a hole reads as.
    let hole = ExprNode::build(
        ExprView::BVar(0),
        &ExprEnvV2 {
            d,
            rows: &[],
            hole: ExprNode::default(),
        },
    )
    .0;
    // The rows are built by depth on many threads (spec 017 FR52): a row's children all have a
    // lower depth, so they are built before it. First each row's view is read and checked, in
    // chunks of rows on many threads (each chunk placed in every stream by the tags before it), and
    // kept in its own row until it is built; then each row's depth is taken ([`depths`]): 0 for
    // a hole, else one more than its deepest child's.
    let (chunks, scal_at, holes_at) = exprs.chunks(cut.rows)?;
    {
        let mut parts: Vec<slean_base::sync::Mutex<Option<&mut [u8]>>> = Vec::new();
        let mut rest: &mut [u8] = exprs_out;
        for w in chunks.windows(2) {
            let (part, tail) = std::mem::take(&mut rest).split_at_mut((w[1].row - w[0].row) * ROW);
            parts.push(slean_base::sync::Mutex::new(Some(part)));
            rest = tail;
        }
        let read = slean_base::concurrency::par_map(parts.len(), |c| -> Result<u64> {
            let part = parts[c]
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .expect("each part once");
            let mut cur = exprs.cursor(&chunks[c], scal_at[c], holes_at[c])?;
            for (k, row) in part.chunks_exact_mut(ROW).enumerate() {
                let i = chunks[c].row + k;
                let Some(v) = cur.next(i)? else {
                    row.copy_from_slice(&HOLE);
                    continue;
                };
                check_expr_refs(&v, i, counts)?;
                row.copy_from_slice(&view_row_v2(&v));
            }
            // The hole after the chunk, which the next chunk reads first.
            let end = &chunks[c + 1];
            let next_hole = if holes_at[c + 1] < exprs.holes.len() {
                Reader {
                    b: exprs.holes,
                    pos: holes_at[c + 1],
                    what: "expr holes",
                }
                .var()?
            } else {
                u64::MAX
            };
            cur.ends_at(end, scal_at[c + 1], next_hole)?;
            Ok(cur.holes.pos as u64)
        });
        let ends = read.into_iter().collect::<Result<Vec<u64>>>()?;
        if ends.last().map_or(!exprs.holes.is_empty(), |&p| {
            p as usize != exprs.holes.len()
        }) {
            return Err(corrupt("expr holes stream: bytes left over"));
        }
    }
    let depth = {
        let rows: &[u8] = exprs_out;
        depths(n, exprs.tags, cut.depth_run, |i| {
            row_children_v2(&rows[i * ROW..(i + 1) * ROW])
        })
    };
    let deepest = depth.iter().copied().max().unwrap_or(0);
    drop(exprs);
    // The rows of each depth, in row order (a counting sort).
    let mut starts = vec![0usize; deepest as usize + 2];
    for &dep in &depth {
        starts[dep as usize + 1] += 1;
    }
    for k in 1..starts.len() {
        starts[k] += starts[k - 1];
    }
    let mut next = starts.clone();
    let mut order = vec![0u32; n];
    for (i, &dep) in depth.iter().enumerate() {
        order[next[dep as usize]] = i as u32;
        next[dep as usize] += 1;
    }
    drop((depth, next));
    for dep in 1..=deepest as usize {
        let rows = &order[starts[dep]..starts[dep + 1]];
        if rows.len() < cut.depth {
            for &i in rows {
                let (done, rest) = exprs_out.split_at_mut(i as usize * ROW);
                let row = &mut rest[..ROW];
                let env = ExprEnvV2 {
                    d,
                    rows: done,
                    hole,
                };
                let built = env.build_row(row_view_v2(row));
                row.copy_from_slice(&built);
            }
            continue;
        }
        let chunks: Vec<&[u32]> = rows.chunks(cut.depth).collect();
        // Built on many threads reading the rows of lower depths, then each chunk's rows written
        // back on many threads too, into the part of the rows from its first row on.
        let built = {
            let env = ExprEnvV2 {
                d,
                rows: exprs_out,
                hole,
            };
            slean_base::concurrency::par_map(chunks.len(), |c| {
                chunks[c]
                    .iter()
                    .map(|&i| {
                        let o = i as usize * ROW;
                        env.build_row(row_view_v2(&env.rows[o..o + ROW]))
                    })
                    .collect::<Vec<[u8; ROW]>>()
            })
        };
        let mut parts: Vec<Option<(&mut [u8], usize)>> = Vec::with_capacity(chunks.len());
        let mut rest: &mut [u8] = exprs_out;
        let mut at = 0usize;
        for (c, chunk) in chunks.iter().enumerate() {
            let first = chunk[0] as usize;
            let end = chunks.get(c + 1).map_or(n, |next| next[0] as usize);
            let (_, tail) = std::mem::take(&mut rest).split_at_mut((first - at) * ROW);
            let (part, tail) = tail.split_at_mut((end - first) * ROW);
            parts.push(Some((part, first)));
            rest = tail;
            at = end;
        }
        let parts: Vec<slean_base::sync::Mutex<Option<(&mut [u8], usize)>>> = parts
            .into_iter()
            .map(slean_base::sync::Mutex::new)
            .collect();
        slean_base::concurrency::par_map(chunks.len(), |c| {
            let (part, first) = parts[c]
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .expect("each part once");
            for (&i, row) in chunks[c].iter().zip(&built[c]) {
                let o = (i as usize - first) * ROW;
                part[o..o + ROW].copy_from_slice(row);
            }
        });
    }
    Ok(())
}

/// spec 017 DEC-11: writes the cold table's count, presence bits and ranks of the expression
/// section `o` of `rows` rows from its tags (its first stream): every `Lam`, `Pi`, `Let` and
/// `Proj` has cold fields, and nothing else.
fn write_expr_index(st: &[Vec<u8>], rows: u64, o: &mut [u8]) -> Result<()> {
    let tags = st.first().ok_or_else(|| corrupt("exprs: streams"))?;
    let n = u32::try_from(rows).map_err(|_| corrupt("exprs: rows past memory"))?;
    if tags.len() != n as usize {
        return Err(corrupt("exprs: tags"));
    }
    let m = tags.iter().filter(|&&t| cold_tag(t)).count() as u32;
    if o.len() != slean_term::rows::section_len(n, m) {
        return Err(corrupt("exprs: rows are not the section's length"));
    }
    slean_term::rows::write_cold_index(&mut o[XROW * n as usize..], n, |i| {
        cold_tag(tags[i as usize])
    });
    Ok(())
}

/// Whether a row of tag `t` (its view's kind, [`encode_exprs`]) has cold fields: a binder, a
/// `let`, a projection.
fn cold_tag(t: u8) -> bool {
    t != 0xff && matches!(t & 0x0f, 6 | 7 | 8 | 13)
}

/// Writes one byte of each page of `b` on many threads, so that the pages a decode writes in
/// order are there already (a fresh allocation's pages are each faulted in on its first write,
/// one at a time on one thread).
fn touch_pages(b: &mut [u8]) {
    const PAGE: usize = 4096;
    let parts: Vec<slean_base::sync::Mutex<Option<&mut [u8]>>> = b
        .chunks_mut(64 << 20)
        .map(|c| slean_base::sync::Mutex::new(Some(c)))
        .collect();
    slean_base::concurrency::par_map(parts.len(), |k| {
        let part = parts[k]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .expect("each part once");
        for p in part.chunks_mut(PAGE) {
            p[0] = 0;
        }
    });
}

/// Each of the `n` rows' depth (0 for a hole, else one more than its deepest child's), from the
/// `children` of each row's view, the rows cut into runs of `run` rows taken on many threads: each
/// run takes its rows' depths in order from their children's as they stand (a child in an earlier
/// run perhaps not final yet), and takes them again while a run it has children in changed one.
/// A depth only grows toward the row's own (it starts at 0 and is taken from lower bounds), so a
/// round that changes none ends with every depth its row's, and the runs before the `k`th are
/// final after `k` rounds (Mathlib's package pack: 8 rounds of 95 runs).
fn depths(
    n: usize,
    tags: &[u8],
    run: usize,
    children: impl Fn(usize) -> [Option<u32>; 3] + Sync,
) -> Vec<u32> {
    use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
    debug_assert_eq!(n, tags.len());
    let run = run.max(1);
    let parts = n.div_ceil(run).max(1);
    let depth: Vec<AtomicU32> = (0..n).map(|_| AtomicU32::new(0)).collect();
    let words = parts.div_ceil(64);
    // Run `k`'s depths taken once; with `refs`, the runs before it its children are in noted.
    let take = |k: usize, mut refs: Option<&mut Vec<u64>>| -> bool {
        let lo = k * run;
        let mut any = false;
        for i in lo..n.min(lo.saturating_add(run)) {
            if tags[i] == 0xff {
                continue;
            }
            let mut dep = 1;
            for ch in children(i).into_iter().flatten() {
                let ch = ch as usize;
                dep = dep.max(depth[ch].load(Relaxed) + 1);
                if ch < lo
                    && let Some(r) = refs.as_deref_mut()
                {
                    let b = ch / run;
                    r[b / 64] |= 1 << (b % 64);
                }
            }
            if depth[i].load(Relaxed) != dep {
                depth[i].store(dep, Relaxed);
                any = true;
            }
        }
        any
    };
    let (mut changed, refs): (Vec<bool>, Vec<Vec<u64>>) =
        slean_base::concurrency::par_map(parts, |k| {
            let mut refs = vec![0u64; words];
            (take(k, Some(&mut refs)), refs)
        })
        .into_iter()
        .unzip();
    loop {
        let dirty: Vec<bool> = refs
            .iter()
            .map(|r| (0..parts).any(|b| changed[b] && r[b / 64] >> (b % 64) & 1 == 1))
            .collect();
        if !dirty.contains(&true) {
            break;
        }
        changed = slean_base::concurrency::par_map(parts, |k| dirty[k] && take(k, None));
    }
    depth.into_iter().map(AtomicU32::into_inner).collect()
}

/// The child expressions of a row [`view_row_v2`] wrote.
fn row_children_v2(r: &[u8]) -> [Option<u32>; 3] {
    let w = |k: usize| u32::from_le_bytes(r[4 + 4 * k..8 + 4 * k].try_into().expect("4 bytes"));
    match r[0] {
        5 => [Some(w(0)), Some(w(1)), None],
        6 | 7 => [Some(w(1)), Some(w(2)), None],
        8 => [Some(w(1)), Some(w(2)), Some(w(3))],
        12 => [Some(w(1)), None, None],
        13 => [Some(w(2)), None, None],
        _ => [None; 3],
    }
}

/// An expression view as a 24-byte row's bytes while [`derive_rows_v2`] has not built the row yet: its kind, a
/// flag byte (binder info, `nonDep`), then its fields as little-endian words.
fn view_row_v2(v: &ExprView) -> [u8; ROW] {
    let mut r = [0u8; ROW];
    let mut put = |k: usize, w: u32| r[4 + 4 * k..8 + 4 * k].copy_from_slice(&w.to_le_bytes());
    let (kind, flag) = match *v {
        ExprView::BVar(i) => {
            put(0, i);
            (0, 0)
        }
        ExprView::FVar(f) => {
            put(0, f.0);
            (1, 0)
        }
        ExprView::MVar(m) => {
            put(0, m.0);
            (2, 0)
        }
        ExprView::Sort(l) => {
            put(0, l.0);
            (3, 0)
        }
        ExprView::Const(c, ls) => {
            put(0, c.0);
            put(1, ls.0);
            (4, 0)
        }
        ExprView::App(f, a) => {
            put(0, f.0);
            put(1, a.0);
            (5, 0)
        }
        ExprView::Lam(x, t, b, bi) | ExprView::Pi(x, t, b, bi) => {
            put(0, x.0);
            put(1, t.0);
            put(2, b.0);
            (if matches!(v, ExprView::Lam(..)) { 6 } else { 7 }, bi as u8)
        }
        ExprView::Let(x, t, val, b, non_dep) => {
            put(0, x.0);
            put(1, t.0);
            put(2, val.0);
            put(3, b.0);
            (8, u8::from(non_dep))
        }
        ExprView::NatSmall(k) => {
            put(0, k as u32);
            put(1, (k >> 32) as u32);
            (9, 0)
        }
        ExprView::NatBig(n) => {
            put(0, n.0);
            (10, 0)
        }
        ExprView::Str(s) => {
            put(0, s.0);
            (11, 0)
        }
        ExprView::MData(m, e) => {
            put(0, m.0);
            put(1, e.0);
            (12, 0)
        }
        ExprView::Proj(st, k, e) => {
            put(0, st.0);
            put(1, k);
            put(2, e.0);
            (13, 0)
        }
    };
    r[0] = kind;
    r[1] = flag;
    r
}

/// The view [`view_row_v2`] wrote.
fn row_view_v2(r: &[u8]) -> ExprView {
    let w = |k: usize| u32::from_le_bytes(r[4 + 4 * k..8 + 4 * k].try_into().expect("4 bytes"));
    match r[0] {
        0 => ExprView::BVar(w(0)),
        1 => ExprView::FVar(FVarId(w(0))),
        2 => ExprView::MVar(NameId(w(0))),
        3 => ExprView::Sort(LevelId(w(0))),
        4 => ExprView::Const(NameId(w(0)), LevelsId(w(1))),
        5 => ExprView::App(ExprId(w(0)), ExprId(w(1))),
        6 => ExprView::Lam(
            NameId(w(0)),
            ExprId(w(1)),
            ExprId(w(2)),
            BinderInfo::from_bits(r[1]),
        ),
        7 => ExprView::Pi(
            NameId(w(0)),
            ExprId(w(1)),
            ExprId(w(2)),
            BinderInfo::from_bits(r[1]),
        ),
        8 => ExprView::Let(
            NameId(w(0)),
            ExprId(w(1)),
            ExprId(w(2)),
            ExprId(w(3)),
            r[1] != 0,
        ),
        9 => ExprView::NatSmall(u64::from(w(0)) | u64::from(w(1)) << 32),
        10 => ExprView::NatBig(NatId(w(0))),
        11 => ExprView::Str(StrId(w(0))),
        12 => ExprView::MData(MDataId(w(0)), ExprId(w(1))),
        _ => ExprView::Proj(NameId(w(0)), w(1), ExprId(w(2))),
    }
}

/// The child expressions of `v`.
fn view_children(v: &ExprView) -> [Option<u32>; 3] {
    match *v {
        ExprView::App(f, a) => [Some(f.0), Some(a.0), None],
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => [Some(t.0), Some(b.0), None],
        ExprView::Let(_, t, x, b, _) => [Some(t.0), Some(x.0), Some(b.0)],
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => [Some(x.0), None, None],
        _ => [None; 3],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tables::{DeclTables, ListTable, ValueTable};
    use slean_term::{Store, Terms, TermsMut};

    /// A pack with every term kind (names of both kinds, levels, level lists, every expression
    /// view, a big natural, a string literal), values with references in every space, a list, a
    /// constant and a module.
    fn sample() -> Vec<u8> {
        sample_rows(false)
    }

    /// [`sample`], its expressions in the 24-byte rows of the packs written before spec 017
    /// DEC-11 when `v2`.
    fn sample_rows(v2: bool) -> Vec<u8> {
        let store = Store::new();
        let mut b = store.builder();
        let (u, x, c) = (
            b.mk_name_from_dotted("u"),
            b.mk_name_from_dotted("x.y"),
            b.mk_name_from_dotted("Nat.succ"),
        );
        let n7 = b.intern_name(NameView::Num(x, 7));
        let pu = b.mk_param(u);
        let su = b.mk_succ(pu);
        let m = b.mk_max(pu, su);
        let im = b.mk_imax(su, m);
        let s = b.mk_sort(im);
        let ls = b.intern_levels(&[pu, su]);
        let k = b.mk_const(c, ls);
        let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
        let app = b.mk_app(k, v0);
        let lam = b.mk_lam(n7, s, app, BinderInfo::InstImplicit);
        let pi = b.mk_pi(x, s, lam, BinderInfo::Implicit);
        let body = b.mk_app(pi, v1);
        let big = b.mk_nat_from_limbs(&[1, 2]);
        let small = b.mk_nat_small(42);
        let lit = b.mk_str_lit("héllo");
        let fv = b.mk_fvar(FVarId(3));
        let inner = b.mk_app(body, lit);
        let inner = b.mk_app(inner, small);
        let inner = b.mk_app(inner, fv);
        let l2 = b.mk_let(x, s, big, inner, true);
        let proj = b.mk_proj(c, 1, l2);
        b.give_back();
        drop(b);
        let f = store.freeze();
        let mut sections =
            crate::terms::sections(&f, f.counts(), &crate::tables::Most::PACK).unwrap();
        if v2 {
            let e = sections
                .iter_mut()
                .find(|s| s.kind == SectionKind::Expr)
                .unwrap();
            e.bytes = slean_term::rows_v2::expr_rows(&f, e.rows as u32).concat();
        }
        let mut v = ValueTable::default();
        let a = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(1), Ref::Name(c.0)], &[])
            .unwrap();
        let wide = v
            .intern(
                value_kind::CTOR,
                1,
                &[Ref::Scalar(1 << 40), Ref::Expr(proj.0)],
                &[9],
            )
            .unwrap();
        let arr = v
            .intern(
                value_kind::ARRAY,
                0,
                &[Ref::Value(a), Ref::Value(wide)],
                &[],
            )
            .unwrap();
        let _ = v
            .intern(
                value_kind::CTOR,
                3,
                &[Ref::Value(arr), Ref::Level(su.0), Ref::Str(0)],
                &[7, 0, 0, 0, 0, 0, 0, 0],
            )
            .unwrap();
        sections.extend(write::value_sections(&v).unwrap());
        let mut l = ListTable::new();
        l.intern(&[4, 5]).unwrap();
        sections.push(write::list_section(&l));
        let mut d = DeclTables::default();
        d.consts.push(ConstRow {
            name: c.0,
            kind: const_kind::DEFN,
            flags: 1,
            level: 0,
            level_params: 0,
            ty: s.0,
            value: proj.0,
            extra: NONE,
            module: 0,
        });
        d.modules.push(ModuleRow {
            name: x.0,
            ..Default::default()
        });
        sections.extend(write::decl_sections(&d));
        let of = |k: SectionKind| {
            sections
                .iter()
                .find(|s| s.kind == k)
                .map_or(&[][..], |s| s.bytes.as_slice())
        };
        let index = crate::index::index_section(
            of(SectionKind::Name),
            of(SectionKind::Module),
            of(SectionKind::Const),
        )
        .unwrap();
        sections.push(index);
        let _ = f.expr(proj);
        write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0
    }

    /// spec 017 DEC-11: a pack whose expressions are three leaves (whose section, but for its
    /// tag, is as long as three 24-byte rows) reads its own rows, and its compact encoding gives
    /// it back byte for byte.
    #[test]
    fn a_pack_of_three_leaves_reads_its_split_rows() {
        let store = Store::new();
        let mut b = store.builder();
        let s = b.mk_sort(LevelId::ZERO);
        let k = b.mk_nat_small(7);
        let lit = b.mk_str_lit("world");
        b.give_back();
        drop(b);
        let f = store.freeze();
        let sections = crate::terms::sections(&f, f.counts(), &crate::tables::Most::PACK).unwrap();
        let raw = write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0;
        let pack = Pack::open(Arc::new(raw.clone())).unwrap();
        let t = TermTables::of(&pack).unwrap();
        assert_eq!(t.n_exprs, 3);
        for e in [s, k, lit] {
            assert_eq!(t.expr(e.0).unwrap(), f.expr_view(e));
        }
        let c = encode(&pack, 3).unwrap();
        assert_eq!(decode(&c).unwrap(), raw);
    }

    /// spec 017 DEC-11: a pack written before the split rows (24-byte expression rows) reads the
    /// same terms as the same pack written now, and is not encoded (an unpack writes the split
    /// rows, not its bytes).
    #[test]
    fn a_pack_of_24_byte_rows_reads_the_same_terms() {
        let new = Pack::open(Arc::new(sample())).unwrap();
        let old = Pack::open(Arc::new(sample_rows(true))).unwrap();
        let (tn, to) = (TermTables::of(&new).unwrap(), TermTables::of(&old).unwrap());
        assert_eq!(tn.n_exprs, to.n_exprs);
        for i in 0..tn.n_exprs {
            assert_eq!(tn.expr(i).unwrap(), to.expr(i).unwrap(), "expression {i}");
        }
        assert!(matches!(encode(&old, 3), Err(Error::NotExact(_))));
    }

    /// spec 017 FR67: a compact pack decoded into a file, through a mapping of it, is byte for
    /// byte the raw pack its decoding into memory gives, and the file is exactly that long.
    #[test]
    fn a_compact_pack_decodes_into_a_file_as_into_memory() {
        let c = include_bytes!("../tests/data/pk2.1-sample.slean").to_vec();
        let in_memory = decode_owned(c.clone()).unwrap();
        let d = std::env::temp_dir().join(format!("slean-pack-decode-file-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        let path = d.join("p.raw");
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        let mapped = decode_into_file(Arc::new(c.clone()), &file, false).unwrap();
        assert!(mapped.as_ref() == in_memory.as_slice());
        mapped.flush().unwrap();
        drop(mapped);
        drop(file);
        assert!(std::fs::read(&path).unwrap() == in_memory);
        // A pack that does not decode is refused (and maps nothing).
        let broken = std::fs::File::create(d.join("q.raw")).unwrap();
        assert!(decode_into_file(Arc::new(b"not a pack".to_vec()), &broken, false).is_err());
        // With its slots: the file the pack's raw bytes rewritten with them would be (DEC-10).
        let with_slots = d.join("s.raw");
        crate::lake_traces::write_with_slots(&in_memory, &with_slots).unwrap();
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(d.join("r.raw"))
            .unwrap();
        let slotted = decode_into_file(Arc::new(c), &file, true).unwrap();
        assert!(slotted.as_ref() == std::fs::read(&with_slots).unwrap().as_slice());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 DEC-11, spec 035 FR22: a pk2.1 object (its expressions in the 24-byte rows of
    /// the packs written before the split rows, compact-encoded before them) unpacks to the same
    /// bytes however its rows are cut, and they are its raw pack's (its content id holds).
    #[test]
    fn a_pk2_1_object_decodes_the_same_however_its_rows_are_cut() {
        let c = include_bytes!("../tests/data/pk2.1-sample.slean").to_vec();
        let raw = decode(&c).unwrap();
        let pack = Pack::open(Arc::new(raw.clone())).unwrap();
        let (b, n) = pack.section(SectionKind::Expr).unwrap();
        assert_eq!(b.len() as u64, 24 * n, "24-byte rows");
        for rows in [1, 2, 5, 1 << 20] {
            for depth in [1, 4, 1 << 14] {
                for depth_run in [1, 3, usize::MAX] {
                    let cut = Cut {
                        rows,
                        depth,
                        depth_run,
                    };
                    assert_eq!(
                        decode_cut(Arc::new(c.clone()), cut, false, in_memory).unwrap(),
                        raw,
                        "{rows} {depth} {depth_run}"
                    );
                }
            }
        }
    }

    /// spec 017 FR52: the unpack gives the same bytes however its expression rows are cut for its
    /// threads, down to chunks of one row and depths built a row at a time.
    #[test]
    fn a_compact_pack_decodes_the_same_however_its_rows_are_cut() {
        let raw = sample();
        let c = encode(&Pack::open(Arc::new(raw.clone())).unwrap(), 3).unwrap();
        for rows in [1, 2, 3, 5, 8, 1 << 20] {
            for depth in [1, 2, 4, 1 << 14] {
                for depth_run in [1, 2, 3, 7, usize::MAX] {
                    let cut = Cut {
                        rows,
                        depth,
                        depth_run,
                    };
                    let out = decode_cut(Arc::new(c.clone()), cut, false, in_memory).unwrap();
                    assert_eq!(out, raw, "{rows} {depth} {depth_run}");
                }
            }
        }
    }

    /// spec 017 FR52: a pack's compact encoding decodes to the raw pack byte for byte, its
    /// content id and every section's id checked, every derived field recomputed from the
    /// structural ones; the compact pack records the raw pack's content id.
    #[test]
    fn a_compact_pack_decodes_to_its_raw_pack_byte_for_byte() {
        let raw = sample();
        let pack = Pack::open(Arc::new(raw.clone())).unwrap();
        let c = encode(&pack, 3).unwrap();
        assert!(is_compact(&c) && !is_compact(&raw));
        let cp = Pack::open_compact(Arc::new(c.clone())).unwrap();
        assert_eq!(cp.content_id, pack.content_id);
        assert!(
            Pack::open(Arc::new(c.clone())).is_err(),
            "a raw reader refuses it"
        );
        assert_eq!(decode(&c).unwrap(), raw);
        // The same pack encodes to the same bytes.
        assert_eq!(encode(&pack, 3).unwrap(), c);
    }

    /// spec 017 FR52: a stream past a chunk ([`CHUNK`]) is cut into chunks, each compressed and
    /// decompressed on its own (on many threads), and still gives back its pack byte for byte; a
    /// chunk table cut or changed is an error, or the pack itself.
    #[test]
    fn a_stream_past_a_chunk_is_cut_into_chunks() {
        let mut v = ValueTable::default();
        // 2.5 chunks of scalars: a compressible half and an incompressible one.
        let mut scalars = vec![0u8; CHUNK * 5 / 4];
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for b in scalars.iter_mut() {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *b = x as u8;
        }
        scalars.extend(std::iter::repeat_n(7u8, CHUNK * 5 / 4));
        v.intern(value_kind::CTOR, 0, &[Ref::Scalar(1)], &scalars)
            .unwrap();
        let sections: Vec<write::Section> =
            write::value_sections(&v).unwrap().into_iter().collect();
        let raw = write::to_bytes(Profile::Module, "test", &sections).0;
        let c = encode(&Pack::open(Arc::new(raw.clone())).unwrap(), 1).unwrap();
        let cp = Pack::open_compact(Arc::new(c.clone())).unwrap();
        let s = cp
            .sections
            .iter()
            .find(|s| s.kind == SectionKind::ValueScalars)
            .unwrap();
        // Its one stream is stored as chunks.
        assert_eq!(c[s.range.start + 4 + 16], CHUNKS);
        assert_eq!(decode(&c).unwrap(), raw);
        // The chunk table (count, then length, stored length and how of each of three chunks).
        let table = s.range.start + 4 + 17;
        for at in table..table + 4 + 3 * 9 {
            let mut bad = c.clone();
            bad[at] ^= 0x5a;
            if let Ok(back) = decode(&bad) {
                assert_eq!(back, raw, "byte {at}");
            }
        }
    }

    /// spec 017 FR52: a corrupt compact pack is an error, never a panic, a read out of bounds or
    /// a raw pack other than its own: every byte flipped in turn either fails to decode or (a
    /// padding byte) decodes to the pack itself; cut short, it fails.
    #[test]
    fn a_corrupt_compact_pack_is_refused() {
        let raw = sample();
        let c = encode(&Pack::open(Arc::new(raw.clone())).unwrap(), 3).unwrap();
        for at in (0..c.len()).step_by(7) {
            let mut bad = c.clone();
            bad[at] ^= 0x5a;
            match decode(&bad) {
                Ok(back) => assert_eq!(back, raw, "byte {at}"),
                Err(_) => {}
            }
        }
        // Cut anywhere before the last section's last byte (what follows is alignment).
        let end = Pack::open_compact(Arc::new(c.clone()))
            .unwrap()
            .sections
            .last()
            .unwrap()
            .range
            .end;
        for cut in [0, 13, HEADER_LEN, c.len() / 2, end - 1] {
            assert!(decode(&c[..cut]).is_err(), "cut at {cut}");
        }
    }

    /// spec 017 FR71: a last row whose references or scalars are more than a count holds is an
    /// error, not a shorter row; and a varint past 64 bits is one.
    #[test]
    fn a_count_past_32_bits_is_an_error() {
        let row = [0; VALUE_ROW];
        let max = u64::from(u32::MAX);
        let fits = value_counts(&row, 1, max, max).unwrap();
        assert_eq!(fits, [(u32::MAX, u32::MAX)]);
        assert!(value_counts(&row, 1, max + 2, 0).is_err());
        assert!(value_counts(&row, 1, 0, max + 2).is_err());
        assert!(encode_offsets(&[0; 4], u64::MAX, 1, "strings").is_err());
        let mut long = vec![0xff; 9];
        long.push(1);
        assert_eq!(Reader::new(&long, "test").var().unwrap(), u64::MAX);
        long[9] = 2;
        assert!(Reader::new(&long, "test").var().is_err());
    }
}
