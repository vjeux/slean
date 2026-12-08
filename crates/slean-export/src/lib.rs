//! Reader for the lean4export NDJSON format (format 3.x), the interface between Lean
//! and the independent kernels of the Lean Kernel Arena. Lean v4.35 and later ship the
//! exporter as `leanexport`.
//!
//! [`read_file`] parses the file on several threads and interns everything into a
//! [`slean_term::Store`], returning it frozen together with the declarations in file
//! order. Export ids need not be dense or ascending; every reference must point to an
//! object defined on an earlier line. `mdata` nodes are dropped (the kernel ignores
//! them), so an expression and its annotated form share an id.

#![warn(missing_docs)]

mod json;
mod parse;

use parse::{Arenas, CVal, Comp, DRec, ERec, LRec, Rec};
use slean_term::decl::*;
use slean_term::*;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::fs::File;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc;

pub use json::JsonError;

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

/// Reads an export file with `threads` parsing threads.
pub fn read_file(path: &Path, threads: usize) -> Result<Export, ExportError> {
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
    read_source(&FileSource(file), size, threads)
}

/// Reads an export held in memory.
pub fn read_bytes(data: &[u8], threads: usize) -> Result<Export, ExportError> {
    read_source(&SliceSource(data), data.len() as u64, threads)
}

trait Source: Sync {
    /// Reads up to `buf.len()` bytes at `offset`; returns the number read (0 at EOF).
    fn read_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<usize>;
}

struct FileSource(File);

impl Source for FileSource {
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
}

fn io_err(e: std::io::Error) -> String {
    format!("read error: {e}")
}

/// Reads exactly the bytes `[off, off + n)` (fewer at EOF), appending to `buf`.
fn read_range(src: &dyn Source, buf: &mut Vec<u8>, off: u64, n: usize) -> Result<usize, String> {
    let start = buf.len();
    buf.resize(start + n, 0);
    let mut got = 0;
    while got < n {
        let r = src
            .read_at(&mut buf[start + got..], off + got as u64)
            .map_err(io_err)?;
        if r == 0 {
            break;
        }
        got += r;
    }
    buf.truncate(start + got);
    Ok(got)
}

fn parse_chunk(src: &dyn Source, size: u64, start: u64, end: u64) -> Chunk {
    let mut chunk = Chunk {
        recs: Vec::new(),
        ar: Arenas::default(),
        lines: 0,
        err: None,
    };
    let read_start = start.saturating_sub(1);
    let mut buf = Vec::new();
    let want = (end - read_start) as usize + (1 << 16);
    if let Err(e) = read_range(src, &mut buf, read_start, want) {
        chunk.err = Some((0, e));
        return chunk;
    }
    // The first line of a chunk starts right after a newline (or at the file start).
    let mut pos = if start == 0 {
        0
    } else {
        match memchr(b'\n', &buf, 0) {
            Some(i) => i + 1,
            None => return chunk,
        }
    };
    let end_rel = (end - read_start) as usize;
    chunk.recs.reserve((end - start) as usize / 48);
    while pos < end_rel && (read_start + pos as u64) < size {
        // Find the end of the line, reading more if it runs past the buffer.
        let line_end = loop {
            if let Some(i) = memchr(b'\n', &buf, pos) {
                break i;
            }
            let have = read_start + buf.len() as u64;
            if have >= size {
                break buf.len();
            }
            if let Err(e) = read_range(src, &mut buf, have, 1 << 20) {
                chunk.err = Some((chunk.lines, e));
                return chunk;
            }
        };
        let line = &buf[pos..line_end];
        chunk.lines += 1;
        if !line.iter().all(|c| c.is_ascii_whitespace()) {
            match parse::parse_line(line, &mut chunk.ar) {
                Ok(r) => chunk.recs.push(r),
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

#[inline]
fn memchr(c: u8, s: &[u8], from: usize) -> Option<usize> {
    s.get(from..)?
        .iter()
        .position(|&x| x == c)
        .map(|i| i + from)
}

fn read_source(src: &dyn Source, size: u64, threads: usize) -> Result<Export, ExportError> {
    let threads = threads.max(1);
    let chunk_size: u64 = (size / (threads as u64 * 16)).clamp(1 << 20, 16 << 20);
    let n_chunks = size.div_ceil(chunk_size).max(1) as usize;
    let store = Store::new();
    let mut load = Load::new(&store);
    let next = AtomicUsize::new(0);
    let abort = AtomicBool::new(false);
    let mut result: Result<(), ExportError> = Ok(());
    std::thread::scope(|s| {
        let (tx, rx) = mpsc::sync_channel::<(usize, Chunk)>(threads * 2);
        for _ in 0..threads {
            let tx = tx.clone();
            let (next, abort) = (&next, &abort);
            s.spawn(move || {
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= n_chunks || abort.load(Ordering::Relaxed) {
                        break;
                    }
                    let start = k as u64 * chunk_size;
                    let end = (start + chunk_size).min(size);
                    let c = parse_chunk(src, size, start, end);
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
        decls, meta, line, ..
    } = load;
    Ok(Export {
        store: store.freeze(),
        meta,
        decls,
        lines: line,
    })
}

/// A map from export ids to store ids: dense for small ids, hashed beyond.
struct IdMap {
    dense: Vec<u32>,
    sparse: HashMap<u64, u32>,
}

const DENSE_LIMIT: u64 = 1 << 28;
const NO_ID: u32 = u32::MAX;

impl IdMap {
    fn new() -> Self {
        IdMap {
            dense: Vec::new(),
            sparse: HashMap::new(),
        }
    }

    #[inline(always)]
    fn get(&self, id: u64) -> Option<u32> {
        if id < DENSE_LIMIT {
            match self.dense.get(id as usize) {
                Some(&v) if v != NO_ID => Some(v),
                _ => None,
            }
        } else {
            self.sparse.get(&id).copied()
        }
    }

    /// Inserts; false if the id was already defined.
    #[inline(always)]
    fn insert(&mut self, id: u64, v: u32) -> bool {
        if id < DENSE_LIMIT {
            let i = id as usize;
            if i >= self.dense.len() {
                let new_len = (i + 1).max(self.dense.len() * 2).min(DENSE_LIMIT as usize);
                self.dense.resize(new_len, NO_ID);
            }
            if self.dense[i] != NO_ID {
                return false;
            }
            self.dense[i] = v;
            true
        } else {
            self.sparse.insert(id, v).is_none()
        }
    }
}

/// The sequential half of reading: interns records in file order.
struct Load<'s> {
    b: Builder<'s>,
    names: IdMap,
    levels: IdMap,
    exprs: IdMap,
    decls: Vec<ExportDecl>,
    meta: Option<Meta>,
    /// Lines consumed so far.
    line: u64,
    lvl_scratch: Vec<LevelId>,
}

impl<'s> Load<'s> {
    fn new(store: &'s Store) -> Self {
        let mut names = IdMap::new();
        names.insert(0, NameId::ANONYMOUS.0);
        let mut levels = IdMap::new();
        levels.insert(0, LevelId::ZERO.0);
        Load {
            b: store.builder(),
            names,
            levels,
            exprs: IdMap::new(),
            decls: Vec::new(),
            meta: None,
            line: 0,
            lvl_scratch: Vec::new(),
        }
    }

    fn consume(&mut self, c: Chunk) -> Result<(), ExportError> {
        let base_line = self.line;
        let Chunk {
            recs,
            ar,
            lines,
            err: chunk_err,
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
    fn name(&self, id: u64) -> Result<NameId, String> {
        self.names
            .get(id)
            .map(NameId)
            .ok_or_else(|| format!("reference to undefined name {id}"))
    }

    #[inline]
    fn level(&self, id: u64) -> Result<LevelId, String> {
        self.levels
            .get(id)
            .map(LevelId)
            .ok_or_else(|| format!("reference to undefined level {id}"))
    }

    #[inline]
    fn expr(&self, id: u64) -> Result<ExprId, String> {
        self.exprs
            .get(id)
            .map(ExprId)
            .ok_or_else(|| format!("reference to undefined expression {id}"))
    }

    fn names(&self, ids: &[u64]) -> Result<Vec<NameId>, String> {
        ids.iter().map(|&i| self.name(i)).collect()
    }

    fn u32(v: u64, what: &str) -> Result<u32, String> {
        u32::try_from(v).map_err(|_| format!("{what} {v} is too large"))
    }

    fn cval(&self, c: &CVal) -> Result<ConstantVal, String> {
        Ok(ConstantVal {
            name: self.name(c.name)?,
            level_params: self.names(&c.lps)?,
            ty: self.expr(c.ty)?,
        })
    }

    fn record(&mut self, r: Rec, ar: &Arenas) -> Result<(), String> {
        match r {
            Rec::Name { id, pre, comp } => {
                let pre = self.name(pre)?;
                let n = match comp {
                    Comp::Str(s) => self.b.mk_name_str(pre, ar.str(s)),
                    Comp::Num(v) => self.b.mk_name_num(pre, v),
                };
                if !self.names.insert(id, n.0) {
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
                if !self.levels.insert(id, l.0) {
                    return Err(format!("level {id} is defined twice"));
                }
            }
            Rec::Expr { id, e } => {
                let e = self.expr_rec(e, ar)?;
                if !self.exprs.insert(id, e.0) {
                    return Err(format!("expression {id} is defined twice"));
                }
            }
            Rec::Decl(d) => {
                let d = self.decl(*d)?;
                self.decls.push(d);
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
            ERec::Lam(n, t, b, bi) => {
                let (n, t, b) = (self.name(n)?, self.expr(t)?, self.expr(b)?);
                self.b.mk_lam(n, t, b, bi)
            }
            ERec::Pi(n, t, b, bi) => {
                let (n, t, b) = (self.name(n)?, self.expr(t)?, self.expr(b)?);
                self.b.mk_pi(n, t, b, bi)
            }
            ERec::Let(n, t, v, b, nd) => {
                let (n, t, v, b) = (self.name(n)?, self.expr(t)?, self.expr(v)?, self.expr(b)?);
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
                hints,
                safety,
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
                kind,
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
