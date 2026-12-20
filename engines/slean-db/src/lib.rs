//! The knowledge database: one memory-mapped, content-addressed store per dependency
//! closure, with interfaces, proofs (loaded on demand), and per-module data, resolving
//! environments exactly as Lean's `importModules` does.

#![forbid(unsafe_code)]

pub mod build;
pub mod cdn;
mod check;
pub mod compact;
pub mod dtree;
pub mod error;
pub mod format;
pub mod fp;
pub mod native;
pub mod proof;
pub mod proofs;
pub mod refcode;
pub mod snapshot_client;
pub mod values;

pub use build::{BuildOptions, BuildStats, Built, ProofsMode, build, build_with, relayout};
pub use error::{Error, Result};

use format::{ConstRec, ModuleRec, NONE, flag, kind, sec, vis};
use memmap2::Mmap;
use proofs::{ProofBytes, ProofMetaRec, ProofStore};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_olean::decode::{
    ConstantInfo, ConstantVal, DefinitionSafety, QuotKind, RecursorRule, ReducibilityHints,
};
use slean_term::{Backing, ExprId, ExprView, Frozen, LevelView, NameId, Terms, TermsMut};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The bytes of a database: a file mapping, or an owned buffer (tests).
enum Bytes {
    Mapped(slean_olean::archive::ReadOnlyMap),
    /// Owned bytes in an anonymous (page-aligned) mapping, and their length: never advised away
    /// (nothing would fault them back in).
    Owned(Mmap, usize),
}

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        match self {
            Bytes::Mapped(m) => m,
            Bytes::Owned(m, n) => &m[..*n],
        }
    }
}

impl proofs::Backing for Bytes {
    fn release(&self, range: Range<usize>) {
        #[cfg(unix)]
        {
            let Bytes::Mapped(m) = self else { return };
            m.release(range);
        }
        #[cfg(not(unix))]
        let _ = range;
    }
}

/// Map a file read-only (slean-olean's mapping: a database is written to a temporary file and
/// renamed into place, never modified under its readers).
fn map_file(path: &Path) -> Result<Bytes> {
    // Opened first, for the error a missing or unreadable file gives.
    std::fs::File::open(path).map_err(|e| Error::Io(path.to_path_buf(), e))?;
    let m = slean_olean::archive::map_readonly(path).ok_or_else(|| {
        Error::Io(
            path.to_path_buf(),
            std::io::Error::new(std::io::ErrorKind::InvalidData, "empty or unmappable file"),
        )
    })?;
    Ok(Bytes::Mapped(m))
}

/// The proof tier's descriptor of a parsed file.
fn proof_meta(h: &format::Header, b: &[u8]) -> Result<ProofMetaRec> {
    let r = h
        .sections
        .iter()
        .find(|s| s.0 == sec::PROOF_META)
        .ok_or_else(|| Error::Corrupt("missing proof meta section".into()))?;
    format::records::<ProofMetaRec>(&b[r.1.clone()])?
        .first()
        .copied()
        .ok_or_else(|| Error::Corrupt("empty proof meta section".into()))
}

/// A section as the database reads it (spec 017 FR38): in place in the mapping, or decoded
/// when the database was opened.
#[derive(Clone)]
enum Sec {
    Mapped(Range<usize>),
    Decoded(Arc<format::Decoded>),
}

/// The sections read through their own structures (the term store, the proof tier), which
/// must be stored raw.
const RAW_ONLY: [u32; 6] = [
    sec::TERMS,
    sec::PROOF_OFFSETS,
    sec::PROOFS,
    sec::PROOF_META,
    sec::PROOF_BLOCKS,
    sec::PROOFS_Z,
];

/// The sections of a parsed header as the database reads them: raw ones in place, the others
/// decoded once (refused for the sections read through their own structures).
fn coded_sections(h: &format::Header, b: &[u8]) -> Result<Vec<(u32, Sec)>> {
    h.sections
        .iter()
        .zip(&h.codecs)
        .map(|((id, r), &c)| {
            if c == format::codec::RAW {
                Ok((*id, Sec::Mapped(r.clone())))
            } else if RAW_ONLY.contains(id) {
                Err(Error::Corrupt(format!(
                    "section {} stored under codec {c} (it is read in place)",
                    format::section_name(*id)
                )))
            } else {
                Ok((
                    *id,
                    Sec::Decoded(Arc::new(format::decode_section(*id, c, &b[r.clone()])?)),
                ))
            }
        })
        .collect()
}

/// A sub-range of the database bytes, keeping them alive (the backing of the term store).
struct Sub(Arc<Bytes>, Range<usize>);

impl AsRef<[u8]> for Sub {
    fn as_ref(&self) -> &[u8] {
        &(*self.0).as_ref()[self.1.clone()]
    }
}

pub type CI = ConstantInfo<NameId, ExprId>;

/// An open database.
pub struct Db {
    bytes: Arc<Bytes>,
    terms: Frozen,
    pub lean_version: String,
    pub githash: String,
    modules: Sec,
    imports: Sec,
    consts: Sec,
    extra: Sec,
    name_first: Sec,
    /// The proof tier's descriptor; its store when the proofs are inline or attached.
    pub proof_meta: ProofMetaRec,
    proofs: Option<ProofStore>,
    roots: Sec,
    inst: [Sec; 9],
    simp: [Sec; 9],
    fp: [Sec; 5],
    ext: [Sec; 4],
    /// Every section of the file, as the header lists them.
    sections: Vec<(u32, Range<usize>)>,
    /// Every section as it is read: in place, or decoded when the database was opened.
    coded: Vec<(u32, Sec)>,
    /// The codec each section is stored under, in the order of `sections`.
    codecs: Vec<u32>,
}

impl Db {
    /// Map a database file. A database whose proofs are in a companion file opens without
    /// them: [`Db::attach_proofs`].
    pub fn open(path: &Path) -> Result<Db> {
        let bytes = map_file(path)?;
        if compact::is_compact(bytes.as_ref()) {
            return compact::open(path, bytes.as_ref());
        }
        Db::from_backing(Arc::new(bytes))
    }

    /// Map a database file and attach its companion proofs file.
    pub fn open_with_proofs(path: &Path, proofs: &Path) -> Result<Db> {
        let mut db = Db::open(path)?;
        db.attach_proofs(proofs)?;
        Ok(db)
    }

    /// The companion proofs file a database at `path` is built with: the same path with the
    /// extension `.proofs`.
    pub fn companion_path(path: &Path) -> PathBuf {
        path.with_extension("proofs")
    }

    /// Attach the companion proofs file of a database whose proofs are not inline (spec 017
    /// FR8). The file must be the one built with this database: the same interface and the same
    /// proof sections the database records.
    pub fn attach_proofs(&mut self, path: &Path) -> Result<()> {
        let bytes: Arc<Bytes> = Arc::new(map_file(path)?);
        let h = format::parse_header((*bytes).as_ref())?;
        if h.packed {
            return Err(Error::Corrupt(
                "a packed store file (spec 017): read it with values::of_file".into(),
            ));
        }
        coded_sections(&h, (*bytes).as_ref())?;
        let meta = proof_meta(&h, (*bytes).as_ref())?;
        let mine = self.proof_meta;
        if mine.kind != proofs::kind::COMPANION
            || meta.kind != proofs::kind::COMPANION
            || meta.interface_id != mine.interface_id
            || meta.proofs_id != mine.proofs_id
            || meta.count != mine.count
            || meta.compressed != mine.compressed
        {
            return Err(Error::ProofsMismatch(path.to_path_buf()));
        }
        self.proofs = Some(ProofStore::from_sections(bytes, &h.sections, meta)?);
        Ok(())
    }

    /// The proof store, when the proofs are inline or attached.
    pub fn proof_store(&self) -> Option<&ProofStore> {
        self.proofs.as_ref()
    }

    /// The proof store, to change its cache budget ([`ProofStore::set_cache_budget`]).
    pub fn proof_store_mut(&mut self) -> Option<&mut ProofStore> {
        self.proofs.as_mut()
    }

    /// A database held in memory (as written by [`build`]).
    pub fn from_vec(b: Vec<u8>) -> Result<Db> {
        if compact::is_compact(&b) {
            return Db::from_vec(compact::unpack(&b)?);
        }
        let n = b.len();
        // Page-aligned (the record sections are read in place, which needs 8-byte alignment).
        let mut m = memmap2::MmapMut::map_anon(n.max(1))
            .map_err(|e| Error::Io(PathBuf::from("<anonymous mapping>"), e))?;
        m[..n].copy_from_slice(&b);
        drop(b);
        let m = m
            .make_read_only()
            .map_err(|e| Error::Io(PathBuf::from("<anonymous mapping>"), e))?;
        Db::from_backing(Arc::new(Bytes::Owned(m, n)))
    }

    fn from_backing(bytes: Arc<Bytes>) -> Result<Db> {
        let h = format::parse_header((*bytes).as_ref())?;
        if h.packed {
            return Err(Error::Corrupt(
                "a packed store file (spec 017): read it with values::of_file".into(),
            ));
        }
        let coded = coded_sections(&h, (*bytes).as_ref())?;
        let find = |id: u32| -> Result<Sec> {
            coded
                .iter()
                .find(|s| s.0 == id)
                .map(|s| s.1.clone())
                .ok_or_else(|| Error::Corrupt(format!("missing section {id}")))
        };
        let terms_range = h
            .sections
            .iter()
            .find(|s| s.0 == sec::TERMS)
            .map(|s| s.1.clone())
            .ok_or_else(|| Error::Corrupt(format!("missing section {}", sec::TERMS)))?;
        let _backing: Backing = Arc::new(Sub(bytes.clone(), terms_range));
        let terms: Frozen = return Err(Error::Corrupt(
            "legacy mapped database format removed; use slean-pack".into(),
        ));
        let proof_meta = proof_meta(&h, (*bytes).as_ref())?;
        let proofs = if proof_meta.kind == proofs::kind::INLINE {
            let b: Arc<dyn proofs::Backing> = bytes.clone();
            Some(ProofStore::from_sections(b, &h.sections, proof_meta)?)
        } else {
            None
        };
        let db = Db {
            terms,
            lean_version: h.lean_version.clone(),
            githash: h.githash.clone(),
            modules: find(sec::MODULES)?,
            imports: find(sec::IMPORTS)?,
            consts: find(sec::CONSTS)?,
            extra: find(sec::EXTRA)?,
            name_first: find(sec::NAME_FIRST)?,
            proof_meta,
            proofs,
            roots: find(sec::ROOTS)?,
            inst: [
                find(sec::INST_ENTRIES)?,
                find(sec::INST_KEYS)?,
                find(sec::INST_SYNTH)?,
                find(sec::INST_NODES)?,
                find(sec::INST_CHILDREN)?,
                find(sec::INST_VALUES)?,
                find(sec::INST_MODS)?,
                find(sec::INST_ROOTS)?,
                find(sec::INST_DEFAULTS)?,
            ],
            simp: [
                find(sec::SIMP_SETS)?,
                find(sec::SIMP_ENTRIES)?,
                find(sec::SIMP_KEYS)?,
                find(sec::SIMP_EXTRA)?,
                find(sec::SIMP_NODES)?,
                find(sec::SIMP_CHILDREN)?,
                find(sec::SIMP_VALUES)?,
                find(sec::SIMP_MODS)?,
                find(sec::SIMP_ROOTS)?,
            ],
            // No level or expression fingerprints since format 6 (nothing reads them once built).
            fp: [
                find(sec::FP_NAMES)?,
                find(sec::FP_LEVELS).unwrap_or(Sec::Mapped(0..0)),
                find(sec::FP_EXPRS).unwrap_or(Sec::Mapped(0..0)),
                find(sec::FP_CONSTS)?,
                find(sec::FP_META)?,
            ],
            ext: [
                find(sec::EXT_NAMES)?,
                find(sec::EXT_MODS)?,
                find(sec::EXT_ARRAYS)?,
                find(sec::EXT_FPS)?,
            ],
            sections: h.sections.clone(),
            coded,
            codecs: h.codecs.clone(),
            bytes,
        };
        // Structural checks, then every reference the records hold (spec 003 FR14, FR18).
        format::records::<ModuleRec>(db.sec(&db.modules))?;
        format::records::<ConstRec>(db.sec(&db.consts))?;
        if db.name_first().len() != db.terms.counts().names as usize {
            return Err(Error::Corrupt("name index size".into()));
        }
        db.validate_records()?;
        Ok(db)
    }

    fn sec<'a>(&'a self, s: &'a Sec) -> &'a [u8] {
        match s {
            Sec::Mapped(r) => &(*self.bytes).as_ref()[r.clone()],
            Sec::Decoded(d) => d.as_bytes(),
        }
    }

    /// The size of the database file.
    pub fn file_len(&self) -> usize {
        (*self.bytes).as_ref().len()
    }

    /// Every section of the file (id and the byte range it is stored in), in file order.
    pub fn sections(&self) -> &[(u32, Range<usize>)] {
        &self.sections
    }

    /// The bytes of section `id` (decoded when it is stored under a codec), if the file has it.
    pub fn section_bytes(&self, id: u32) -> Option<&[u8]> {
        self.coded
            .iter()
            .find(|s| s.0 == id)
            .map(|s| self.sec(&s.1))
    }

    /// Section `id` as it is stored: its codec and its bytes in the file.
    pub fn stored_section(&self, id: u32) -> Option<(u32, &[u8])> {
        let i = self.sections.iter().position(|s| s.0 == id)?;
        Some((
            self.codecs[i],
            &(*self.bytes).as_ref()[self.sections[i].1.clone()],
        ))
    }

    fn u32s<'a>(&'a self, s: &'a Sec) -> &'a [u32] {
        format::records::<u32>(self.sec(s)).unwrap_or(&[])
    }

    /// The term store: names, and the terms of every type and non-theorem value.
    pub fn terms(&self) -> &Frozen {
        &self.terms
    }

    pub fn modules(&self) -> &[ModuleRec] {
        format::records(self.sec(&self.modules)).unwrap_or(&[])
    }

    pub fn module_name(&self, m: u32) -> String {
        self.terms
            .name_to_string(NameId(self.modules()[m as usize].name))
    }

    /// The module index of `dotted`, if it is in the database.
    pub fn module_index(&self, dotted: &str) -> Option<u32> {
        let n = self.name_id(dotted)?;
        self.modules()
            .iter()
            .position(|m| m.name == n.0)
            .map(|i| i as u32)
    }

    /// The import entries of module `m` (two words each), or `None` when its record points past
    /// the imports table (a malformed database, refused by [`Db::validate`]).
    fn import_entries(&self, m: u32) -> Option<&[u32]> {
        let r = self.modules().get(m as usize)?;
        let s = 2 * r.imports_off as usize;
        let e = s.checked_add(2 * r.imports_len as usize)?;
        self.u32s(&self.imports).get(s..e)
    }

    /// The imports of module `m`: (module index, flags: 1 importAll, 2 isExported, 4 isMeta).
    pub fn imports(&self, m: u32) -> Vec<(u32, u8)> {
        self.import_entries(m)
            .unwrap_or(&[])
            .as_chunks::<2>()
            .0
            .iter()
            .map(|c| (c[0], c[1] as u8))
            .collect()
    }

    /// The roots the database was built for.
    pub fn roots(&self) -> Vec<u32> {
        self.u32s(&self.roots).to_vec()
    }

    pub fn consts(&self) -> &[ConstRec] {
        format::records(self.sec(&self.consts)).unwrap_or(&[])
    }

    fn name_first(&self) -> &[u32] {
        self.u32s(&self.name_first)
    }

    /// The number of proofs: theorem records' `value` indices are below it, whether or not the
    /// proof store is present.
    pub fn num_proofs(&self) -> usize {
        self.proof_meta.count as usize
    }

    /// The blob of proof `i`. [`Error::NoProofs`] without a proof store (an interface-only
    /// database, or a companion proofs file not attached: spec 017 FR37).
    pub fn proof_blob(&self, i: u32) -> Result<ProofBytes<'_>> {
        self.proofs.as_ref().ok_or(Error::NoProofs)?.blob(i)
    }

    /// Decode the value of theorem record `c` into `t` (an overlay on [`Db::terms`]).
    /// [`Error::NoProofs`] without a proof store.
    pub fn load_proof<T: TermsMut>(&self, c: u32, t: &mut T) -> Result<ExprId> {
        let r = &self.consts()[c as usize];
        if r.kind != kind::THM {
            return Err(Error::Unsupported("not a theorem".into()));
        }
        proof::decode(&self.proof_blob(r.value)?, t, &self.terms.counts())
    }

    /// The `NameId` of a dotted name, if the database holds that name.
    pub fn name_id(&self, dotted: &str) -> Option<NameId> {
        let mut local = self.terms.local();
        let n = local.mk_name_from_dotted(dotted);
        (!n.is_local()).then_some(n)
    }

    /// The records of every constant named `n`, in module order.
    pub fn records_named(&self, n: NameId) -> Vec<u32> {
        let mut out = Vec::new();
        let Some(&first) = self.name_first().get(n.index()) else {
            return out;
        };
        let consts = self.consts();
        let mut i = first.wrapping_sub(1);
        while i != NONE && (i as usize) < consts.len() {
            out.push(i);
            i = consts[i as usize].next;
        }
        out
    }

    fn extra(&self, r: &ConstRec) -> &[u32] {
        let e = self.u32s(&self.extra);
        e.get(r.extra as usize..).unwrap_or(&[])
    }

    /// Constant record `c` as a `ConstantInfo`. A theorem's value is `ExprId::NONE`: load it
    /// with [`Db::load_proof`].
    pub fn constant(&self, c: u32) -> Result<CI> {
        let r = self.consts()[c as usize];
        let x = self.extra(&r);
        let mut pos = 0usize;
        let bad = || Error::Corrupt(format!("constant record {c}"));
        let mut next = || -> Result<u32> {
            let v = *x.get(pos).ok_or_else(bad)?;
            pos += 1;
            Ok(v)
        };
        let names = |next: &mut dyn FnMut() -> Result<u32>| -> Result<Vec<NameId>> {
            let n = next()?;
            (0..n).map(|_| Ok(NameId(next()?))).collect()
        };
        let level_params = names(&mut next)?;
        let cv = ConstantVal {
            name: NameId(r.name),
            level_params,
            ty: ExprId(r.ty),
        };
        let unsafe_ = r.flags & flag::UNSAFE != 0;
        Ok(match r.kind {
            kind::AXIOM => ConstantInfo::Axiom {
                cv,
                is_unsafe: unsafe_,
            },
            kind::DEFN => ConstantInfo::Defn {
                cv,
                value: ExprId(r.value),
                hints: match r.misc >> 2 {
                    0 => ReducibilityHints::Opaque,
                    1 => ReducibilityHints::Abbrev,
                    _ => ReducibilityHints::Regular(r.hints),
                },
                safety: match r.misc & 3 {
                    0 => DefinitionSafety::Unsafe,
                    1 => DefinitionSafety::Safe,
                    _ => DefinitionSafety::Partial,
                },
                all: names(&mut next)?,
            },
            kind::THM => ConstantInfo::Thm {
                cv,
                value: ExprId::NONE,
                all: names(&mut next)?,
            },
            kind::OPAQUE => ConstantInfo::Opaque {
                cv,
                value: ExprId(r.value),
                is_unsafe: unsafe_,
                all: names(&mut next)?,
            },
            kind::QUOT => ConstantInfo::Quot {
                cv,
                kind: match r.misc {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    _ => QuotKind::Ind,
                },
            },
            kind::INDUCT => {
                let num_params = u64::from(next()?);
                let num_indices = u64::from(next()?);
                let all = names(&mut next)?;
                let ctors = names(&mut next)?;
                ConstantInfo::Induct {
                    cv,
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    num_nested: u64::from(next()?),
                    is_rec: r.flags & flag::IS_REC != 0,
                    is_unsafe: unsafe_,
                    is_impredicative: r.flags & flag::IS_IMPREDICATIVE != 0,
                    is_k: r.flags & flag::IS_K != 0,
                    has_projections: r.flags & flag::HAS_PROJECTIONS != 0,
                    has_eta: r.flags & flag::HAS_ETA != 0,
                    has_large_elim: r.flags & flag::HAS_LARGE_ELIM != 0,
                }
            }
            kind::CTOR => ConstantInfo::Ctor {
                cv,
                induct: NameId(next()?),
                cidx: u64::from(next()?),
                num_params: u64::from(next()?),
                num_fields: u64::from(next()?),
                is_unsafe: unsafe_,
            },
            kind::REC => {
                let all = names(&mut next)?;
                let num_params = u64::from(next()?);
                let num_indices = u64::from(next()?);
                let num_motives = u64::from(next()?);
                let num_minors = u64::from(next()?);
                let n = next()?;
                let mut rules = Vec::with_capacity(n as usize);
                for _ in 0..n {
                    rules.push(RecursorRule {
                        ctor: NameId(next()?),
                        nfields: u64::from(next()?),
                        rhs: ExprId(next()?),
                    });
                }
                ConstantInfo::Rec {
                    cv,
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k: r.flags & flag::K != 0,
                    is_unsafe: unsafe_,
                }
            }
            k => return Err(Error::Corrupt(format!("constant kind {k}"))),
        })
    }

    /// The environment of a file whose imports are `roots` (module indices), as a
    /// non-`module` file imports them: every module of the closure with its private data.
    /// Modules are ordered as Lean's `importModulesCore` orders them. A source file imports
    /// `Init` before its own imports unless it is a `prelude`: pass it first.
    pub fn env(&self, roots: &[u32]) -> Env {
        let n = self.modules().len();
        let mut pos = vec![NONE; n];
        let mut seen = vec![false; n];
        let mut order = Vec::new();
        // A module, its imports (index, flags) and the next one to visit.
        type Frame = (u32, Vec<(u32, u8)>, usize);
        let mut stack: Vec<Frame> = Vec::new();
        let mut pending = roots.iter();
        loop {
            let next = if let Some((_, imports, i)) = stack.last_mut() {
                if *i < imports.len() {
                    *i += 1;
                    Some(imports[*i - 1].0)
                } else {
                    let (m, _, _) = stack.pop().unwrap();
                    pos[m as usize] = order.len() as u32;
                    order.push(m);
                    continue;
                }
            } else {
                match pending.next() {
                    Some(&r) => Some(r),
                    None => break,
                }
            };
            let Some(m) = next else { continue };
            if seen[m as usize] {
                continue;
            }
            seen[m as usize] = true;
            stack.push((m, self.imports(m), 0));
        }
        Env { order, pos }
    }

    /// Check every reference of the database: term store ids, record ids, proof offsets.
    pub fn validate(&self) -> Result<()> {
        self.terms.validate().map_err(Error::Corrupt)?;
        self.validate_records()
    }

    /// spec 003 FR14, FR18: every id and range the database's tables hold, checked against what
    /// it points into (another table, or the term store's names, strings, natural numbers and
    /// expressions), so that no accessor reads past a table, loops or panics on a damaged or
    /// crafted file. [`Db::from_backing`] runs it (the term store checked itself when it opened).
    fn validate_records(&self) -> Result<()> {
        use check::within;
        let c = self.terms.counts();
        let corrupt = |what: String| Err(Error::Corrupt(what));
        let name = |n: u32| n < c.names;
        let opt_name = |n: u32| n == NONE || n < c.names;
        let expr = |e: u32| e < c.exprs;
        let modules = self.modules();
        let consts = self.consts();
        let nmods = modules.len() as u32;
        for (m, r) in modules.iter().enumerate() {
            if !name(r.name) || !within(r.consts_off, r.consts_len, consts.len()) {
                return corrupt(format!("module record {m}"));
            }
            let entries = self.import_entries(m as u32).ok_or_else(|| {
                Error::Corrupt(format!("module {m}'s imports run past the imports table"))
            })?;
            if let Some(e) = entries.as_chunks::<2>().0.iter().find(|e| e[0] >= nmods) {
                return corrupt(format!("module {m} imports {}", e[0]));
            }
        }
        if let Some(r) = self.roots().into_iter().find(|&r| r >= nmods) {
            return corrupt(format!("root module {r}"));
        }
        for (i, r) in consts.iter().enumerate() {
            // A record's next record of the same name comes after it (so every chain ends).
            let ok = name(r.name)
                && r.module < nmods
                && expr(r.ty)
                && (r.next == NONE || (r.next as usize > i && (r.next as usize) < consts.len()));
            let value_ok = match r.kind {
                kind::DEFN | kind::OPAQUE => expr(r.value),
                kind::THM => (r.value as usize) < self.num_proofs(),
                _ => true,
            };
            if !ok || !value_ok || !check::constant_refs(&self.constant(i as u32)?, &c) {
                return corrupt(format!("constant record {i}"));
            }
        }
        let inst = self.instances();
        check::keys(inst.keys, &c, "instance")?;
        check::trie(&inst.trie, inst.entries.len(), |_| true, &c, "instance")?;
        for (e, r) in inst.entries.iter().enumerate() {
            if r.module >= nmods
                || !expr(r.val)
                || !opt_name(r.global_name)
                || !opt_name(r.scoped)
                || !within(r.keys, r.nkeys, inst.keys.len())
                || !within(r.synth, r.nsynth, inst.synth.len())
            {
                return corrupt(format!("instance entry {e}"));
            }
        }
        for (i, d) in inst.defaults.iter().enumerate() {
            if d.module >= nmods || !name(d.class_name) || !name(d.instance_name) {
                return corrupt(format!("default instance entry {i}"));
            }
        }
        let simp = self.simp();
        check::keys(simp.keys, &c, "simp")?;
        // The tries' values are theorems, whose proofs the trie's readers compare.
        let thm = |e: u32| simp.entries[e as usize].kind == format::simp_kind::THM;
        check::trie(&simp.tries(), simp.entries.len(), thm, &c, "simp")?;
        for (s, r) in simp.sets.iter().enumerate() {
            if !name(r.name)
                || !within(r.first, r.count, simp.entries.len())
                || !within(r.pre_roots, r.npre, simp.roots.len())
                || !within(r.post_roots, r.npost, simp.roots.len())
            {
                return corrupt(format!("simp set {s}"));
            }
        }
        for (e, r) in simp.entries.iter().enumerate() {
            if r.set as usize >= simp.sets.len()
                || r.module >= nmods
                || (r.kind == format::simp_kind::THM && !expr(r.proof))
                || !name(r.name)
                || !opt_name(r.scoped)
                || !within(r.keys, r.nkeys, simp.keys.len())
                || !within(r.extra, r.nextra, simp.extra.len())
            {
                return corrupt(format!("simp entry {e}"));
            }
        }
        // A theorem's universe parameters, a `toUnfoldThms` entry's theorems: names.
        if let Some(i) = simp.extra.iter().position(|&n| !name(n)) {
            return corrupt(format!("simp extra word {i}"));
        }
        if self.fp_tables().names.len() != c.names as usize {
            return corrupt("the name fingerprints".into());
        }
        let const_fps: &[u128] = format::records(self.sec(&self.fp[3])).unwrap_or(&[]);
        if const_fps.len() != 2 * consts.len() {
            return corrupt("the constant fingerprints".into());
        }
        let ext_names = self.u32s(&self.ext[0]);
        if let Some(i) = ext_names.iter().position(|&n| !name(n)) {
            return corrupt(format!("extension name {i}"));
        }
        let ext_mods = self.u32s(&self.ext[1]);
        let arrays: &[format::ExtArrayRec] = format::records(self.sec(&self.ext[2])).unwrap_or(&[]);
        if ext_mods.len() != 2 * modules.len() {
            return corrupt("the extension arrays of the modules".into());
        }
        for (m, w) in ext_mods.as_chunks::<2>().0.iter().enumerate() {
            if !within(w[0], w[1], arrays.len()) {
                return corrupt(format!("module {m}'s extension arrays"));
            }
        }
        if let Some(i) = arrays
            .iter()
            .position(|a| a.ext as usize >= ext_names.len())
        {
            return corrupt(format!("extension array {i}"));
        }
        Ok(())
    }
}

/// An environment: the modules a file imports, in Lean's order.
pub struct Env {
    pub order: Vec<u32>,
    pos: Vec<u32>,
}

impl Env {
    pub fn contains(&self, m: u32) -> bool {
        self.pos.get(m as usize).is_some_and(|&p| p != NONE)
    }

    /// The position of module `m` in the environment's order.
    pub fn position(&self, m: u32) -> Option<u32> {
        self.pos.get(m as usize).copied().filter(|&p| p != NONE)
    }

    /// The constant record `name` resolves to (the private data of every module), resolving
    /// duplicates as Lean's `finalizeImport` does. `Err` if Lean would reject the import.
    pub fn find(&self, db: &Db, name: NameId) -> Result<Option<u32>> {
        let consts = db.consts();
        let mut cands: Vec<u32> = db
            .records_named(name)
            .into_iter()
            .filter(|&c| {
                let r = &consts[c as usize];
                r.vis & vis::PRIVATE != 0 && self.contains(r.module)
            })
            .collect();
        cands.sort_by_key(|&c| self.pos[consts[c as usize].module as usize]);
        let mut cur: Option<u32> = None;
        for c in cands {
            cur = match cur {
                None => Some(c),
                Some(p) => {
                    if subsumes(db, c, p)? {
                        Some(c)
                    } else if subsumes(db, p, c)? {
                        Some(p)
                    } else {
                        return Err(Error::Unsupported(format!(
                            "environment already contains '{}' from {}",
                            db.terms.name_to_string(name),
                            db.module_name(consts[p as usize].module)
                        )));
                    }
                }
            }
        }
        Ok(cur)
    }
}

/// Port of `subsumesInfo` (lean4 `src/Lean/Environment.lean`) on database records.
fn subsumes(db: &Db, c1: u32, c2: u32) -> Result<bool> {
    let (r1, r2) = (db.consts()[c1 as usize], db.consts()[c2 as usize]);
    let (i1, i2) = (db.constant(c1)?, db.constant(c2)?);
    let t = db.terms();
    if r1.name != r2.name
        || !alpha_eq(t, ExprId(r1.ty), ExprId(r2.ty))
        || i1.cv().level_params != i2.cv().level_params
    {
        return Ok(false);
    }
    Ok(match (&i1, &i2) {
        (ConstantInfo::Thm { all: a1, .. }, ConstantInfo::Thm { all: a2, .. }) => a1 == a2,
        (ConstantInfo::Thm { all, .. }, ConstantInfo::Axiom { cv, is_unsafe }) => {
            all.as_slice() == [cv.name] && !is_unsafe
        }
        (ConstantInfo::Axiom { is_unsafe: u1, .. }, ConstantInfo::Axiom { is_unsafe: u2, .. }) => {
            u1 == u2 && is_prop_cheap(db, ExprId(r1.ty))?
        }
        _ => false,
    })
}

/// `subsumesInfo.isPropCheap`, looking the head constant up among all records (Lean uses the
/// constants imported so far; the head of a realizable theorem's type always comes earlier).
fn is_prop_cheap(db: &Db, ty: ExprId) -> Result<bool> {
    let t = db.terms();
    let mut ty = ty;
    while let ExprView::Pi(_, _, body, _) = t.expr_view(ty) {
        ty = body;
    }
    let f = t.app_head(ty);
    let nargs = t.app_num_args(ty);
    let ExprView::Const(n, _) = t.expr_view(f) else {
        return Ok(false);
    };
    let Some(&c) = db.records_named(n).first() else {
        return Ok(false);
    };
    let mut p = ExprId(db.consts()[c as usize].ty);
    for _ in 0..nargs {
        match t.expr_view(p) {
            ExprView::Pi(_, _, body, _) => p = body,
            _ => return Ok(false),
        }
    }
    Ok(matches!(t.expr_view(p), ExprView::Sort(l) if t.level_view(l) == LevelView::Zero))
}

/// Lean's `Expr.eqv`: structural equality ignoring binder names and binder infos.
pub fn alpha_eq<T: Terms>(t: &T, a: ExprId, b: ExprId) -> bool {
    let mut seen: FxHashSet<(u32, u32)> = FxHashSet::default();
    let mut stack = vec![(a, b)];
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x.0, y.0)) {
            continue;
        }
        let same = match (t.expr_view(x), t.expr_view(y)) {
            (ExprView::App(f1, a1), ExprView::App(f2, a2)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
                true
            }
            (ExprView::Lam(_, t1, b1, _), ExprView::Lam(_, t2, b2, _))
            | (ExprView::Pi(_, t1, b1, _), ExprView::Pi(_, t2, b2, _)) => {
                stack.push((t1, t2));
                stack.push((b1, b2));
                true
            }
            (ExprView::Let(_, t1, v1, b1, d1), ExprView::Let(_, t2, v2, b2, d2)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
                d1 == d2
            }
            (ExprView::MData(m1, e1), ExprView::MData(m2, e2)) => {
                stack.push((e1, e2));
                t.mdata(m1) == t.mdata(m2)
            }
            (ExprView::Proj(s1, i1, e1), ExprView::Proj(s2, i2, e2)) => {
                stack.push((e1, e2));
                s1 == s2 && i1 == i2
            }
            (ExprView::NatBig(n1), ExprView::NatBig(n2)) => t.nat(n1) == t.nat(n2),
            (ExprView::Str(s1), ExprView::Str(s2)) => t.str(s1) == t.str(s2),
            (v1, v2) => v1 == v2,
        };
        if !same {
            return false;
        }
    }
    true
}

/// Statistics of an open database.
pub fn summary(db: &Db) -> String {
    let c = db.terms().counts();
    let mut kinds = FxHashMap::default();
    for r in db.consts() {
        *kinds.entry(r.kind).or_insert(0usize) += 1;
    }
    let mut ks: Vec<_> = kinds.into_iter().collect();
    ks.sort();
    format!(
        "Lean {} ({}): {} modules, {} constant records {:?}, {} proofs; terms: {} names, {} strings, {} levels, {} level lists, {} exprs, {} big nats, {} mdata, {} syntax",
        db.lean_version,
        db.githash,
        db.modules().len(),
        db.consts().len(),
        ks,
        db.num_proofs(),
        c.names,
        c.strs,
        c.levels,
        c.level_lists,
        c.exprs,
        c.nats,
        c.mdatas,
        c.syntaxes
    )
}

/// The instance index of a database (`Lean.Meta.instanceExtension` and
/// `Lean.Meta.defaultInstanceExtension`).
pub struct InstanceIndex<'a> {
    db: &'a Db,
    pub entries: &'a [format::InstRec],
    keys: &'a [dtree::KeyRec],
    synth: &'a [u32],
    pub trie: dtree::Trie<'a>,
    pub defaults: &'a [format::DefaultRec],
}

impl Db {
    /// The instance index.
    pub fn instances(&self) -> InstanceIndex<'_> {
        let s = |i: usize| self.sec(&self.inst[i]);
        InstanceIndex {
            db: self,
            entries: format::records(s(0)).unwrap_or(&[]),
            keys: format::records(s(1)).unwrap_or(&[]),
            synth: format::records(s(2)).unwrap_or(&[]),
            trie: dtree::Trie {
                nodes: format::records(s(3)).unwrap_or(&[]),
                children: format::records(s(4)).unwrap_or(&[]),
                values: format::records(s(5)).unwrap_or(&[]),
                mods: format::records(s(6)).unwrap_or(&[]),
                roots: format::records(s(7)).unwrap_or(&[]),
            },
            defaults: format::records(s(8)).unwrap_or(&[]),
        }
    }
}

/// `String.quote`.
fn lean_quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c if (c as u32) <= 31 || c == '\x7f' => {
                out.push_str(&format!("\\x{:x}{:x}", c as u32 / 16, c as u32 % 16))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl InstanceIndex<'_> {
    pub fn keys(&self, e: u32) -> &[dtree::KeyRec] {
        let r = &self.entries[e as usize];
        &self.keys[r.keys as usize..][..r.nkeys as usize]
    }

    pub fn synth_order(&self, e: u32) -> &[u32] {
        let r = &self.entries[e as usize];
        &self.synth[r.synth as usize..][..r.nsynth as usize]
    }

    /// Where entry `e` is inserted in the environment (module position, entry position), or
    /// `None` if the environment does not see it (private data of every module).
    pub fn order(&self, env: &Env, e: u32) -> Option<(u32, u32)> {
        let r = &self.entries[e as usize];
        Some((env.position(r.module)?, r.index))
    }

    /// The global entries of the environment, in insertion order.
    pub fn global_entries(&self, env: &Env) -> Vec<u32> {
        let mut v: Vec<(u32, u32, u32)> = (0..self.entries.len() as u32)
            .filter(|&e| self.entries[e as usize].scoped == NONE)
            .filter_map(|e| self.order(env, e).map(|(p, i)| (p, i, e)))
            .collect();
        v.sort_unstable();
        v.into_iter().map(|x| x.2).collect()
    }

    /// The roots of the environment's tree, in `PersistentHashMap.foldl` order.
    pub fn roots(&self, env: &Env) -> Vec<u32> {
        let by_key: FxHashMap<dtree::KeyRec, u32> = self
            .trie
            .roots
            .iter()
            .map(|&n| (self.trie.nodes[n as usize].key, n))
            .collect();
        let first = self
            .global_entries(env)
            .into_iter()
            .filter_map(|e| self.keys(e).first().and_then(|k| by_key.get(k)).copied());
        self.trie.roots(self.db.terms(), first)
    }

    /// The values of node `n` in the environment (`insertVal`: an entry with an equal `val`
    /// replaces the earlier one in place).
    pub fn values(&self, n: u32, env: &Env) -> Vec<u32> {
        let t = self.db.terms();
        self.trie.values(
            n,
            env,
            |e| self.order(env, e),
            |a, b| {
                alpha_eq(
                    t,
                    ExprId(self.entries[a as usize].val),
                    ExprId(self.entries[b as usize].val),
                )
            },
        )
    }

    /// The text of a key, as the instance-tree oracle prints it.
    pub fn key_string(&self, k: &dtree::KeyRec) -> String {
        let t = self.db.terms();
        let name = |n: u32| t.name_to_string(NameId(n));
        match k.kind {
            dtree::K_STAR => "*".into(),
            dtree::K_OTHER => "◾".into(),
            dtree::K_ARROW => "∀".into(),
            dtree::K_LIT => match k.lit {
                0 => format!("#{}", u64::from(k.a) | u64::from(k.b) << 32),
                1 => format!("#{}", t.nat(slean_term::NatId(k.a))),
                2 => lean_quote(t.str(slean_term::StrId(k.a))),
                _ => {
                    let bs = t.bytes(slean_term::BytesId(k.a));
                    let mut s = String::from("b\"");
                    for &b in bs {
                        match b {
                            b'"' => s.push_str("\\\""),
                            b'\\' => s.push_str("\\\\"),
                            b'\n' => s.push_str("\\n"),
                            b'\t' => s.push_str("\\t"),
                            b'\r' => s.push_str("\\r"),
                            0x20..=0x7E => s.push(b as char),
                            _ => s.push_str(&format!("\\x{b:02x}")),
                        }
                    }
                    s.push('"');
                    s
                }
            },
            dtree::K_CONST => format!("{}/{}", name(k.a), k.b),
            dtree::K_FVAR => format!("fvar:{}/{}", name(k.a), k.b),
            _ => format!("{}.{}/{}", name(k.a), k.b, k.c),
        }
    }

    /// The environment's instance tree in the oracle's format: one line per node, depth-first
    /// (roots in fold order, children in array order), `key [name@priority, ...]`.
    pub fn dump(&self, env: &Env, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let t = self.db.terms();
        let mut stack: Vec<(u32, usize)> =
            self.roots(env).into_iter().rev().map(|n| (n, 0)).collect();
        while let Some((n, depth)) = stack.pop() {
            let vals: Vec<String> = self
                .values(n, env)
                .iter()
                .map(|&e| {
                    let r = &self.entries[e as usize];
                    let g = if r.global_name == NONE {
                        "_".to_string()
                    } else {
                        t.name_to_string(NameId(r.global_name))
                    };
                    format!("{g}@{}", r.priority)
                })
                .collect();
            writeln!(
                out,
                "{}{} [{}]",
                " ".repeat(depth),
                self.key_string(&self.trie.nodes[n as usize].key),
                vals.join(", ")
            )?;
            for c in self.trie.children(n, env).into_iter().rev() {
                stack.push((c, depth + 1));
            }
        }
        Ok(())
    }
}

/// The simp sets of a database (extensions of `SimpEntry`s, e.g. `Lean.Meta.simpExtension`).
pub struct SimpIndex<'a> {
    db: &'a Db,
    pub sets: &'a [format::SimpSetRec],
    pub entries: &'a [format::SimpRec],
    keys: &'a [dtree::KeyRec],
    extra: &'a [u32],
    nodes: &'a [dtree::NodeRec],
    children: &'a [u32],
    values: &'a [u32],
    mods: &'a [u32],
    roots: &'a [u32],
}

impl Db {
    /// The simp sets.
    pub fn simp(&self) -> SimpIndex<'_> {
        let s = |i: usize| self.sec(&self.simp[i]);
        SimpIndex {
            db: self,
            sets: format::records(s(0)).unwrap_or(&[]),
            entries: format::records(s(1)).unwrap_or(&[]),
            keys: format::records(s(2)).unwrap_or(&[]),
            extra: format::records(s(3)).unwrap_or(&[]),
            nodes: format::records(s(4)).unwrap_or(&[]),
            children: format::records(s(5)).unwrap_or(&[]),
            values: format::records(s(6)).unwrap_or(&[]),
            mods: format::records(s(7)).unwrap_or(&[]),
            roots: format::records(s(8)).unwrap_or(&[]),
        }
    }
}

impl<'a> SimpIndex<'a> {
    /// The set named `name` (its extension's name).
    pub fn set(&self, name: &str) -> Option<u32> {
        let n = self.db.name_id(name)?;
        self.sets
            .iter()
            .position(|s| s.name == n.0)
            .map(|i| i as u32)
    }

    /// The arrays every set's tries share, with every set's roots.
    fn tries(&self) -> dtree::Trie<'a> {
        dtree::Trie {
            nodes: self.nodes,
            children: self.children,
            values: self.values,
            mods: self.mods,
            roots: self.roots,
        }
    }

    /// The pre (`post = false`) or post trie of set `s`.
    pub fn trie(&self, s: u32, post: bool) -> dtree::Trie<'a> {
        let r = &self.sets[s as usize];
        let (a, n) = if post {
            (r.post_roots, r.npost)
        } else {
            (r.pre_roots, r.npre)
        };
        dtree::Trie {
            nodes: self.nodes,
            children: self.children,
            values: self.values,
            mods: self.mods,
            roots: &self.roots[a as usize..][..n as usize],
        }
    }

    pub fn keys(&self, e: u32) -> &[dtree::KeyRec] {
        let r = &self.entries[e as usize];
        &self.keys[r.keys as usize..][..r.nkeys as usize]
    }

    /// Universe parameters of a theorem, or the theorems of a `toUnfoldThms` entry.
    pub fn extra(&self, e: u32) -> &[u32] {
        let r = &self.entries[e as usize];
        &self.extra[r.extra as usize..][..r.nextra as usize]
    }

    fn order(&self, env: &Env, e: u32) -> Option<(u32, u32)> {
        let r = &self.entries[e as usize];
        Some((env.position(r.module)?, r.index))
    }

    /// The entries of set `s` in the environment, in insertion order.
    pub fn set_entries(&self, s: u32, env: &Env) -> Vec<u32> {
        let r = &self.sets[s as usize];
        let mut v: Vec<(u32, u32, u32)> = (r.first..r.first + r.count)
            .filter_map(|e| self.order(env, e).map(|(p, i)| (p, i, e)))
            .collect();
        v.sort_unstable();
        v.into_iter().map(|x| x.2).collect()
    }

    /// The roots of a trie of set `s` in the environment, in `PersistentHashMap.foldl` order.
    pub fn roots(&self, s: u32, post: bool, env: &Env) -> Vec<u32> {
        let trie = self.trie(s, post);
        let by_key: FxHashMap<dtree::KeyRec, u32> = trie
            .roots
            .iter()
            .map(|&n| (trie.nodes[n as usize].key, n))
            .collect();
        let inserted = self
            .set_entries(s, env)
            .into_iter()
            .filter(|&e| {
                let r = &self.entries[e as usize];
                r.kind == format::simp_kind::THM
                    && r.scoped == NONE
                    && (r.flags & format::simp_flag::POST != 0) == post
            })
            .filter_map(|e| self.keys(e).first().and_then(|k| by_key.get(k)).copied());
        trie.roots(self.db.terms(), inserted)
    }

    /// The values of node `n` in the environment (`insertVal` with `==` on proofs).
    pub fn values(&self, s: u32, post: bool, n: u32, env: &Env) -> Vec<u32> {
        let t = self.db.terms();
        self.trie(s, post).values(
            n,
            env,
            |e| self.order(env, e),
            |a, b| {
                alpha_eq(
                    t,
                    ExprId(self.entries[a as usize].proof),
                    ExprId(self.entries[b as usize].proof),
                )
            },
        )
    }

    /// Both tries of set `s` in the oracle's format (`PRE`, then `POST`; values
    /// `origin@priority`).
    pub fn dump(&self, s: u32, env: &Env, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let t = self.db.terms();
        let keys = self.db.instances();
        for post in [false, true] {
            writeln!(out, "{}", if post { "POST" } else { "PRE" })?;
            let trie = self.trie(s, post);
            let mut stack: Vec<(u32, usize)> = self
                .roots(s, post, env)
                .into_iter()
                .rev()
                .map(|n| (n, 0))
                .collect();
            while let Some((n, depth)) = stack.pop() {
                let vals: Vec<String> = self
                    .values(s, post, n, env)
                    .iter()
                    .map(|&e| {
                        let r = &self.entries[e as usize];
                        format!("{}@{}", t.name_to_string(NameId(r.name)), r.priority)
                    })
                    .collect();
                writeln!(
                    out,
                    "{}{} [{}]",
                    " ".repeat(depth),
                    keys.key_string(&trie.nodes[n as usize].key),
                    vals.join(", ")
                )?;
                for c in trie.children(n, env).into_iter().rev() {
                    stack.push((c, depth + 1));
                }
            }
        }
        Ok(())
    }
}

impl Db {
    /// The fingerprint serialization version the database was built with.
    pub fn fp_version(&self) -> u32 {
        // A section too short to hold one (a damaged database) reads as version 0, which no build
        // writes.
        let b = self.sec(&self.fp[4]);
        b.first_chunk::<4>().map_or(0, |w| u32::from_le_bytes(*w))
    }

    /// Fingerprints of every name, level and expression of the term store, by id.
    pub fn fp_tables(&self) -> fp::FpTables<'_> {
        fp::FpTables {
            names: format::records(self.sec(&self.fp[0])).unwrap_or(&[]),
            levels: format::records(self.sec(&self.fp[1])).unwrap_or(&[]),
            exprs: format::records(self.sec(&self.fp[2])).unwrap_or(&[]),
        }
    }

    /// The interface and body fingerprints of constant record `c` (body 0: no body).
    pub fn const_fps(&self, c: u32) -> (fp::Fp, fp::Fp) {
        let v: &[u128] = format::records(self.sec(&self.fp[3])).unwrap_or(&[]);
        (v[2 * c as usize], v[2 * c as usize + 1])
    }
}

impl Db {
    /// The extensions with entries in module `m` (its private part), with their entry
    /// fingerprints.
    pub fn ext_arrays(&self, m: u32) -> &[format::ExtArrayRec] {
        let mods = self.u32s(&self.ext[1]);
        let arrays: &[format::ExtArrayRec] = format::records(self.sec(&self.ext[2])).unwrap_or(&[]);
        let (first, n) = (
            mods[2 * m as usize] as usize,
            mods[2 * m as usize + 1] as usize,
        );
        &arrays[first..first + n]
    }

    /// The name of extension `i` of `ExtArrayRec::ext`.
    pub fn ext_name(&self, i: u32) -> NameId {
        NameId(self.u32s(&self.ext[0])[i as usize])
    }

    /// The fingerprints of the entries of an extension array, in order: stored for the extensions
    /// the indexes are built from (instances, simp sets), empty for any other (whose array has its
    /// `hash` only; spec 017 FR33).
    pub fn ext_entry_fps(&self, a: &format::ExtArrayRec) -> &[fp::Fp] {
        if a.first == NONE {
            return &[];
        }
        let v: &[u128] = format::records(self.sec(&self.ext[3])).unwrap_or(&[]);
        v.get(a.first as usize..(a.first as usize).saturating_add(a.count as usize))
            .unwrap_or(&[])
    }
}

impl Db {
    /// For each module, the fingerprints of its entries of extension `ext` (empty when it has
    /// none).
    pub fn ext_entry_fps_by_module(&self, ext: NameId) -> Vec<&[fp::Fp]> {
        (0..self.modules().len() as u32)
            .map(|m| {
                self.ext_arrays(m)
                    .iter()
                    .find(|a| self.ext_name(a.ext) == ext)
                    .map_or(&[][..], |a| self.ext_entry_fps(a))
            })
            .collect()
    }
}

impl InstanceIndex<'_> {
    /// Merkle fingerprints of the environment's instance tree; values are the instance entries'
    /// fingerprints (`Db::ext_arrays`).
    pub fn merkle(&self, env: &Env) -> dtree::Merkle {
        let db = self.db;
        let names = db.fp_tables().names;
        let t = db.terms();
        let by_module = db
            .name_id("Lean.Meta.instanceExtension")
            .map(|n| db.ext_entry_fps_by_module(n))
            .unwrap_or_default();
        let roots = self.roots(env);
        self.trie.merkle(
            env,
            &roots,
            |k| fp::key_fp(t, names, k),
            |n| self.values(n, env),
            |e| {
                let r = &self.entries[e as usize];
                by_module
                    .get(r.module as usize)
                    .and_then(|a| a.get(r.index as usize))
                    .copied()
                    .unwrap_or_default()
            },
        )
    }
}

impl SimpIndex<'_> {
    /// Merkle fingerprints of the environment's pre (`post = false`) or post tree of set `s`;
    /// values are the simp entries' fingerprints (`Db::ext_arrays`).
    pub fn merkle(&self, s: u32, post: bool, env: &Env) -> dtree::Merkle {
        let db = self.db;
        let names = db.fp_tables().names;
        let t = db.terms();
        let by_module = db.ext_entry_fps_by_module(NameId(self.sets[s as usize].name));
        let roots = self.roots(s, post, env);
        self.trie(s, post).merkle(
            env,
            &roots,
            |k| fp::key_fp(t, names, k),
            |n| self.values(s, post, n, env),
            |e| {
                let r = &self.entries[e as usize];
                by_module
                    .get(r.module as usize)
                    .and_then(|a| a.get(r.index as usize))
                    .copied()
                    .unwrap_or_default()
            },
        )
    }
}
