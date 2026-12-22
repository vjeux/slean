//! spec 043 phase 3 (FR13–FR17): `lake build`'s cut-off across files. A module whose build trace
//! changed only through its imports keeps its outputs, without being elaborated again, when none
//! of what its last build read of its imports' state (FR13, slean-record's import reads) is
//! what their rebuild changed (FR14, the import delta: the difference between an import's exports
//! before and after).
//!
//! A `lean` run Lake gives a directory ([`VAR`]) sinks the reads (begun by [`begin`] before the
//! header is processed: the import itself evaluates declarations) and leaves two files there when
//! it succeeds ([`finish`]): `reads`, what the run read of its imports' state with the text it
//! elaborated, and `exports`, the digest of what its importers can read of it ([`ExportDigest`]:
//! each constant's kind, interface and whole value, each extension's entries, its imports).
//! Lake (slean-lake's `build::cutoff`) diffs an import's exports before and after its rebuild
//! ([`delta`]) and decides with [`conflict`].

use crate::reuse::fast::Changed;
use lean_obj::{Obj, Value};
use lean_types::ProdApi as _;
use lean_types::lean::declaration::ConstantInfo;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_record::import_reads::{ImportReads, ReadsList};
use slean_record::{ConstPart, Fp, Read, keyed};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// Set (to `1`) by Lake for a module's `lean`: the run leaves its reads and exports in the
/// module's directory ([`module_dir`]). A flag, not the directory: Lake's trace logs the command
/// with its variables, the same in every build of the module whatever the cache's home.
pub const VAR: &str = "SLEAN_INTERNAL_IMPORT_READS";

/// Whether Lake asked the bound session's run for its reads and exports (spec 044 FR8: a
/// session's own variable first, as a Lake worker runs several modules' `lean` in one process).
fn requested() -> bool {
    if let Some(v) = slean_rt::session::env_var(VAR) {
        return v.is_some_and(|v| !v.is_empty());
    }
    std::env::var_os(VAR).is_some_and(|v| !v.is_empty())
}

/// The cache directory of the module whose source is `lean_file`: `$XDG_CACHE_HOME/slean/xfile/`
/// and the fingerprint of the file's canonical path (Lake's `build::cutoff` keeps its own files
/// for the module there too).
pub fn module_dir(lean_file: &str) -> Option<PathBuf> {
    let canonical = std::fs::canonicalize(lean_file).ok()?;
    let fp = text_fp(canonical.to_string_lossy().as_bytes());
    Some(slean_base::cache_dir("xfile")?.join(format!("{fp:032x}")))
}

/// The bound session's run's directory, while it sinks its reads.
static DIR: lean_obj::session::SessionLocal<Mutex<Option<PathBuf>>> =
    lean_obj::session::SessionLocal::new();

fn dir() -> Option<PathBuf> {
    DIR.get().lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// The run's exports digest, computed while its `.olean` is written ([`note_exports`]), until
/// [`finish`] writes it.
static EXPORTS: lean_obj::session::SessionLocal<Mutex<Option<ExportDigest>>> =
    lean_obj::session::SessionLocal::new();

/// Starts sinking the reads of its imports' state of this run of `lean_file` when Lake asked for
/// them ([`VAR`]).
pub fn begin(lean_file: &str) {
    *DIR.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    *EXPORTS.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    if !requested() {
        return;
    }
    let Some(d) = module_dir(lean_file) else {
        return;
    };
    *DIR.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(d);
    crate::reuse::batch::install_effect_hook();
    slean_record::import_reads::start();
}

/// Whether this run sinks its reads for Lake.
pub fn sinking() -> bool {
    dir().is_some()
}

/// The text of the module, as the `reads` file keeps its fingerprint.
pub fn text_fp(text: &[u8]) -> Fp {
    slean_record::fp_bytes(text)
}

/// Ends the run's reads: with `text` (the module's source) when it succeeded, writes `reads` and
/// `exports` in the run's directory (each under a temporary name, renamed into place); a failed
/// run, or one that wrote no `.olean`, leaves the directory as it was.
pub fn finish(text: Option<&[u8]>) {
    let Some(dir) = DIR.get().lock().unwrap_or_else(|e| e.into_inner()).take() else {
        return;
    };
    let reads = slean_record::import_reads::take();
    let exports = EXPORTS
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take();
    let (Some(text), Some(reads), Some(exports)) = (text, reads, exports) else {
        return;
    };
    let mut r = Vec::new();
    r.extend_from_slice(READS_MAGIC);
    r.extend_from_slice(&text_fp(text).to_le_bytes());
    r.extend_from_slice(&reads.encode());
    if std::fs::create_dir_all(&dir).is_err() {
        return;
    }
    let _ = write_atomically(&dir.join(READS_FILE), &r);
    let _ = write_atomically(&dir.join(EXPORTS_FILE), &exports.encode());
    slean_base::logln!(
        "incr",
        "slean incr: cross-file reads {} ({}), exports {} constants {} extensions",
        reads.reads.len(),
        reads.poisoned.as_deref().unwrap_or("unpoisoned"),
        exports.consts.len(),
        exports.exts.len()
    );
}

fn write_atomically(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
    std::fs::write(&tmp, bytes)?;
    std::fs::rename(&tmp, path)
}

/// The reads file's name in the run's directory.
pub const READS_FILE: &str = "reads";
/// The exports file's name in the run's directory.
pub const EXPORTS_FILE: &str = "exports";

const READS_MAGIC: &[u8; 8] = b"SLNXRD02";
const EXPORTS_MAGIC: &[u8; 8] = b"SLNXEX04";

/// A `reads` file: the fingerprint of the text elaborated, and the reads.
pub fn read_reads(path: &Path) -> Option<(Fp, ReadsList)> {
    let b = std::fs::read(path).ok()?;
    let rest = b.strip_prefix(READS_MAGIC.as_slice())?;
    let (fp, rest) = rest.split_at_checked(16)?;
    Some((
        u128::from_le_bytes(fp.try_into().ok()?),
        ImportReads::decode_list(rest)?,
    ))
}

/// What a module's importers can read of it: each constant (by name) with the fingerprints of its
/// kind, its interface (universe parameters and type) and its whole value, each extension's
/// entries (by the extension's recording key) with the key a keyed read of it would look up
/// (`0` when its entries have none), and its imports.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExportDigest {
    pub imports: Fp,
    /// The entries of the extensions that change how an importer parses ([`parses`]): a change
    /// to them gives no delta to rely on (the parser's reads are not all recorded).
    pub parse: Fp,
    /// `(name, kind, interface, body)`, by name.
    pub consts: Vec<(Fp, Fp, Fp, Fp)>,
    /// `(extension, [(key, entry)])`, by extension, each extension's entries sorted.
    pub exts: Vec<(Fp, Vec<(Fp, Fp)>)>,
    /// The constants' and extensions' names, by fingerprint (what `SLEAN_LOG=incr` names a
    /// conflict by).
    pub ext_names: Vec<(Fp, String)>,
}

/// The node budget of a module's exports digest: past it a value has no digest and changes at
/// every build.
const DIGEST_BUDGET: usize = 1 << 30;

/// Extensions read by declaration name (spec 031 FR99's keyed reads), whose entries are keyed by
/// the name they start with; any other extension's entries have no key (a change to it conflicts
/// with any read of it).
fn keyed_by_decl(ext_name: &str) -> bool {
    !matches!(ext_name, "Lean.Parser.parserExtension")
}

/// Extensions whose change can change how an importer parses (tokens, syntax kinds, parser
/// categories and parsers: `notation`, `syntax`, `macro`, `declare_syntax_cat`): a change to one
/// conflicts with every importer, whatever it read.
pub fn parses(ext_name: &str) -> bool {
    ext_name == "Lean.Parser.parserExtension"
}

impl ExportDigest {
    /// The digest of `data` (a `ModuleData`, the private level's: everything the module holds), and
    /// of `ir` for a module of the module system: its IR's data, where the bodies of its functions
    /// are, which `data` leaves out of the ones it exports.
    pub fn of_module_data(
        data: &lean_types::lean::environment::ModuleData,
        ir: Option<&lean_types::lean::environment::ModuleData>,
    ) -> ExportDigest {
        use lean_types::lean::environment::ModuleDataApi as _;
        let mut walk = lean_obj::graph::Walk::new(DIGEST_BUDGET).in_memory();
        let mut unknown = 0u128;
        let mut fp = |o: &Obj| {
            walk.fingerprint(o).unwrap_or_else(|| {
                // Past the budget: a digest no other build produces.
                unknown += 1;
                slean_record::fp_bytes(
                    format!("{}:{}:{unknown}", std::process::id(), o.addr()).as_bytes(),
                )
            })
        };
        let imports = fp(data.imports().as_obj());
        let mut name_list: Vec<(Fp, String)> = Vec::new();
        let mut consts: Vec<(Fp, Fp, Fp, Fp)> = data
            .constants()
            .iter()
            .map(|c: &ConstantInfo| {
                let v = crate::data::vocab::declaration::to_constant_val(c);
                use lean_types::lean::declaration::ConstantValApi as _;
                let name = keyed::name_fp(v.name());
                name_list.push((
                    name,
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        v.name().clone(),
                        true,
                    )
                    .as_str()
                    .to_string(),
                ));
                let kind = u128::from(c.as_obj().tag().unwrap_or(u8::MAX));
                let lps = fp(v.level_params().as_obj());
                let ty = fp(v.r#type().as_obj());
                let mut b = [0u8; 32];
                b[..16].copy_from_slice(&lps.to_le_bytes());
                b[16..].copy_from_slice(&ty.to_le_bytes());
                let interface = slean_record::fp_bytes(&b);
                let body = fp(c.as_obj());
                (name, kind, interface, body)
            })
            .collect();
        consts.sort_unstable();
        let names = ext_record_keys();
        let mut exts: Vec<(Fp, Vec<(Fp, Fp)>)> = Vec::new();
        let mut parse_bytes: Vec<u8> = Vec::new();
        let mut ext_names = name_list;
        let ir_entries = ir.map(|ir| ir.entries().clone());
        let all_entries = data.entries().iter();
        for e in all_entries.chain(ir_entries.iter().flat_map(|es| es.iter())) {
            let ext_name = slean_init::core_data::init::data::to_string::name::name_to_string(
                e.fst().clone(),
                true,
            )
            .as_str()
            .to_string();
            let key = names
                .get(&keyed::name_fp(e.fst()))
                .copied()
                .unwrap_or_else(|| keyed::name_fp(e.fst()));
            let keyed = keyed_by_decl(&ext_name);
            let mut es: Vec<(Fp, Fp)> = lean_obj::LArray::<Obj>::cast_ref(e.snd().as_obj())
                .iter()
                .map(|entry| {
                    let decl = decl_entry_key(key, entry);
                    let k = if keyed {
                        decl.unwrap_or_else(|| keyed::entry_key(entry))
                    } else {
                        0
                    };
                    (k, fp(entry))
                })
                .collect();
            es.sort_unstable();
            if parses(&ext_name) {
                for (_, v) in &es {
                    parse_bytes.extend_from_slice(&v.to_le_bytes());
                }
                // A parser's or a category's entry names its declaration only (`OLeanEntry`'s
                // `parser catName declName prio`, `category catName declName behavior`): the
                // declaration's value (a `ParserDescr`, its precedences) is the syntax too.
                for entry in lean_obj::LArray::<Obj>::cast_ref(e.snd().as_obj()).iter() {
                    if let Some(c) = entry.ctor()
                        && matches!(c.tag(), 2 | 3)
                        && c.num_objs() >= 2
                    {
                        let decl =
                            keyed::name_fp(lean_types::init::prelude::Name::cast_ref(c.field(1)));
                        if let Some(&(_, _, _, body)) = consts.iter().find(|x| x.0 == decl) {
                            parse_bytes.extend_from_slice(&body.to_le_bytes());
                        }
                    }
                }
            }
            ext_names.push((key, ext_name));
            match exts.iter_mut().find(|(k, _)| *k == key) {
                Some((_, known)) => {
                    known.append(&mut es);
                    known.sort_unstable();
                }
                None => exts.push((key, es)),
            }
        }
        exts.sort_unstable_by_key(|e| e.0);
        ext_names.sort();
        ExportDigest {
            imports,
            parse: slean_record::fp_bytes(&parse_bytes),
            consts,
            exts,
            ext_names,
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + self.consts.len() * 64);
        out.extend_from_slice(EXPORTS_MAGIC);
        out.extend_from_slice(&self.imports.to_le_bytes());
        out.extend_from_slice(&self.parse.to_le_bytes());
        out.extend_from_slice(&(self.consts.len() as u64).to_le_bytes());
        for (a, b, c, d) in &self.consts {
            for x in [a, b, c, d] {
                out.extend_from_slice(&x.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.exts.len() as u64).to_le_bytes());
        for (ext, es) in &self.exts {
            out.extend_from_slice(&ext.to_le_bytes());
            out.extend_from_slice(&(es.len() as u64).to_le_bytes());
            for (k, v) in es {
                out.extend_from_slice(&k.to_le_bytes());
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.ext_names.len() as u64).to_le_bytes());
        for (k, n) in &self.ext_names {
            out.extend_from_slice(&k.to_le_bytes());
            out.extend_from_slice(&(n.len() as u32).to_le_bytes());
            out.extend_from_slice(n.as_bytes());
        }
        out
    }

    pub fn decode(b: &[u8]) -> Option<ExportDigest> {
        let mut rest = b.strip_prefix(EXPORTS_MAGIC.as_slice())?;
        let u128_ = |r: &mut &[u8]| -> Option<u128> {
            let (x, t) = r.split_at_checked(16)?;
            *r = t;
            Some(u128::from_le_bytes(x.try_into().ok()?))
        };
        let u64_ = |r: &mut &[u8]| -> Option<u64> {
            let (x, t) = r.split_at_checked(8)?;
            *r = t;
            Some(u64::from_le_bytes(x.try_into().ok()?))
        };
        let imports = u128_(&mut rest)?;
        let parse = u128_(&mut rest)?;
        let n = u64_(&mut rest)?;
        let mut consts = Vec::with_capacity(n.min(1 << 20) as usize);
        for _ in 0..n {
            consts.push((
                u128_(&mut rest)?,
                u128_(&mut rest)?,
                u128_(&mut rest)?,
                u128_(&mut rest)?,
            ));
        }
        let n = u64_(&mut rest)?;
        let mut exts = Vec::with_capacity(n.min(1 << 16) as usize);
        for _ in 0..n {
            let ext = u128_(&mut rest)?;
            let m = u64_(&mut rest)?;
            let mut es = Vec::with_capacity(m.min(1 << 20) as usize);
            for _ in 0..m {
                es.push((u128_(&mut rest)?, u128_(&mut rest)?));
            }
            exts.push((ext, es));
        }
        let n = u64_(&mut rest)?;
        let mut ext_names = Vec::with_capacity(n.min(1 << 16) as usize);
        for _ in 0..n {
            let k = u128_(&mut rest)?;
            let (len, t) = rest.split_at_checked(4)?;
            let len = u32::from_le_bytes(len.try_into().ok()?) as usize;
            let (name, t) = t.split_at_checked(len)?;
            ext_names.push((k, std::str::from_utf8(name).ok()?.to_string()));
            rest = t;
        }
        rest.is_empty().then_some(ExportDigest {
            imports,
            parse,
            consts,
            exts,
            ext_names,
        })
    }
}

/// The recording key of each persistent extension (its `EnvExtension`'s name, as reads record
/// it), by the fingerprint of the name its `.olean` entries are listed under.
fn ext_record_keys() -> FxHashMap<Fp, Fp> {
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    let mut m = FxHashMap::default();
    for p in crate::env::module_data::persistent_env_extensions().iter() {
        let listed = keyed::name_fp(p.name());
        let recorded = keyed::ext_fp(&lean_types::compat::env_ext_name(p.to_env_extension()));
        m.insert(listed, recorded);
    }
    m
}

/// The key a read of an entry of the extension recorded as `ext` looks up when it is
/// `Lean.Compiler.LCNF.baseExt` or `monoExt`: their `Decl`s are read by the declaration's name
/// (compiler::lcnf::phase_ext's `record_key`), and start with its signature.
fn decl_entry_key(ext: Fp, entry: &Obj) -> Option<Fp> {
    use crate::lean_globals::lean::compiler::lcnf::phase_ext::{BASE_EXT, MONO_EXT};
    use lean_types::lean::compiler::lcnf::basic::{Decl, DeclApi as _, SignatureApi as _};
    use lean_types::lean::environment::{PersistentEnvExtensionApi as _, kinds};
    [BASE_EXT.get(), MONO_EXT.get()]
        .into_iter()
        .filter_map(|e| e.downcast::<kinds::PersistentEnvExtension<Obj, Obj, Obj>>())
        .any(|e| keyed::ext_fp(&lean_types::compat::env_ext_name(e.to_env_extension())) == ext)
        .then(|| keyed::name_fp(Decl::cast_ref(entry).to_signature().name()))
}

/// Saves the exports digest of the module being written ([`ExportDigest::of_module_data`]) for
/// [`finish`], when Lake asked for one.
pub fn note_exports(
    data: &lean_types::lean::environment::ModuleData,
    ir: Option<&lean_types::lean::environment::ModuleData>,
) {
    if dir().is_none() {
        return;
    }
    let d = slean_record::unrecorded(|| ExportDigest::of_module_data(data, ir));
    *EXPORTS.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(d);
}

/// What an import's rebuild changed of what its importers can read: `Err` with why when no
/// cut-off may rely on it.
pub fn delta(old: &ExportDigest, new: &ExportDigest) -> Result<Changed, String> {
    if old.imports != new.imports {
        return Err("its imports changed".into());
    }
    if old.parse != new.parse {
        return Err("its syntax changed (every importer parses again)".into());
    }
    let mut changed = Changed::default();
    for (k, n) in old.ext_names.iter().chain(&new.ext_names) {
        changed.names.insert(*k, n.clone());
    }
    let olds: FxHashMap<Fp, (Fp, Fp, Fp)> = old
        .consts
        .iter()
        .map(|&(n, k, i, b)| (n, (k, i, b)))
        .collect();
    let news: FxHashMap<Fp, (Fp, Fp, Fp)> = new
        .consts
        .iter()
        .map(|&(n, k, i, b)| (n, (k, i, b)))
        .collect();
    for (n, o) in &olds {
        match news.get(n) {
            None => {
                changed.constant(*n, ConstPart::Exists);
                changed.const_set = true;
            }
            Some(v) if v.0 != o.0 => changed.constant(*n, ConstPart::Kind),
            Some(v) if v.1 != o.1 => changed.constant(*n, ConstPart::Interface),
            Some(v) if v.2 != o.2 => changed.constant(*n, ConstPart::Body),
            Some(_) => {}
        }
    }
    for n in news.keys() {
        if !olds.contains_key(n) {
            changed.constant(*n, ConstPart::Exists);
            changed.const_set = true;
        }
    }
    let olde: FxHashMap<Fp, &Vec<(Fp, Fp)>> = old.exts.iter().map(|(e, v)| (*e, v)).collect();
    let newe: FxHashMap<Fp, &Vec<(Fp, Fp)>> = new.exts.iter().map(|(e, v)| (*e, v)).collect();
    let empty = Vec::new();
    let mut exts: FxHashSet<Fp> = olde.keys().copied().collect();
    exts.extend(newe.keys().copied());
    for e in exts {
        let a = olde.get(&e).copied().unwrap_or(&empty);
        let b = newe.get(&e).copied().unwrap_or(&empty);
        if a == b {
            continue;
        }
        // The entries in one and not the other (each list sorted).
        let sa: FxHashSet<&(Fp, Fp)> = a.iter().collect();
        let sb: FxHashSet<&(Fp, Fp)> = b.iter().collect();
        let diff: Vec<&(Fp, Fp)> = sa.symmetric_difference(&sb).copied().collect();
        if diff.is_empty() {
            // The same entries in another order or multiplicity: a whole read may see it.
            changed.extension(e, None);
        } else if diff.iter().all(|(k, _)| *k != 0) {
            changed.extension(e, Some(diff.iter().map(|(k, _)| *k).collect()));
        } else {
            changed.extension(e, None);
        }
    }
    Ok(changed)
}

/// The first read of `reads` that what `changed` lists may change (spec 043 FR15), across files:
/// the importer's own text and positions did not change (its trace says so), and what it read
/// of no import (its options, its name generator, its type class cache, which starts empty) is
/// not the imports' to change.
/// The first file the run read through I/O (FR13) that no longer holds what it saw.
pub fn file_changed(reads: &ReadsList) -> Option<&str> {
    reads
        .files
        .iter()
        .find(|(p, fp)| slean_record::import_reads::content_fp(std::path::Path::new(p)) != *fp)
        .map(|(p, _)| p.as_str())
}

pub fn conflict(reads: &ReadsList, changed: &Changed) -> Option<Read> {
    if reads.poisoned.is_some() {
        return Some(Read::Volatile);
    }
    reads.conflict(
        changed.consts.iter().map(|(&n, &p)| (n, p)),
        changed.const_set,
        |e| {
            changed
                .exts
                .get(&e)
                .map(|k| k.as_ref().map(|k| k.iter().copied().collect()))
        },
        |e| changed.positional.contains(&e),
    )
}
