//! Heap images (R3): a snapshot of a Lean object graph, such as the `Environment` that
//! `importModules` builds, written once and mapped back copy-on-write in later processes.
//!
//! An image is a compacted region (format v3: closures allowed) written by slean-olean's
//! compactor over the live heap, with the imported modules' regions as dependency regions: their
//! objects are referenced, not copied. Its root pairs a fingerprint with the snapshotted object,
//! and every object in it is persistent (reference count 0), exactly as Lean's
//! `Runtime.markPersistent` leaves an imported environment.
//!
//! The import cache ([`slean_import_image_load`], [`slean_import_image_save`]) keys an image on
//! everything `finalizeImport`'s result depends on: the import list, options, trust level, the
//! caller's flags (import level, `leakEnv`, `loadExts`, ...), the module closure in order, every
//! region file's identity (path, size, mtime, device, inode) and base address, and the identity
//! of the running binary and its loaded libraries (sorted, and for a save the ones its import's
//! lookup saw: see [`key_libs`]). Not the files' change times, which a hard link moves: a save
//! records them with the files' digests, and a load whose file's change time moved hashes it again
//! ([`key_files`], spec 011 FR18). Images live in slean-config's cache `images`
//! (`$XDG_CACHE_HOME/slean/images`, else `~/.cache/slean/images`; tests and the oracle keep
//! their own through `XDG_CACHE_HOME`); `SLEAN_IMAGES=0` disables them, `SLEAN_IMAGES=load` reads but never writes them.
//! A compile Lake drives uses none unless `SLEAN_IMAGES=lake` or `always` (spec 011 FR28): images
//! are for the interactive `lean`, the language server and the REPL.
//! `SLEAN_LOG=image-stats` says what each image saved or loaded holds and costs,
//! `SLEAN_LOG=image=<file>` appends one line per lookup and save (hit, miss, reject with its
//! reason, marker, save, save-failed), and `SLEAN_LOG=image-key=<file>` every part of each key
//! computed, to find what differs between two keys (spec 007 FR4).
//! An image is written the second time its key misses (the first miss leaves a marker), so
//! one-off imports cost nothing (`SLEAN_IMAGES=always` writes it on the first miss); the directory
//! is kept under `SLEAN_TUNE=image-max-bytes` (default 2 GiB, its share of the caches' budget,
//! spec 011 FR29) by evicting the least recently used images.
//! Each image records its import's module set ([`bases`]), so that an import finds the image whose
//! import is the largest subset of its own, its base (spec 011 FR29).
//! A miss, a stale or torn file, or an object graph that cannot be compacted (external objects)
//! falls back to Lean's own import.
//! An image is data, never code (spec 003 FR14, spec 011 FR11, [`verify`]): its graph is validated
//! when it is saved, then sealed with a keyed MAC; a load uses only an image whose MAC verifies and
//! whose closures point at the exported Lean functions it names; a refused image falls back the
//! same way.

// `lean.h` names (LeanArray, ...) in patterns.
#![allow(non_upper_case_globals, clippy::missing_safety_doc)]

use slean_olean::writer::{Compactor, base_address};
use slean_olean_abi::RegionView;
use slean_olean_abi::externs::{SaveState, dep_regions, save_part};
use slean_olean_abi::libs::loaded_libs;
use slean_olean_abi::reader::read_file_with;
use slean_olean_abi::validate::Policy;
use slean_rt::lean::*;
use std::ffi::CStr;
use std::hash::Hasher;
use std::io::Write;
use std::path::{Path, PathBuf};

/// Writes one line to the `image-stats` log (`SLEAN_LOG=image-stats[=<file>]`, spec 007 FR4): what
/// each image saved or loaded holds and costs.
macro_rules! stats {
    ($($arg:tt)*) => {
        if let Some(t) = slean_base::log("image-stats") {
            t.write(&format!("{}\n", format_args!($($arg)*)));
        }
    };
}

pub mod bases;
pub mod init_state;
pub mod key_files;
pub mod manifest;
pub mod verify;

/// A 128-bit digest: the first 16 bytes of BLAKE3 over the concatenation of what was written.
/// Writes go to a buffer that feeds the hasher in large chunks: the hash is the same as writing
/// each piece (BLAKE3 is a function of the concatenated input), without a hasher call per field
/// (an import key writes ten fields for each of Mathlib's 55,625 region files), and the large
/// chunks take BLAKE3's SIMD path.
pub struct Digest {
    h: blake3::Hasher,
    buf: Vec<u8>,
}

impl Default for Digest {
    fn default() -> Self {
        Self::new()
    }
}

/// The buffer size at which a digest feeds its streams.
const DIGEST_CHUNK: usize = 1 << 16;

impl Digest {
    pub fn new() -> Digest {
        Digest {
            h: blake3::Hasher::new(),
            buf: Vec::with_capacity(DIGEST_CHUNK + 4096),
        }
    }
    fn flush(&mut self) {
        self.h.update(&self.buf);
        self.buf.clear();
    }
    pub fn bytes(&mut self, s: &[u8]) {
        self.u64(s.len() as u64);
        if s.len() > 4096 {
            self.flush();
            self.h.update(s);
        } else {
            self.buf.extend_from_slice(s);
            if self.buf.len() >= DIGEST_CHUNK {
                self.flush();
            }
        }
    }
    pub fn u64(&mut self, x: u64) {
        self.buf.extend_from_slice(&x.to_le_bytes());
        if self.buf.len() >= DIGEST_CHUNK {
            self.flush();
        }
    }
    /// 32 hex digits.
    pub fn finish(&self) -> String {
        let mut h = self.h.clone();
        h.update(&self.buf);
        h.finalize().as_bytes()[..16]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    /// The structure of a Lean value: constructor tags, fields, scalar bytes, strings, arrays
    /// and numbers. Key material is plain data; any other object kind is an error.
    ///
    /// # Safety
    /// `o` is a scalar or a valid Lean object (borrowed), and its graph is not mutated during the
    /// call.
    pub unsafe fn object(&mut self, o: b_lean_obj_arg) -> Result<(), String> {
        // SAFETY: `o` is valid (the caller's contract); fields are read below their object's
        // `lean_ctor_num_objs`, and scalar, string and array bytes within the object's
        // `lean_object_byte_size`, the layout the runtime allocated it with.
        unsafe {
            if lean_is_scalar(o) {
                self.u64(1);
                self.u64(o as usize as u64);
                return Ok(());
            }
            let tag = lean_ptr_tag(o);
            self.u64(2 + tag as u64);
            match tag {
                0..=LeanMaxCtorTag => {
                    let n = lean_ctor_num_objs(o) as usize;
                    self.u64(n as u64);
                    for i in 0..n {
                        self.object(lean_ctor_get(o, i as u32))?;
                    }
                    let size = lean_object_byte_size(o);
                    let start = 8 + 8 * n;
                    if size > start {
                        self.bytes(std::slice::from_raw_parts(
                            (o as *const u8).add(start),
                            size - start,
                        ));
                    }
                }
                LeanArray => {
                    let n = lean_array_size(o);
                    self.u64(n as u64);
                    for i in 0..n {
                        self.object(lean_array_get_core(o, i))?;
                    }
                }
                LeanScalarArray => {
                    let n = lean_sarray_size(o) * lean_sarray_elem_size(o) as usize;
                    self.u64(lean_sarray_elem_size(o) as u64);
                    self.bytes(std::slice::from_raw_parts(lean_sarray_cptr(o), n));
                }
                LeanString => {
                    self.bytes(std::slice::from_raw_parts(
                        lean_string_cstr(o),
                        lean_string_size(o) - 1,
                    ));
                }
                LeanMPZ => {
                    let m = &*(o as *const mpz_object);
                    self.u64(m.m_size as i64 as u64);
                    for i in 0..m.m_size.unsigned_abs() as usize {
                        self.u64(*m.m_digits.add(i));
                    }
                }
                t => return Err(format!("unexpected object (tag {t}) in an image key")),
            }
            Ok(())
        }
    }

    /// A file's identity: its path and `(size, mtime, dev, ino)`, or its absence. Not its change
    /// time, which a hard link made or removed moves: a file rewritten in place with its size and
    /// modification time restored keeps this identity, and is told apart by its bytes when its
    /// change time moved (spec 011 FR18, [`key_files`]).
    pub fn file(&mut self, path: &[u8]) {
        self.bytes(path);
        match slean_olean_abi::archive::FileId::of_path(path) {
            Some(id) => {
                self.u64(1);
                self.file_id(&id);
            }
            None => self.u64(0),
        }
    }

    /// A file identity's fields but its change time (see [`Digest::file`]).
    pub fn file_id(&mut self, id: &slean_olean_abi::archive::FileId) {
        self.u64(id.size);
        self.u64(id.mtime as u64);
        self.u64(id.mtime_ns);
        self.u64(id.dev);
        self.u64(id.ino);
    }

    /// The running binary, by its path and its build ID (its file identity when it has none), and
    /// the libraries `libs` (see [`key_libs`]), by file identity. A build ID names the binary's
    /// contents, so that a reinstalled or copied toolchain at the same path keeps its images
    /// (perf-corpus-lake: a harness copying the toolchain before each build changed every key; an
    /// elan reinstall, a restored CI cache or a container layer do the same); the save still records
    /// the binary's digest among the key's files, which a load seeing its change time moved checks.
    pub fn binary(&mut self, libs: &[String]) {
        // `current_exe` reads `/proc/self/exe` on Linux and asks dyld on Darwin (spec 035 FR7),
        // where `/proc` does not exist and the key would otherwise not name the binary at all.
        let exe = std::env::current_exe().unwrap_or_default();
        static BUILD_ID: std::sync::OnceLock<Option<Vec<u8>>> = std::sync::OnceLock::new();
        match BUILD_ID.get_or_init(|| verify::build_id(&exe)) {
            Some(id) => {
                self.bytes(exe.as_os_str().as_encoded_bytes());
                self.u64(2);
                self.bytes(id);
            }
            None => self.file(exe.as_os_str().as_encoded_bytes()),
        }
        self.u64(libs.len() as u64);
        for l in libs {
            self.file(l.as_bytes());
        }
    }
}

/// Whether imports write images and markers, given `SLEAN_IMAGES`: not when disabled (`0`), nor
/// in a process that only reads them (`load`: a long-lived process, which may import an import
/// set again; a second import's snapshot walks the first import's objects too).
pub fn saving(var: Option<&std::ffi::OsStr>) -> bool {
    !var.is_some_and(|v| v == "0" || v == "load")
}

/// spec 011 FR28: whether a compile Lake drives (`lake`, given `build_epoch`) skips import images
/// (no lookup, marker or save), given `SLEAN_IMAGES`: it does unless `lake` or `always` asks for
/// them. On a project rebuilt from scratch (perf-daemon, aeneas, 272 modules) images cost +0.9%,
/// +14.8% and +10.6% instructions in the first three builds for -0.5% from the fourth (a 3 GB
/// budget holds 75 of the 272 imports), each miss ~4.5% of a median module, and a fresh checkout
/// never hits at all (perf-corpus-lake, TauCeti and formal-papers).
pub fn lake_skips(var: Option<&std::ffi::OsStr>, lake: bool) -> bool {
    lake && !var.is_some_and(|v| v == "lake" || v == "always")
}

/// spec 011 FR28: [`lake_skips`] for this process (its Lake build read once).
fn skipped_under_lake() -> bool {
    static LAKE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let lake = *LAKE.get_or_init(|| build_epoch().is_some());
    lake_skips(std::env::var_os("SLEAN_IMAGES").as_deref(), lake)
}

/// The directory of the import cache, or `None` when images are disabled.
pub fn image_dir() -> Option<PathBuf> {
    if std::env::var_os("SLEAN_IMAGES").is_some_and(|v| v == "0") {
        return None;
    }
    slean_base::cache_dir("images")
}

/// Which computation of an import's key: before the import (`importImageLoad`) or after it
/// (`importImageSave`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    Load,
    Save,
}

/// The loaded libraries an import key names, sorted: the dynamic loader's order varies between
/// runs (libm and libgcc_s swap). The save of an import reuses the list its load computed, so a
/// library loaded during the import (lazily, by unwinding or ahead-of-time code) cannot file the
/// image under a key later loads never compute. `inputs` identifies the import (every other part
/// of its key).
pub fn key_libs(inputs: &str, stage: Stage) -> Vec<String> {
    static SEEN: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<String, Vec<String>>>,
    > = std::sync::OnceLock::new();
    let seen = SEEN.get_or_init(Default::default);
    if stage == Stage::Save
        && let Some(libs) = seen.lock().unwrap_or_else(|e| e.into_inner()).get(inputs)
    {
        return libs.clone();
    }
    let libs = sorted_lib_ids(loaded_libs().into_iter().map(|l| l.id));
    if stage == Stage::Load {
        seen.lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(inputs.to_owned(), libs.clone());
    }
    libs
}

/// Library identities (paths) in a canonical order, without the unnamed entries.
pub fn sorted_lib_ids(ids: impl Iterator<Item = String>) -> Vec<String> {
    let mut v: Vec<String> = ids.filter(|id| !id.is_empty()).collect();
    v.sort();
    v.dedup();
    v
}

/// spec 011 FR29: what an import's module set ([`bases::ModuleSet`]) is made of besides its module
/// names, taken from its key: the digest of what its images depend on besides the modules, and an
/// element for each region.
pub struct SetInputs {
    pub env: String,
    pub regions: Vec<u64>,
}

/// The fingerprint of an import: everything `finalizeImport`'s result depends on (see the crate
/// documentation). `regions` is the `Array CompactedRegion` of the imported modules' parts.
/// With it, the files it covers, whose change times it leaves out (spec 011 FR18): the regions it
/// names by identity (the bytes this process mapped), then the binary and its libraries; and the
/// inputs of its module set (spec 011 FR29, [`module_set`]).
///
/// # Safety
/// The objects are valid and borrowed, of the types `slean_import_image_load` declares
/// (`Array Import`, `Options`, `Array Name`, `Array CompactedRegion`).
/// The regions stay mapped for the process's life (the imported parts).
pub unsafe fn import_fingerprint(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
    stage: Stage,
) -> Result<(String, Vec<key_files::KeyFile>, SetInputs), String> {
    // SAFETY: the objects have the declared types (the caller's contract): a `CompactedRegion`'s
    // field 0 is its file name, a `String` whose `lean_string_size` counts the trailing NUL.
    unsafe {
        let mut d = Digest::new();
        d.bytes(b"slean import image v4");
        d.u64(trust_level as u64);
        d.u64(flags as u64);
        d.object(imports)?;
        d.object(opts)?;
        d.object(module_names)?;
        let views = dep_regions(regions);
        for r in &views {
            d.u64(r.size as u64);
            d.u64(r.base_addr as u64);
        }
        let paths: Vec<&[u8]> = (0..lean_array_size(regions))
            .map(|i| {
                let fname = lean_ctor_get(lean_array_get_core(regions, i), 0);
                std::slice::from_raw_parts(lean_string_cstr(fname), lean_string_size(fname) - 1)
            })
            .collect();
        // the identity of the bytes this process mapped (recorded when the region was read),
        // else the file's current one; a region of a content-addressed archive by its path alone
        let ids = slean_olean_abi::reader::read_identities(paths.iter().copied());
        let content: Vec<bool> = paths.iter().map(|p| content_addressed(p)).collect();
        let digests = region_digests(&paths, &ids, &content);
        let mut files = Vec::new();
        let mut elems = Vec::with_capacity(paths.len());
        for (i, ((path, id), r)) in paths.iter().zip(ids).zip(&views).enumerate() {
            region_identity(&mut d, path, id, content[i], digests[i]);
            elems.push(region_elem(path, id, content[i], digests[i], r));
            if !content[i] {
                files.push(key_files::KeyFile {
                    path: path.to_vec(),
                    id: id.or_else(|| slean_olean_abi::archive::FileId::of_path(path)),
                    // mapped at its base address, unrelocated: the file's bytes as read, mapped for
                    // the process's life (the imported parts)
                    mapped: (r.begin == r.base_addr && r.size > 0)
                        .then(|| std::slice::from_raw_parts(r.begin as *const u8, r.size)),
                    vouched: digests[i].is_some(),
                });
            }
        }
        let inputs = d.finish();
        let libs = key_libs(&inputs, stage);
        d.binary(&libs);
        let key = d.finish();
        // spec 011 FR29: what the import's images depend on besides its modules
        let mut e = Digest::new();
        e.bytes(b"slean import base env v1");
        e.u64(trust_level as u64);
        e.u64(flags as u64);
        e.object(opts)?;
        e.binary(&libs);
        let set = SetInputs {
            env: e.finish(),
            regions: elems,
        };
        let exe = std::env::current_exe().unwrap_or_default();
        for p in std::iter::once(exe.as_os_str().as_encoded_bytes())
            .chain(libs.iter().map(|l| l.as_bytes()))
        {
            files.push(key_files::KeyFile {
                path: p.to_vec(),
                id: slean_olean_abi::archive::FileId::of_path(p),
                mapped: None,
                vouched: false,
            });
        }
        if let Some(log) = slean_base::log("image-key") {
            log_key_parts(&log, &key, &libs, imports, opts, module_names, regions);
        }
        Ok((key, files, set))
    }
}

/// spec 011 FR29: a region's element of its import's module set ([`bases::elem`]): the identity its
/// key names it by ([`region_identity`]: its path for a content-addressed archive's, else the digest
/// of its bytes, else its file identity), its size and its base address (an image's references into
/// it hold that address).
fn region_elem(
    path: &[u8],
    read: Option<slean_olean_abi::archive::FileId>,
    content_addressed: bool,
    digest: Option<[u8; 32]>,
    r: &RegionView,
) -> u64 {
    let size = (r.size as u64).to_le_bytes();
    let base = (r.base_addr as u64).to_le_bytes();
    if content_addressed {
        return bases::elem(bases::REGION, &[b"c", path, &size, &base]);
    }
    if let Some(g) = digest {
        return bases::elem(bases::REGION, &[b"d", &g, &size, &base]);
    }
    match read.or_else(|| slean_olean_abi::archive::FileId::of_path(path)) {
        Some(id) => {
            let mut f = Vec::with_capacity(40);
            for x in [id.size, id.mtime as u64, id.mtime_ns, id.dev, id.ino] {
                f.extend_from_slice(&x.to_le_bytes());
            }
            bases::elem(bases::REGION, &[b"f", path, &f, &size, &base])
        }
        None => bases::elem(bases::REGION, &[b"a", path, &size, &base]),
    }
}

/// spec 011 FR29: a module name's element of its import's module set: its components, root first
/// (`Name.str p s`, tag 1; `Name.num p i`, tag 2, its number when small), down to `Name.anonymous`
/// (a scalar), then how the import imports it (`flags`, spec 011 FR31: a base of the same modules
/// imported otherwise is not a subset). A big number component is its tag alone: module names have
/// none, and two modules that only such components told apart would still differ by their
/// regions' elements.
fn name_elem(
    n: &lean_obj::Obj,
    flags: u8,
    buf: &mut Vec<u8>,
    comps: &mut Vec<(u8, lean_obj::Obj)>,
) -> u64 {
    use lean_obj::Value as _;
    buf.clear();
    comps.clear();
    let mut o = n.clone();
    while let Some(c) = o.ctor() {
        let fields = c.fields();
        let (Some(prefix), Some(x)) = (fields.first(), fields.get(1)) else {
            break;
        };
        comps.push((c.tag(), x.clone()));
        let prefix = prefix.clone();
        o = prefix;
    }
    for (tag, x) in comps.iter().rev() {
        match (*tag, x.unbox()) {
            (2, Some(i)) => {
                buf.push(2);
                buf.extend_from_slice(&(i as u64).to_le_bytes());
            }
            (1, None) if x.tag() == Some(LeanString as u8) => {
                buf.push(1);
                buf.extend_from_slice(lean_obj::LString::cast_ref(x).as_bytes());
                buf.push(0);
            }
            (t, _) => {
                buf.push(3);
                buf.push(t);
            }
        }
    }
    bases::elem(bases::NAME, &[buf, &[flags]])
}

/// spec 011 FR29: the module set of an import (`module_names`, its `Array Name`, each module
/// imported as its byte of `module_flags` says) whose key gave `inputs`.
pub fn module_set(
    inputs: SetInputs,
    module_names: &lean_obj::LArray<lean_obj::Obj>,
    module_flags: &[u8],
) -> bases::ModuleSet {
    let mut elems = inputs.regions;
    elems.reserve(module_names.len());
    let (mut buf, mut comps) = (Vec::new(), Vec::new());
    for (i, n) in module_names.iter().enumerate() {
        // none given: a byte no import's flags make, so that the set is nobody's subset
        let flags = module_flags.get(i).copied().unwrap_or(u8::MAX);
        elems.push(name_elem(n, flags, &mut buf, &mut comps));
    }
    bases::ModuleSet::new(inputs.env, module_names.len() as u32, elems)
}

/// spec 011 FR17: whether the region file `path` is mapped from a content-addressed archive (spec 017
/// DEC-2's region cache: `<cache>/<content id>/m.olean` and its other parts, which have no file of
/// their own), whose path names its contents.
fn content_addressed(path: &[u8]) -> bool {
    std::str::from_utf8(path).is_ok_and(slean_olean_abi::archive::content_addressed)
}

/// Adds an imported region file to an import key: its path, then the identity of the bytes this
/// process mapped (`read`, recorded when the region was read), else the file's current one. A
/// region of a content-addressed archive is its path alone (spec 011 FR17): the archive's own
/// identity, which the reader records for its regions, is new whenever the region cache entry is
/// written again with the same bytes (by another process filling it, or after the cache was
/// cleared), and a key covering it changed after each such write: the image saved then was never
/// hit again (oracle, `import Mathlib`: Init, Lean and Std are held natively, in the region cache).
fn region_identity(
    d: &mut Digest,
    path: &[u8],
    read: Option<slean_olean_abi::archive::FileId>,
    content_addressed: bool,
    digest: Option<[u8; 32]>,
) {
    if content_addressed {
        d.bytes(path);
        d.u64(2);
        return;
    }
    // spec 011 FR27: by its bytes, wherever the file is: a copy of a tree computes the same key
    if let Some(g) = digest {
        d.u64(3);
        d.bytes(&g);
        return;
    }
    match read {
        Some(id) => {
            d.bytes(path);
            d.u64(1);
            d.file_id(&id);
        }
        None => d.file(path),
    }
}

/// spec 011 FR27: the digest of each region file read in place (none for a content-addressed
/// archive's region, named by its path), as the record of validated files holds it for the identity
/// this process read (computed and recorded once per identity: `valid_cache::digest_of`, which a
/// change of any part of the identity, its change time included, computes again), on up to eight
/// threads: a fresh copy of a tree reads every file once.
fn region_digests(
    paths: &[&[u8]],
    ids: &[Option<slean_olean_abi::archive::FileId>],
    content: &[bool],
) -> Vec<Option<[u8; 32]>> {
    use slean_olean::valid_cache;
    // each file's digest as recorded, else read through the page cache (the identity validated
    // before then recorded with it, below, in one append per shard)
    let one = |i: usize| -> (
        Option<[u8; 32]>,
        Option<(slean_olean_abi::archive::FileId, [u8; 32])>,
    ) {
        if content[i] {
            return (None, None);
        }
        let Some(id) = ids[i] else {
            return (None, None);
        };
        let (known, recorded) = valid_cache::recorded_digest(&id, Policy::DATA);
        if recorded.is_some() {
            return (recorded, None);
        }
        let read = std::str::from_utf8(paths[i])
            .ok()
            .and_then(|p| valid_cache::digest_file(p, &id));
        (read, read.filter(|_| known).map(|d| (id, d)))
    };
    let n = paths.len();
    let threads = std::thread::available_parallelism()
        .map_or(1, |t| t.get())
        .min(8)
        .min(n.div_ceil(512))
        .max(1);
    let chunk = n.div_ceil(threads).max(1);
    let mut out = vec![(None, None); n];
    std::thread::scope(|s| {
        for (k, slot) in out.chunks_mut(chunk).enumerate() {
            s.spawn(move || {
                for (j, d) in slot.iter_mut().enumerate() {
                    *d = one(k * chunk + j);
                }
            });
        }
    });
    let to_record: Vec<_> = out.iter().filter_map(|(_, r)| *r).collect();
    if !to_record.is_empty() {
        valid_cache::note_digests(&to_record, Policy::DATA);
    }
    out.into_iter().map(|(d, _)| d).collect()
}

/// Writes the parts of an import key to `log` (`SLEAN_LOG=image-key`), one line each, to find
/// what differs between two keys.
///
/// # Safety
/// As [`import_fingerprint`].
unsafe fn log_key_parts(
    log: &slean_base::LogTarget,
    key: &str,
    libs: &[String],
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
) {
    // SAFETY: the objects have the declared types (the caller's contract).
    unsafe {
        let mut out = String::new();
        let pid = std::process::id();
        let part = |name: &str, f: &mut dyn FnMut(&mut Digest)| {
            let mut d = Digest::new();
            f(&mut d);
            format!("{key} {pid} {name} {}\n", d.finish())
        };
        out += &part("binary", &mut |d| d.binary(libs));
        for l in libs {
            out += &part(&format!("lib {l}"), &mut |d| d.file(l.as_bytes()));
        }
        out += &part("imports", &mut |d| drop(d.object(imports)));
        out += &part("opts", &mut |d| drop(d.object(opts)));
        out += &part("module_names", &mut |d| drop(d.object(module_names)));
        let paths: Vec<String> = (0..lean_array_size(regions))
            .map(|i| {
                let fname = lean_ctor_get(lean_array_get_core(regions, i), 0);
                String::from_utf8_lossy(std::slice::from_raw_parts(
                    lean_string_cstr(fname),
                    lean_string_size(fname) - 1,
                ))
                .into_owned()
            })
            .collect();
        let ids: Vec<_> = paths
            .iter()
            .map(|p| slean_olean_abi::reader::read_identity(p))
            .collect();
        let contents: Vec<bool> = paths
            .iter()
            .map(|p| content_addressed(p.as_bytes()))
            .collect();
        let bytes: Vec<&[u8]> = paths.iter().map(|p| p.as_bytes()).collect();
        let digests = region_digests(&bytes, &ids, &contents);
        for (i, path) in paths.iter().enumerate() {
            let (id, content, digest) = (ids[i], contents[i], digests[i]);
            let src = if content {
                "content"
            } else if digest.is_some() {
                "bytes"
            } else if id.is_some() {
                "read"
            } else {
                "file"
            };
            out += &part(&format!("region {src} {path}"), &mut |d| {
                region_identity(d, path.as_bytes(), id, content, digest)
            });
        }
        log.write(&out);
    }
}

/// What a snapshot of `root` holds: objects by kind, and the thunks and tasks that saving would
/// force or wait for (each changes when, and on which thread, their allocations happen).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Census {
    pub objects: u64,
    pub bytes: u64,
    pub ctors: u64,
    pub closures: u64,
    pub refs: u64,
    pub thunks: u64,
    pub unevaluated_thunks: u64,
    pub tasks: u64,
    pub unfinished_tasks: u64,
    pub externals: u64,
    /// References to objects of the dependency regions (not copied).
    pub dep_refs: u64,
    /// The code of the unevaluated thunks' closures (symbol names where the loader knows them).
    pub unevaluated_thunk_code: Vec<String>,
}

/// What `dladdr` knows of a code address: the file and load address of the object that holds it,
/// and the exported symbol it falls in (name and start), if any.
struct DlInfo {
    file: String,
    base: usize,
    symbol: Option<(String, usize)>,
}

fn dl_info(f: *const core::ffi::c_void) -> Option<DlInfo> {
    // SAFETY: queries the loaded image containing `f` (`dladdr` on Unix; `GetModuleHandleExW` +
    // `GetModuleFileNameW` on Windows) into local buffers.
    unsafe {
        #[cfg(unix)]
        {
            let mut info: libc::Dl_info = std::mem::zeroed();
            if libc::dladdr(f, &mut info) == 0 {
                return None;
            }
            let s = |p: *const std::ffi::c_char| {
                (!p.is_null()).then(|| CStr::from_ptr(p).to_string_lossy().into_owned())
            };
            Some(DlInfo {
                file: s(info.dli_fname).unwrap_or_default(),
                base: info.dli_fbase as usize,
                symbol: s(info.dli_sname).map(|n| (n, info.dli_saddr as usize)),
            })
        }
        #[cfg(windows)]
        {
            use windows_sys::Win32::System::LibraryLoader::{
                GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS,
                GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT, GetModuleFileNameW,
                GetModuleHandleExW,
            };
            let mut hmod = core::ptr::null_mut();
            if GetModuleHandleExW(
                GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS
                    | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                f as *const u16,
                &mut hmod,
            ) == 0
                || hmod.is_null()
            {
                return None;
            }
            let mut buf = vec![0u16; 1024];
            let n = GetModuleFileNameW(hmod, buf.as_mut_ptr(), buf.len() as u32) as usize;
            let file = if n > 0 && n < buf.len() {
                String::from_utf16_lossy(&buf[..n])
            } else {
                String::new()
            };
            Some(DlInfo {
                file,
                base: hmod as usize,
                symbol: None,
            })
        }
    }
}

/// The symbol name of a code address (`dladdr`), or the address.
fn code_name(f: *mut core::ffi::c_void) -> String {
    {
        if let Some(info) = dl_info(f) {
            if let Some((name, _)) = info.symbol {
                return name;
            }
            // a local symbol: its offset in the file, for `nm`
            return format!("{}+{:#x}", info.file, f as usize - info.base);
        }
        // not in a loaded object: name the mapping that holds it
        let a = f as usize;
        let maps = std::fs::read_to_string("/proc/self/maps").unwrap_or_default();
        for l in maps.lines() {
            let mut it = l.split_whitespace();
            let (lo, hi) = it
                .next()
                .unwrap_or("0-0")
                .split_once('-')
                .unwrap_or(("0", "0"));
            let lo = usize::from_str_radix(lo, 16).unwrap_or(0);
            let hi = usize::from_str_radix(hi, 16).unwrap_or(0);
            if (lo..hi).contains(&a) {
                let off = usize::from_str_radix(it.nth(1).unwrap_or("0"), 16).unwrap_or(0);
                let path = it.nth(2).unwrap_or("[anonymous]");
                return format!("{path}+{:#x}", a - lo + off);
            }
        }
        format!("{f:p} (unmapped)")
    }
}

/// spec 003 FR14: the names of the closure functions `code` (addresses in this process), each an
/// exported Lean function (`l_…`): the executable's, from its `.dynsym`, or a loaded library's.
/// An image whose closures point anywhere else is not saved.
/// The executable's exported functions by run-time address (its `.dynsym`), read once.
fn exported_table() -> Result<&'static std::collections::HashMap<u64, String>, String> {
    static T: std::sync::OnceLock<Result<std::collections::HashMap<u64, String>, String>> =
        std::sync::OnceLock::new();
    T.get_or_init(|| {
        // macOS: no ELF `.dynsym` to read; every address goes through `library_code_name`
        if cfg!(target_os = "macos") {
            return Ok(std::collections::HashMap::new());
        }
        // spec 011 FR33: Windows: no `/proc/self/exe` and no exported Lean functions (PE caps
        // exports at 65,535): the executable's in-process symbol table, at run-time addresses,
        // which a hit's `dlsym_addr` searches by name
        #[cfg(windows)]
        {
            let t: std::collections::HashMap<u64, String> = lean_obj::dynsym::own_symbols()
                .iter()
                .map(|(a, n, _)| (*a as u64, n.clone()))
                .collect();
            if t.is_empty() {
                return Err("no in-process symbol table (slean_win_symtab_all)".to_string());
            }
            Ok(t)
        }
        #[cfg(not(windows))]
        {
            let me = dl_info(code_names as *const core::ffi::c_void).ok_or("no load address")?;
            let (syms, pie) = verify::exported_functions(Path::new("/proc/self/exe"))?;
            let bias = if pie { me.base as u64 } else { 0 };
            Ok(syms.into_iter().map(|(v, n)| (v + bias, n)).collect())
        }
    })
    .as_ref()
    .map_err(Clone::clone)
}

/// Whether the code at `f` is an exported Lean function, which an image can name (a thunk of
/// any other code is forced when saved: [`slean_olean_abi::live::LiveGraph::keep_lazy`]).
fn exported_code(f: usize) -> bool {
    if exported_table().is_ok_and(|t| t.get(&(f as u64)).is_some_and(|n| verify::is_code_name(n))) {
        return true;
    }
    // macOS reads every image's table once ([`macho_table`]): no list of libraries per call
    let libs = if cfg!(target_os = "macos") {
        Vec::new()
    } else {
        loaded_libs()
    };
    library_code_name(f as u64, &libs).is_some()
}

/// macOS: the Lean functions the executable and its dylibs export, by run-time address, and the
/// run-time code ranges of the images read: read once from their files' Mach-O symbol tables, each
/// image's header at its load address ([`loaded_libs`]). A lookup per closure, where `dladdr`
/// searched a symbol table per address (275 ms of an image save on macOS, perf-db Dec 14). A
/// library loaded after the first read, or whose file cannot be read (dyld's shared cache), goes to
/// `dladdr`.
#[cfg(target_os = "macos")]
pub(crate) struct MachoTable {
    functions: std::collections::HashMap<u64, String>,
    ranges: Vec<(u64, u64)>,
    /// spec 011 FR34: the exported data symbols named `l_…` of the images read, by run-time
    /// address ([`verify::MachoExports::data`]).
    pub(crate) data: Vec<(u64, String)>,
}

#[cfg(target_os = "macos")]
pub(crate) fn macho_table() -> &'static MachoTable {
    static T: std::sync::OnceLock<MachoTable> = std::sync::OnceLock::new();
    T.get_or_init(|| {
        let cputype = if cfg!(target_arch = "aarch64") {
            0x0100_000c
        } else {
            0x0100_0007
        };
        let mut t = MachoTable {
            functions: Default::default(),
            ranges: Vec::new(),
            data: Vec::new(),
        };
        for lib in loaded_libs() {
            let Ok(e) = verify::macho_exported_functions(Path::new(&lib.id), cputype) else {
                continue;
            };
            let base = lib.base_addr as u64;
            t.ranges.push((base, base + e.text_size));
            t.functions
                .extend(e.functions.into_iter().map(|(off, n)| (base + off, n)));
            t.data
                .extend(e.data.into_iter().map(|(off, n)| (base + off, n)));
        }
        t
    })
}

/// macOS (Mach-O, no ELF `.dynsym` to read): the name of exactly `f` when it is a Lean function an
/// image exports ([`macho_table`], else `dladdr`'s) and `dlsym` gives `f` back for it (the
/// executable's functions too).
#[cfg(target_os = "macos")]
fn library_code_name(f: u64, _libs: &[slean_olean_abi::libs::LibInfo]) -> Option<String> {
    let t = macho_table();
    let name = match t.functions.get(&f) {
        Some(n) => n.clone(),
        // the code of an image read whole: not a function it exports
        None if t.ranges.iter().any(|&(lo, hi)| (lo..hi).contains(&f)) => return None,
        None => match dl_info(f as *const core::ffi::c_void) {
            Some(DlInfo {
                symbol: Some((n, start)),
                ..
            }) if start as u64 == f && verify::is_code_name(&n) => n,
            _ => return None,
        },
    };
    let c = std::ffi::CString::new(name.as_str()).ok()?;
    (lean_obj::dynsym::dlsym_addr(&c) as u64 == f).then_some(name)
}

#[cfg(not(target_os = "macos"))]
/// The name of the code at `f` when a loaded library (an ahead-of-time compiled package, a
/// plugin) exports it as a Lean function, and the process resolves that name to `f`: a load of
/// the image (whose key holds the same libraries) finds the same code by the name. The library's
/// `.dynsym` is read once per process ([`library_exports`]), not searched per address as `dladdr`
/// does (an ahead-of-time compiled Mathlib exports hundreds of thousands of functions).
fn library_code_name(f: u64, libs: &[slean_olean_abi::libs::LibInfo]) -> Option<String> {
    // the library loaded highest at or below `f`: the one holding it, if any
    let lib = libs
        .iter()
        .rev()
        .find(|l| l.base_addr as u64 <= f && !l.id.is_empty())?;
    let n = library_exports(&lib.id)?
        .get(&(f - lib.base_addr as u64))?
        .clone();
    if !verify::is_code_name(&n) {
        return None;
    }
    let c = std::ffi::CString::new(n.as_str()).ok()?;
    (lean_obj::dynsym::dlsym_addr(&c) as u64 == f).then_some(n)
}

/// The functions the library at `path` exports, by offset from its load address, read once.
#[cfg(not(target_os = "macos"))]
fn library_exports(path: &str) -> Option<std::sync::Arc<std::collections::HashMap<u64, String>>> {
    type Exports = std::sync::Arc<std::collections::HashMap<u64, String>>;
    static LIBS: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<String, Option<Exports>>>,
    > = std::sync::OnceLock::new();
    let libs = LIBS.get_or_init(Default::default);
    if let Some(e) = libs.lock().unwrap_or_else(|e| e.into_inner()).get(path) {
        return e.clone();
    }
    let e = verify::exported_functions(Path::new(path))
        .ok()
        .map(|(syms, _)| std::sync::Arc::new(syms.into_iter().collect()));
    libs.lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(path.to_owned(), e.clone());
    e
}

fn code_names(code: &[u64]) -> Result<Vec<String>, String> {
    if code.is_empty() {
        return Ok(Vec::new());
    }
    let table = exported_table()?;
    let libs = loaded_libs();
    code.iter()
        .map(|&f| match table.get(&f) {
            Some(n) => Ok(n.clone()),
            None => library_code_name(f, &libs).ok_or_else(|| {
                format!(
                    "closure code {} is not an exported Lean function",
                    code_name(f as *mut core::ffi::c_void)
                )
            }),
        })
        .collect()
}

/// spec 003 FR14: the addresses, in this process, of the closure functions an image names
/// (sorted): the executable's own symbol table first, then `dlsym`. A name nothing defines refuses
/// the image.
fn resolve_code(names: &[String]) -> Result<Vec<u64>, String> {
    let mut code = Vec::with_capacity(names.len());
    for n in names {
        let a = lean_obj::dynsym::lookup(n.as_bytes())
            .or_else(|| {
                let c = std::ffi::CString::new(n.as_str()).ok()?;
                let a = lean_obj::dynsym::dlsym_addr(&c);
                (a != 0).then_some(a)
            })
            .ok_or_else(|| format!("closure code {n} is not defined in this process"))?;
        code.push(a as u64);
    }
    code.sort_unstable();
    code.dedup();
    Ok(code)
}

/// Counts the objects a snapshot of `root` would copy, without forcing or waiting for anything.
///
/// # Safety
/// `root` is a valid Lean object (borrowed) whose graph is not mutated during the call, and
/// `deps` describe regions mapped for the whole call.
pub unsafe fn census(root: b_lean_obj_arg, deps: &[RegionView]) -> Census {
    // SAFETY: every pointer pushed on `todo` is read from a valid object below its kind's count
    // (constructor fields, array elements, closure arguments, a ref's value, a thunk's value or
    // closure, a task's value), atomically where the runtime writes concurrently, so it is null
    // (skipped), a scalar, or a valid object.
    unsafe {
        let mut c = Census::default();
        let mut deps = deps.to_vec();
        deps.sort_by_key(|d| d.begin);
        let in_dep = |o: usize| {
            let i = deps.partition_point(|d| d.begin <= o);
            i > 0 && o < deps[i - 1].begin + deps[i - 1].size
        };
        let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut todo: Vec<*mut lean_object> = vec![root];
        while let Some(o) = todo.pop() {
            if o.is_null() || lean_is_scalar(o) {
                continue;
            }
            if !lean_has_rc(o) && in_dep(o as usize) {
                c.dep_refs += 1;
                continue;
            }
            if !seen.insert(o as usize) {
                continue;
            }
            c.objects += 1;
            let tag = lean_ptr_tag(o);
            match tag {
                0..=LeanMaxCtorTag => {
                    c.ctors += 1;
                    c.bytes += lean_object_byte_size(o) as u64;
                    for i in 0..lean_ctor_num_objs(o) {
                        todo.push(lean_ctor_get(o, i));
                    }
                }
                LeanArray => {
                    c.bytes += 16 + 8 * lean_array_capacity(o) as u64;
                    for i in 0..lean_array_size(o) {
                        todo.push(lean_array_get_core(o, i));
                    }
                }
                LeanClosure => {
                    c.closures += 1;
                    c.bytes += 24 + 8 * lean_closure_num_fixed(o) as u64;
                    for i in 0..lean_closure_num_fixed(o) {
                        todo.push(lean_closure_get(o, i));
                    }
                }
                LeanRef => {
                    c.refs += 1;
                    c.bytes += 16;
                    todo.push((*lean_to_ref(o)).m_value);
                }
                LeanThunk => {
                    c.thunks += 1;
                    c.bytes += 24;
                    let t = &*lean_to_thunk(o);
                    let v = t.m_value.load(std::sync::atomic::Ordering::Acquire);
                    if v.is_null() {
                        c.unevaluated_thunks += 1;
                        let clo = t.m_closure.load(std::sync::atomic::Ordering::Acquire);
                        if !clo.is_null()
                            && !lean_is_scalar(clo)
                            && lean_ptr_tag(clo) == LeanClosure
                        {
                            c.unevaluated_thunk_code
                                .push(code_name(lean_closure_fun(clo)));
                        }
                        todo.push(clo);
                    } else {
                        todo.push(v);
                    }
                }
                LeanTask => {
                    c.tasks += 1;
                    c.bytes += 48;
                    let v = (*lean_to_task(o))
                        .m_value
                        .load(std::sync::atomic::Ordering::Acquire);
                    if v.is_null() {
                        c.unfinished_tasks += 1;
                    } else {
                        todo.push(v);
                    }
                }
                LeanPromise => {
                    c.bytes += 16;
                    todo.push((*lean_to_promise(o)).m_result as *mut lean_object);
                }
                LeanExternal => c.externals += 1,
                _ => c.bytes += lean_object_byte_size(o) as u64,
            }
        }
        c
    }
}

/// The trailer of an image's relocation table: `[u32 word index]* count:u64 "SLRELOC1"`, after
/// the region data (the reader ignores bytes past its tables).
const RELOC_MAGIC: &[u8; 8] = b"SLRELOC1";
/// File offset of a v3 region's data section: the header, then its size.
const DATA_OFFSET: usize = slean_olean_abi::reader::HEADER_SIZE + 8;

/// The fields of compacted data (`data`, mapped at `data_base`) that point outside it, i.e. into
/// a dependency region, as 8-byte word indices into `data`. The object walk is the reader's
/// (`region_reader`'s layouts).
fn dep_ref_words(data: &[u8], data_base: u64) -> Result<Vec<u32>, String> {
    let word = |o: usize| -> Result<u64, String> {
        data.get(o..o + 8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .ok_or_else(|| "truncated image".to_string())
    };
    let end = data_base + data.len() as u64;
    let mut out = Vec::new();
    let field = |o: usize, out: &mut Vec<u32>| -> Result<(), String> {
        let v = word(o)?;
        if v & 1 == 0 && v != 0 && !(data_base..end).contains(&v) {
            out.push(u32::try_from(o / 8).map_err(|_| "image too large")?);
        }
        Ok(())
    };
    field(0, &mut out)?;
    let mut next = 8usize;
    while next < data.len() {
        let h = word(next)?;
        let (cs_sz, other, tag) = ((h >> 32) as u16 as usize, (h >> 48) as u8, (h >> 56) as u8);
        let sz = match tag {
            0..=243 => {
                for i in 0..other as usize {
                    field(next + 8 + 8 * i, &mut out)?;
                }
                cs_sz
            }
            245 => {
                let n = ((word(next + 16)? >> 16) & 0xffff) as usize;
                for i in 0..n {
                    field(next + 24 + 8 * i, &mut out)?;
                }
                24 + 8 * n
            }
            246 => {
                let (n, cap) = (word(next + 8)? as usize, word(next + 16)? as usize);
                for i in 0..n {
                    field(next + 24 + 8 * i, &mut out)?;
                }
                24 + 8 * cap
            }
            248 => 24 + word(next + 16)? as usize * other as usize,
            249 => 32 + word(next + 16)? as usize,
            250 => 24 + 8 * ((word(next + 8)? >> 32) as u32 as i32).unsigned_abs() as usize,
            251 => {
                // an unevaluated thunk's closure (always in the image), else its value
                field(next + if word(next + 8)? == 0 { 16 } else { 8 }, &mut out)?;
                24
            }
            252 => {
                field(next + 8, &mut out)?;
                24
            }
            244 | 253 => {
                field(next + 8, &mut out)?;
                16
            }
            t => return Err(format!("object with tag {t} in an image")),
        };
        if sz == 0 {
            return Err("object of size 0 in an image".into());
        }
        next = sz
            .checked_next_multiple_of(8)
            .and_then(|s| next.checked_add(s))
            .ok_or("object size overflow in an image")?;
    }
    Ok(out)
}

/// Appends the relocation table of a saved image (v3 region bytes).
fn append_dep_refs(bytes: &mut Vec<u8>) -> Result<(), String> {
    let base = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) + DATA_OFFSET as u64;
    let size = u64::from_le_bytes(
        bytes[slean_olean_abi::reader::HEADER_SIZE..DATA_OFFSET]
            .try_into()
            .unwrap(),
    ) as usize;
    let words = dep_ref_words(&bytes[DATA_OFFSET..DATA_OFFSET + size], base)?;
    bytes.reserve(4 * words.len() + 16);
    for w in &words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    bytes.extend_from_slice(&(words.len() as u64).to_le_bytes());
    bytes.extend_from_slice(RELOC_MAGIC);
    Ok(())
}

/// Points the image's references into the regions `moved` at where those regions are (their
/// `begin`), through the relocation table at the end of the image bytes at `buffer`. `false` if
/// the image has no valid table.
///
/// # Safety
/// `buffer` points to `size` bytes that are writable and not otherwise referenced during the
/// call (the image being loaded, before any object in it is handed out).
unsafe fn fix_dep_refs(buffer: *mut u8, size: usize, moved: &[RegionView]) -> bool {
    // SAFETY: `buffer[..size]` is ours (the caller's contract); the table's word indices are
    // checked against `data_words`, so every write stays inside the data area before the table.
    unsafe {
        let bytes = std::slice::from_raw_parts(buffer, size);
        if size < DATA_OFFSET + 16 || &bytes[size - 8..] != RELOC_MAGIC {
            return false;
        }
        let n = u64::from_le_bytes(bytes[size - 16..size - 8].try_into().unwrap()) as usize;
        let Some(table) = (size - 16).checked_sub(4 * n) else {
            return false;
        };
        let data = buffer.add(DATA_OFFSET) as *mut u64;
        let data_words = (table.saturating_sub(DATA_OFFSET)) / 8;
        let mut moved = moved.to_vec();
        moved.sort_by_key(|d| d.base_addr);
        for i in 0..n {
            let w = u32::from_le_bytes(bytes[table + 4 * i..table + 4 * i + 4].try_into().unwrap())
                as usize;
            if w >= data_words {
                return false;
            }
            let v = *data.add(w) as usize;
            let j = moved.partition_point(|d| d.base_addr <= v);
            if let Some(d) = j.checked_sub(1).map(|j| &moved[j])
                && v < d.base_addr + d.size
            {
                *data.add(w) = (d.begin + (v - d.base_addr)) as u64;
            }
        }
        true
    }
}

/// spec 011 FR16: the address an image of `fingerprint` is compacted at: the first of its candidate
/// addresses (`base_address` of the fingerprint's hash, then of its hash with 1, 2, ...) whose
/// `window` bytes overlap none of the dependency regions `deps` (base address, size). The first
/// candidate is the one every image had before: a 262 MB `import Mathlib` image at a hash-chosen
/// address overlapped one of its 8,700 dependency regions for about 1 binary in 50, and could never
/// be saved (its pointers into the region read as pointers into the image).
pub fn image_base(
    fingerprint: &str,
    deps: &[(usize, usize)],
    window: usize,
) -> Result<usize, String> {
    let (n, base) = (0u64..1 << 16)
        .map(|n| {
            let mut h = std::hash::DefaultHasher::new();
            h.write(fingerprint.as_bytes());
            if n > 0 {
                h.write_u64(n);
            }
            (n, base_address(h.finish()) as usize)
        })
        .find(|&(_, base)| base != 0 && !overlaps(base, window, deps))
        .ok_or("no address window free of the dependency regions for the image")?;
    if slean_base::log("image-stats").is_some() {
        stats!(
            "slean-image: compacting at candidate {n} ({base:#x}){}",
            if n > 0 {
                ": the earlier ones overlap a dependency region"
            } else {
                ""
            }
        );
    }
    Ok(base)
}

/// Whether `[base, base + len)` overlaps one of the regions `deps` (base address, size).
fn overlaps(base: usize, len: usize, deps: &[(usize, usize)]) -> bool {
    deps.iter()
        .any(|&(b, size)| base < b.saturating_add(size) && b < base.saturating_add(len))
}

/// Snapshot `root` into the image file `path` (written to a temporary name and renamed into
/// place), with `fingerprint` checked again on load. Objects of `deps` are referenced, not
/// copied. Fails on objects that cannot be compacted (external objects).
/// `extra`, when given (spec 011 FR19: the imports' initializers' state), is kept as the root's
/// third field.
///
/// # Safety
/// `root` is a valid Lean object (borrowed) whose graph is not mutated during the call, and
/// `deps` describe regions mapped for the whole call.
/// `extra`, when given, is a valid Lean object (borrowed), not mutated during the call either.
pub unsafe fn save_image(
    path: &Path,
    fingerprint: &str,
    root: b_lean_obj_arg,
    extra: Option<b_lean_obj_arg>,
    deps: Vec<RegionView>,
) -> Result<(), String> {
    // SAFETY: `pair` is a fresh two-field constructor that owns its fields (`root` retained for
    // it) and is released once compacted; the compactor reads `root`'s graph, valid by the
    // caller's contract.
    unsafe {
        let mut deps = deps;
        deps.sort_by_key(|d| d.begin);
        // where the image's references into the dependencies point: their base addresses
        let deps_at_base: Vec<(usize, usize)> =
            deps.iter().map(|d| (d.base_addr, d.size)).collect();
        // spec 011 FR16: compacted where it overlaps no dependency region, which its pointers into
        // the dependencies could otherwise not be told from its own: a window of 1 GiB first, then,
        // should the image be larger and overlap one, a window twice its size
        let mut window = 1usize << 30;
        let bytes = loop {
            let base = image_base(fingerprint, &deps_at_base, window)?;
            let mut compactor = Compactor::new(base as u64);
            compactor.allow_closures = true;
            let mut st = SaveState {
                compactor,
                deps: deps.clone(),
                libs: loaded_libs(),
                // an unevaluated thunk stays unevaluated: forcing it at save time would move its
                // evaluation (and allocations, i.e. heartbeats) out of the command that forces it
                lazy_thunks: true,
                // except a thunk of code the image cannot name (a Rust closure: spec 017 FR23's
                // lazy imported states, which restore the heartbeats they use)
                keep_lazy: exported_code,
                replacements: Default::default(),
            };
            let pair = lean_alloc_ctor(0, if extra.is_some() { 3 } else { 2 }, 0);
            lean_ctor_set(pair, 0, mk_string(fingerprint));
            lean_inc(root);
            lean_ctor_set(pair, 1, root);
            if let Some(x) = extra {
                lean_inc(x);
                lean_ctor_set(pair, 2, x);
            }
            let bytes = save_part(&mut st, pair, true);
            lean_dec(pair);
            let bytes = bytes?;
            if bytes.len() <= window || !overlaps(base, bytes.len(), &deps_at_base) {
                break bytes;
            }
            window = bytes.len() * 2;
        };
        let mut bytes = bytes;
        let t = std::time::Instant::now();
        append_dep_refs(&mut bytes)?;
        // spec 003 FR14: the whole graph validated as it will be mapped (at its base address, the
        // dependencies at theirs), the closures' code by name, then the MAC over the whole file: what
        // a load authenticates is what was validated here.
        let size = u64::from_le_bytes(
            bytes[slean_olean_abi::reader::HEADER_SIZE..DATA_OFFSET]
                .try_into()
                .unwrap(),
        ) as usize;
        let base = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) as usize;
        let data = &bytes[DATA_OFFSET..DATA_OFFSET + size];
        let code = verify::closure_code(data)?;
        verify::validate(data, base + DATA_OFFSET, &deps_at_base, &code, None)
            .map_err(|e| format!("the compacted image fails validation: {e}"))?;
        verify::append_code_names(&mut bytes, &code_names(&code)?);
        let key = verify::create_key().ok_or("no image key")?;
        verify::seal(&mut bytes, &key);
        if slean_base::log("image-stats").is_some() {
            stats!("slean-image: relocation table in {:?}", t.elapsed());
        }
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
        // spec 003 FR14: only this user may write it (a load refuses an image others may write)
        let written = {
            let mut opts = std::fs::OpenOptions::new();
            opts.write(true).create(true).truncate(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            opts.open(&tmp)
        }
        .and_then(|mut f| {
            f.write_all(&bytes)?;
            f.sync_data()?;
            #[cfg(unix)]
            {
                Ok(f)
            }
            #[cfg(windows)]
            {
                drop(f);
                Ok(())
            }
        });
        #[cfg(unix)]
        let meta = match written.and_then(|f| std::fs::rename(&tmp, path).map(|()| f)) {
            Ok(f) => f.metadata().ok(),
            Err(e) => {
                let _ = std::fs::remove_file(&tmp);
                return Err(format!("{}: {e}", path.display()));
            }
        };
        #[cfg(windows)]
        let meta = match written.and_then(|()| std::fs::rename(&tmp, path)) {
            Ok(()) => std::fs::metadata(path).ok(),
            Err(e) => {
                let _ = std::fs::remove_file(&tmp);
                return Err(format!("{}: {e}", path.display()));
            }
        };
        if let Some(meta) = meta {
            write_marker(&marker_path(path), &verify::marker(&key, &meta));
        }
        Ok(())
    }
}

/// Map the image file `path` back and return its root (owned; persistent objects), or `None`
/// when the file does not exist, is not a valid image, or was saved under another fingerprint.
/// The regions `deps` must stay loaded as long as the result is used.
///
/// # Safety
/// As [`load_image_why`].
pub unsafe fn load_image(
    path: &Path,
    fingerprint: &str,
    deps: Vec<RegionView>,
) -> Option<*mut lean_object> {
    // SAFETY: the same contract.
    unsafe {
        load_image_why(path, fingerprint, deps)
            .ok()
            .map(|(root, _)| root)
    }
}

/// [`load_image`], with why an image is not loaded, and the root's third field when the image has
/// one (spec 011 FR19: the imports' initializers' state).
///
/// # Safety
/// `deps` describe the regions mapped now, and stay mapped as long as the result is used: the
/// image's references into them are relocated to their `begin`.
pub unsafe fn load_image_why(
    path: &Path,
    fingerprint: &str,
    deps: Vec<RegionView>,
) -> Result<(*mut lean_object, Option<*mut lean_object>), String> {
    // SAFETY: `read_file_with` maps or reads the image into a buffer that every failure path below
    // releases; references into moved dependency regions are rewritten only through a validated
    // relocation table (`fix_dep_refs`), before any object is read; the root's shape (constructor
    // 0 with two fields, or three with the initializers' state, a `String` key) is checked before
    // its fields are read; the image then
    // stays mapped for the rest of the process, so the returned objects outlive the call.
    unsafe {
        let p = path.to_str().ok_or("image path is not UTF-8")?;
        if !path.exists() {
            return Err("no image".into());
        }
        // spec 003 FR14: the file's MAC under this user's key, and its closures' code by name,
        // before anything in it is mapped or trusted.
        let t_mac = std::time::Instant::now();
        let key = verify::load_key().ok_or("no image key")?;
        let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let meta = file
            .metadata()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        // The image is mapped copy-on-write: a write to the file after it is authenticated would
        // show in the mapping. Only this user may write it (its owner, not writable by others).
        #[cfg(unix)]
        let euid = libc::geteuid();
        #[cfg(not(unix))]
        let euid = 0u32;
        verify::writable_only_by_owner(&meta, euid)?;
        // Authenticated by its marker (its MAC was checked at this identity before), else by its MAC,
        // after which the marker is written for later loads.
        let marker = marker_path(path);
        let marked = std::fs::read(&marker).is_ok_and(|m| verify::marker_matches(&key, &meta, &m));
        let (body_len, names) = if marked {
            verify::open_marked(&file, meta.len())?
        } else {
            let r = verify::open_sealed(&file, meta.len(), &key)?;
            write_marker(&marker, &verify::marker(&key, &meta));
            r
        };
        drop(file);
        // the file that was authenticated: the reader must map that one (not a replacement), unchanged
        let authenticated = slean_olean_abi::archive::FileId::of_metadata(&meta);
        let code = resolve_code(&names)?;
        let mac_time = t_mac.elapsed();
        let stats = slean_base::log("image-stats").is_some();
        let moved: Vec<RegionView> = deps
            .iter()
            .filter(|d| d.begin != d.base_addr)
            .copied()
            .collect();
        let ndeps = deps.len();
        let t = std::time::Instant::now();
        // With dependency regions away from their base addresses, read as if they were not and
        // fix just the image's pointers into those (its relocation table), instead of walking
        // every object.
        let l = if moved.is_empty() {
            read_file_with(p, deps, Policy::IMAGE)?
        } else {
            let at_base: Vec<RegionView> = deps
                .iter()
                .map(|d| RegionView {
                    begin: d.base_addr,
                    ..*d
                })
                .collect();
            let l = read_file_with(p, at_base, Policy::IMAGE)?;
            if !fix_dep_refs(l.buffer, body_len.min(l.size), &moved) {
                slean_olean_abi::reader::release(l.buffer, l.size, l.is_mmap);
                read_file_with(p, deps, Policy::IMAGE)?
            } else {
                l
            }
        };
        if slean_olean_abi::reader::read_identity(p) != Some(authenticated) {
            slean_olean_abi::reader::release(l.buffer, l.size, l.is_mmap);
            return Err("the image file changed while it was loaded".into());
        }
        let moved = moved.len();
        if stats {
            stats!(
                "slean-image: loaded {} bytes in {:?} ({}; {moved} of {ndeps} dependency regions not at their base address)",
                l.size,
                t.elapsed(),
                if l.is_mmap && moved == 0 {
                    "mapped"
                } else if l.is_mmap {
                    "mapped, relocated"
                } else {
                    "read, relocated"
                },
            );
        }
        let t_valid = std::time::Instant::now();
        // spec 003 FR14: the authenticated graph is the one its save validated; its closures, found
        // through the region's closure table, must point at the code its names resolve to here.
        let valid = (|| {
            let at = |o: usize, n: usize| {
                o.checked_add(n)
                    .is_some_and(|e| e <= body_len.min(l.size))
                    .then(|| std::slice::from_raw_parts(l.buffer.add(o), n))
            };
            let size = at(slean_olean_abi::reader::HEADER_SIZE, 8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap()) as usize)
                .ok_or("truncated image")?;
            let data = at(DATA_OFFSET, size).ok_or("data section out of bounds")?;
            let table = DATA_OFFSET + size;
            let n = at(table, 4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize)
                .ok_or("truncated closure table")?;
            let offsets = at(table + 4, 8 * n).ok_or("truncated closure table")?;
            verify::check_closures(data, offsets, &code)
        })();
        if let Err(why) = valid {
            slean_olean_abi::reader::release(l.buffer, l.size, l.is_mmap);
            return Err(why);
        }
        if stats {
            stats!(
                "slean-image: authenticated in {mac_time:?} ({} closure functions), closures checked in {:?}",
                code.len(),
                t_valid.elapsed()
            );
        }
        let pair = l.root;
        let ok = !lean_is_scalar(pair)
            && lean_ptr_tag(pair) == 0
            && (2..=3).contains(&lean_ctor_num_objs(pair))
            && {
                let s = lean_ctor_get(pair, 0);
                !lean_is_scalar(s)
                    && lean_ptr_tag(s) == LeanString
                    && CStr::from_ptr(lean_string_cstr(s) as *const std::ffi::c_char).to_bytes()
                        == fingerprint.as_bytes()
            };
        if !ok {
            slean_olean_abi::reader::release(l.buffer, l.size, l.is_mmap);
            return Err("the image holds another key".into());
        }
        // The image stays mapped for the rest of the process, as imported regions do.
        let extra = (lean_ctor_num_objs(pair) == 3).then(|| lean_ctor_get(pair, 2));
        Ok((lean_ctor_get(pair, 1), extra))
    }
}

/// Whether a shared library that can hold compiled modules was loaded: an ahead-of-time library
/// ([`load_aot_libraries`]), or one `Lean.loadDynlib` or a plugin loaded ([`note_native_library`]).
/// Their modules' native initializers run when an import runs them (`runModInit`), so a hit then
/// runs every module's (lean-patches/0040).
static NATIVE_LIBRARIES: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Records that a shared library that can hold compiled modules was loaded (`Lean.loadDynlib`,
/// plugins).
pub fn note_native_library() {
    NATIVE_LIBRARIES.store(true, std::sync::atomic::Ordering::Release);
}

/// Loads the ahead-of-time libraries of the imported modules (decided once their files are read,
/// loaded at the first native call otherwise), before an import's key is computed: the key names
/// them and a saved image's closures point into them.
fn load_aot_libraries() {
    if slean_ir::jit::aot::ensure_loaded()
        .iter()
        .any(Result::is_ok)
    {
        note_native_library();
    }
}

/// `importImageNativeInits : IO Bool` (lean-patches/0040): whether an image hit runs every
/// module's native initializer.
///
/// # Safety
/// Called by compiled Lean (no arguments).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_native_inits() -> lean_obj_res {
    let b = NATIVE_LIBRARIES.load(std::sync::atomic::Ordering::Acquire);
    use slean_rt::frame::Owned;
    Owned::io_ok(Owned::boxed(usize::from(b))).into_raw()
}

/// The image file of an import fingerprint.
pub fn import_image_path(fingerprint: &str) -> Option<PathBuf> {
    Some(image_dir()?.join(format!("{fingerprint}.img")))
}

/// Writes `<event> <fingerprint> <pid>` to the `image` log (`SLEAN_LOG=image[=<file>]`), if on (one
/// `write` in append mode, so concurrent processes do not interleave lines).
fn log_event(event: &str, fp: &str) {
    let Some(log) = slean_base::log("image") else {
        return;
    };
    log.write(&format!("{event} {fp} {}\n", std::process::id()));
}

/// [`log_event`] in the name of process `pid` (the importing process, for a save its child writes).
fn log_event_pid(event: &str, fp: &str, pid: u32) {
    let Some(log) = slean_base::log("image") else {
        return;
    };
    log.write(&format!("{event} {fp} {pid}\n"));
}

/// [`log_event_pid`] with a reason after the pid (`save-failed <fingerprint> <pid> <why>`).
fn log_event_pid_why(event: &str, fp: &str, pid: u32, why: &str) {
    let Some(log) = slean_base::log("image") else {
        return;
    };
    let why = why.replace('\n', " ");
    log.write(&format!("{event} {fp} {pid} {why}\n"));
}

/// [`log_event`] with a reason after the pid (`reject <fingerprint> <pid> <why>`).
fn log_event_why(event: &str, fp: &str, why: &str) {
    let Some(log) = slean_base::log("image") else {
        return;
    };
    let why = why.replace('\n', " ");
    log.write(&format!("{event} {fp} {} {why}\n", std::process::id()));
}

/// Marks `path` as just used (its modification time orders eviction).
fn touch(path: &Path) {
    if let Ok(f) = std::fs::File::options().append(true).open(path) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
}

/// The verification marker file of the image `image` (spec 011 FR11): `<key>.ok`. Its modification
/// time is also the image's last use, for eviction: touching the image itself would change its
/// identity, which the marker certifies.
pub fn marker_path(image: &Path) -> PathBuf {
    image.with_extension("ok")
}

/// Writes the marker file `path` (mode 0600, through a temporary name), best effort: without it the
/// next load checks the image's MAC again.
fn write_marker(path: &Path, m: &[u8; 32]) {
    let tmp = path.with_extension(format!("ok.tmp.{}", std::process::id()));
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let written = opts.open(&tmp).and_then(|mut f| f.write_all(m));
    if written.and_then(|_| std::fs::rename(&tmp, path)).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// Evicts the least recently used images of `dir` until they total at most `max_bytes`, never
/// `keep`.
pub fn evict(dir: &Path, max_bytes: u64, keep: &Path) {
    expire_markers(dir, MARKER_DAYS);
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut images: Vec<(std::time::SystemTime, u64, PathBuf, bool)> = entries
        .filter_map(|e| {
            let e = e.ok()?;
            let p = e.path();
            if p.extension()? != "img" {
                return None;
            }
            let m = e.metadata().ok()?;
            let saved = m.modified().ok();
            // last use: the marker's time when there is one (loads touch it, not the image)
            let marker = std::fs::metadata(marker_path(&p))
                .and_then(|o| o.modified())
                .ok();
            let used = marker.max(saved)?;
            // never loaded since it was saved: its marker no later than a moment after the image
            let unused = match (marker, saved) {
                (Some(m), Some(s)) => m <= s + std::time::Duration::from_secs(2),
                _ => true,
            };
            Some((used, m.len(), p, unused))
        })
        .collect();
    let mut total: u64 = images.iter().map(|i| i.1).sum();
    images.sort();
    for (_, len, p, unused) in images {
        if total <= max_bytes {
            break;
        }
        if p != keep && std::fs::remove_file(&p).is_ok() {
            let _ = std::fs::remove_file(marker_path(&p));
            let _ = std::fs::remove_file(key_files::files_path(&p));
            if let Some(key) = p.file_stem().and_then(|k| k.to_str()) {
                bases::remove(dir, key);
            }
            // spec 011 FR20: an image evicted before any process loaded it marks its key
            if unused {
                let _ = std::fs::write(p.with_extension("evicted"), b"");
            }
            total -= len;
        }
    }
}

/// spec 011 FR23: how long a key's marker (`.seen`, `.evicted`, `.toobig`, `.unsaveable`) is kept
/// unchanged before eviction removes it.
const MARKER_DAYS: u64 = 30;

/// spec 011 FR23: removes the markers of keys none changed in `days` days, and the records of
/// images no longer there (`.files` without its `.img`, older than ten minutes: a save writes its
/// record first). A key's marker only shapes its next save, and a directory of builds' keys kept
/// one per import set ever seen (5,884 after industry20's 20 projects).
pub fn expire_markers(dir: &Path, days: u64) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let now = std::time::SystemTime::now();
    let age = |p: &Path| {
        std::fs::metadata(p)
            .and_then(|m| m.modified())
            .ok()
            .and_then(|t| now.duration_since(t).ok())
    };
    for e in entries.flatten() {
        let p = e.path();
        let Some(ext) = p.extension().and_then(|x| x.to_str()) else {
            continue;
        };
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with("build-") {
            // spec 011 FR24: a build's slot and byte count, a day after it last saved
            if age(&p).is_some_and(|a| a.as_secs() > 24 * 3600) {
                let _ = std::fs::remove_file(&p);
            }
            continue;
        }
        let old = match ext {
            "seen" | "evicted" | "toobig" | "unsaveable" => {
                age(&p).is_some_and(|a| a.as_secs() > days * 24 * 3600)
            }
            "files" => {
                !p.with_extension("img").exists() && age(&p).is_some_and(|a| a.as_secs() > 600)
            }
            // spec 011 FR26: a manifest whose image is gone
            "manifest" => {
                let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                manifest::key_of(dir, stem).is_none_or(|k| !dir.join(format!("{k}.img")).exists())
                    && age(&p).is_some_and(|a| a.as_secs() > 600)
            }
            // spec 011 FR31: an extended import's manifest whose base image is gone
            "extend" => {
                let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                manifest::extend_key_of(dir, stem)
                    .is_none_or(|k| !dir.join(format!("{k}.img")).exists())
                    && age(&p).is_some_and(|a| a.as_secs() > 600)
            }
            _ => false,
        };
        if old {
            let _ = std::fs::remove_file(&p);
        }
    }
    // spec 011 FR29: the base records of images no longer there, and torn temporary ones (a save
    // writes its image first, then its record)
    if let Ok(entries) = std::fs::read_dir(bases::dir_of(dir)) {
        for e in entries.flatten() {
            let p = e.path();
            let gone = match p.extension().and_then(|x| x.to_str()) {
                Some("base") => p
                    .file_stem()
                    .and_then(|k| k.to_str())
                    .is_none_or(|k| !dir.join(format!("{k}.img")).exists()),
                _ => true,
            };
            if gone && age(&p).is_some_and(|a| a.as_secs() > 600) {
                let _ = std::fs::remove_file(&p);
            }
        }
    }
}

fn max_bytes() -> u64 {
    slean_base::tune::<u64>("image-max-bytes").unwrap_or_else(|| slean_base::lru::budget("images"))
}

/// `slean gc` (spec 007 FR9): the image directory kept under its budget now.
pub fn gc() {
    if let Some(d) = image_dir() {
        evict(&d, max_bytes(), Path::new(""));
    }
}

/// `slean_import_image_load (imports : @& Array Import) (opts : @& Options) (trustLevel : UInt32)
/// (flags : UInt32) (moduleNames : @& Array Name) (moduleFlags : @& ByteArray) (regions : @& Array CompactedRegion) :
/// IO (Option Environment)`: the environment of a previous identical import, mapped back from
/// the cache, or `none`.
///
/// # Safety
/// Called by compiled Lean with the declared argument types, the objects borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_load(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    module_flags: b_lean_obj_arg,
    regions: b_lean_obj_arg,
) -> lean_obj_res {
    note_import();
    SAVE_FOLLOWS.store(false, std::sync::atomic::Ordering::Relaxed);
    // SAFETY: compiled Lean calls this with the extern's declared types, the objects borrowed
    // for the call; the dependency regions are the imported parts, mapped for the process.
    unsafe {
        let found = (|| {
            if skipped_under_lake() {
                return None;
            }
            let dir = image_dir()?;
            load_aot_libraries();
            let (fp, files, set) = import_fingerprint(
                imports,
                opts,
                trust_level,
                flags,
                module_names,
                regions,
                Stage::Load,
            )
            .ok()?;
            let path = dir.join(format!("{fp}.img"));
            if !path.exists() {
                log_event("miss", &fp);
                // spec 011 FR29: the import's best base and how far it is from it
                let mflags = std::slice::from_raw_parts(
                    lean_sarray_cptr(module_flags),
                    lean_sarray_size(module_flags),
                );
                let m = module_set(set, lean_obj::ffi::borrow(&module_names), mflags);
                let base = bases::find_best_subset_base(&dir, &m);
                let delta = bases::delta(&m, base.as_ref());
                let b = base.as_ref().map_or("-", |b| b.key.as_str());
                log_event_why("base", &fp, &format!("{b} {delta}"));
                // (`SLEAN_IMAGES=always` saves every miss, as its first sighting)
                let saves = std::env::var_os("SLEAN_IMAGES").is_some_and(|v| v == "always")
                    || delta_saves(base.as_ref().map(|_| delta));
                *SMALL_DELTA.lock().unwrap_or_else(|e| e.into_inner()) =
                    (!saves).then(|| fp.clone());
                let follows = saves
                    && save_follows(
                        &path,
                        std::env::var_os("SLEAN_IMAGES").as_deref(),
                        first_import(),
                        &build_epoch().unwrap_or_default(),
                    );
                SAVE_FOLLOWS.store(follows, std::sync::atomic::Ordering::Relaxed);
                // spec 011 FR31: the base the import extends, unless its save writes an image
                // (the cold import records what its initializers change, FR19)
                *EXTEND_BASE.lock().unwrap_or_else(|e| e.into_inner()) =
                    base.filter(|_| !follows).map(|b| (fp.clone(), b));
                return None;
            }
            // spec 011 FR18: the files whose change time moved since the save still hold its bytes
            let checked = verify::load_key()
                .ok_or_else(|| "no image key".to_string())
                .and_then(|key| key_files::check(&path, &files, &key));
            if let Err(why) = checked {
                log_event_why("reject", &fp, &why);
                // stale for good under this key: removed, so that the next save writes it again
                for p in [
                    key_files::files_path(&path),
                    marker_path(&path),
                    path.clone(),
                ] {
                    let _ = std::fs::remove_file(p);
                }
                bases::remove(&dir, &fp);
                return None;
            }
            let env = match load_image_why(&path, &fp, dep_regions(regions)) {
                Ok((env, state)) => {
                    // spec 011 FR19: the initializers' state, for `slean_import_image_init_restore`
                    init_state::set_loaded(state.map(|s| lean_obj::ffi::from_raw(s)));
                    env
                }
                Err(why) => {
                    log_event_why("reject", &fp, &why);
                    return None;
                }
            };
            log_event("hit", &fp);
            touch(&marker_path(&path));
            // spec 011 FR26: a hit after the walk writes the manifest the next import finds the image with
            note_manifest(
                &dir,
                &fp,
                &files,
                import_shape(
                    lean_obj::ffi::borrow(&module_names),
                    lean_obj::ffi::borrow(&regions),
                    &dep_regions(regions),
                ),
            );
            Some(env)
        })();
        let r = match found {
            Some(env) => {
                let some = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(some, 0, env);
                some
            }
            None => lean_box(0),
        };
        lean_io_result_mk_ok(r)
    }
}

/// spec 011 FR10: the exclusive right to save one key: an `flock` on `<key>.saving`, which the
/// kernel releases when the holding process dies (a saver killed with its parent's process group,
/// as a harness that cleans up after the program does, left a lock file every later save took for
/// held, 30 minutes long), the file removed when the lock is dropped. Concurrent processes importing
/// the same set (a parallel build's `lean` workers) would otherwise each compact and write the same
/// image. Elsewhere than on Unix, the file is created with `O_EXCL` and a lock older than
/// [`STALE_LOCK`] is taken over.
pub struct SaveLock {
    path: PathBuf,
    /// The locked file (Unix): the lock lasts as long as an open copy of it does, this process's
    /// or a child's it forked.
    #[cfg(unix)]
    _file: Option<std::fs::File>,
    /// Whether dropping the lock leaves the file to the child that saves (`close_in_parent`).
    in_child: bool,
}

/// How long a `.saving` lock may stand before another process takes it over (not on Unix, whose
/// lock dies with its holder).
#[cfg(not(unix))]
const STALE_LOCK: std::time::Duration = std::time::Duration::from_secs(30 * 60);

impl SaveLock {
    /// The lock of the image at `image`, unless another process holds it.
    #[cfg(unix)]
    pub fn acquire(image: &Path) -> Option<SaveLock> {
        use std::os::unix::io::AsRawFd;
        let path = image.with_extension("saving");
        let file = std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(false)
            .open(&path)
            .ok()?;
        // SAFETY: `flock` on a descriptor this function owns, open for the call.
        if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
            return None;
        }
        Some(SaveLock {
            path,
            _file: Some(file),
            in_child: false,
        })
    }

    /// The lock of the image at `image`, unless another process holds it.
    #[cfg(not(unix))]
    pub fn acquire(image: &Path) -> Option<SaveLock> {
        let path = image.with_extension("saving");
        for _ in 0..2 {
            match std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(_) => {
                    return Some(SaveLock {
                        path,
                        in_child: false,
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    let stale = std::fs::metadata(&path)
                        .and_then(|m| m.modified())
                        .ok()
                        .and_then(|t| t.elapsed().ok())
                        .is_some_and(|age| age > STALE_LOCK);
                    if !stale {
                        return None;
                    }
                    let _ = std::fs::remove_file(&path);
                }
                Err(_) => return None,
            }
        }
        None
    }
}

impl SaveLock {
    /// Removes the lock file (what dropping the lock does), for the child that saves in the
    /// background; its copy of the locked file closes when it exits.
    fn release(&self) {
        let _ = std::fs::remove_file(&self.path);
    }

    /// The importing process's copy of a lock its child saves under: closed without removing the
    /// file or unlocking (the child's copy of the open file keeps the lock until the child is done
    /// or dead).
    fn close_in_parent(mut self) {
        self.in_child = true;
    }
}

impl Drop for SaveLock {
    fn drop(&mut self) {
        // (the file, Unix, closes after: the lock is released once the file is gone)
        if !self.in_child {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

/// spec 011 FR9: the imports this process started (its `slean_import_image_load` calls). Only a
/// process's first import saves an image: a later import's environment reaches the objects of
/// the imports before it, so its snapshot walks them all (a re-import in one process walked
/// 55,100,874 objects, 1.96 GB, against 1,918,879, 86 MB, for the same set in a fresh process,
/// and bigger sets ran for many minutes).
static IMPORTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Records an import starting (its image lookup).
fn note_import() {
    IMPORTS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// Whether the current import is the process's first, the only one that may save an image.
pub fn first_import() -> bool {
    IMPORTS.load(std::sync::atomic::Ordering::Relaxed) <= 1
}

/// Forgets the imports so far, as if the process were new: for tests standing for several
/// processes.
#[doc(hidden)]
pub fn forget_imports() {
    IMPORTS.store(0, std::sync::atomic::Ordering::Relaxed);
}

/// `slean_import_image_save (imports : @& Array Import) (opts : @& Options) (trustLevel : UInt32)
/// (flags : UInt32) (moduleNames : @& Array Name) (moduleFlags : @& ByteArray) (regions : @& Array CompactedRegion)
/// (env : @& Environment) : IO Bool`: snapshot `env` for later identical imports; `false` when
/// images are disabled or `env` cannot be snapshotted.
///
/// # Safety
/// Called by compiled Lean with the declared argument types, the objects borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_save(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    module_flags: b_lean_obj_arg,
    regions: b_lean_obj_arg,
    env: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: compiled Lean calls this with the extern's declared types, the objects borrowed
    // for the call (`env` is not mutated while it is snapshotted: the caller holds it).
    unsafe {
        // spec 011 FR19: what the imports' initializers changed, recorded for this image (if any)
        let state = init_state::take_pending();
        let saved = (|| {
            if !saving(std::env::var_os("SLEAN_IMAGES").as_deref())
                || skipped_under_lake()
                // spec 017 FR54: a module a pack built (a region of no bytes) lives on the heap: an
                // image would compact the whole import again (`import Mathlib`: minutes)
                || dep_regions(regions).iter().any(|r| r.size == 0)
            {
                return None;
            }
            let dir = image_dir()?;
            load_aot_libraries();
            let (fp, files, set) = import_fingerprint(
                imports,
                opts,
                trust_level,
                flags,
                module_names,
                regions,
                Stage::Save,
            )
            .ok()?;
            let path = dir.join(format!("{fp}.img"));
            if path.exists() {
                return Some(());
            }
            // spec 011 FR9: a re-import in this process saves nothing.
            if !first_import() {
                log_event("reimport", &fp);
                return None;
            }
            // spec 011 FR29: an import within `SAVE_MIN_DELTA` modules of its best base extends it
            if SMALL_DELTA
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .as_deref()
                == Some(fp.as_str())
            {
                log_event("small-delta", &fp);
                return None;
            }
            // the first miss of a key only leaves a marker (unless `SLEAN_IMAGES=always`)
            // spec 011 FR13: a key whose environment cannot be an image is not compacted again
            let unsaveable = path.with_extension("unsaveable");
            if unsaveable.exists() {
                log_event("unsaveable", &fp);
                return None;
            }
            let seen = path.with_extension("seen");
            let always = std::env::var_os("SLEAN_IMAGES").is_some_and(|v| v == "always");
            if !always {
                // spec 011 FR20: a key whose image was evicted before any process loaded it (the
                // directory's budget cannot hold it with the rest) is not saved again soon, and
                // gets no new marker (its save removed the old one)
                if recently_evicted(&path.with_extension("evicted"), evicted_window()) {
                    log_event("evicted", &fp);
                    return None;
                }
                // spec 011 FR21: nor a key whose image was over a quarter of the budget
                if std::fs::read_to_string(path.with_extension("toobig"))
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok())
                    .is_some_and(|size| too_big(size, max_bytes()))
                {
                    log_event("too-big", &fp);
                    return None;
                }
                // spec 011 FR12: saved on a key's recurrence, not by a second module of the build
                // that first saw it
                let build = build_epoch().unwrap_or_default();
                match recurrence(std::fs::read(&seen).ok().as_deref(), &build) {
                    Sighting::First => {
                        std::fs::create_dir_all(seen.parent()?).ok()?;
                        std::fs::write(&seen, build.as_bytes()).ok()?;
                        log_event("marker", &fp);
                        return None;
                    }
                    Sighting::SameBuild => {
                        log_event("same-build", &fp);
                        return None;
                    }
                    Sighting::Recurrence => {}
                }
                // spec 011 FR25: nor a key whose image would evict one used since the key was
                // first seen (its marker's time): the directory then holds images in more demand
                let first_seen = std::fs::metadata(&seen)
                    .and_then(|m| m.modified())
                    .unwrap_or(std::time::SystemTime::UNIX_EPOCH);
                if full_of_newer_uses(&dir, max_bytes(), first_seen) {
                    log_event("full", &fp);
                    return None;
                }
                // spec 011 FR22: nor, in a Lake build, a key covering files the build wrote
                if lake_start_unix().is_some_and(|start| covers_fresh_outputs(&files, start)) {
                    log_event("fresh-outputs", &fp);
                    return None;
                }
            }
            // spec 011 FR10: one process saves a key at a time; the others skip without waiting.
            // (The directory may not exist yet: `SLEAN_IMAGES=always` writes no marker first.)
            std::fs::create_dir_all(path.parent()?).ok()?;
            // spec 011 FR24: a Lake build saves at most `build_savers()` images at a time (the
            // others skip), and stops once its images add up to half the budget
            let build_slot = match build_epoch() {
                Some(epoch) if !always => {
                    let tag = dir.join(format!("build-{}", build_tag(&epoch)));
                    let Some((slot, bytes)) = take_build_slot(&tag, build_savers()) else {
                        log_event("build-busy", &fp);
                        return None;
                    };
                    if build_budget_spent(build_saved_bytes_all(&tag, build_savers()), max_bytes())
                    {
                        log_event("build-budget", &fp);
                        return None;
                    }
                    Some((slot, bytes))
                }
                _ => None,
            };
            let Some(_lock) = SaveLock::acquire(&path) else {
                log_event("busy", &fp);
                return None;
            };
            // saved by the previous holder meanwhile
            if path.exists() {
                return Some(());
            }
            let importer = std::process::id();
            // spec 011 FR29: the module set the image's base record holds
            let mflags = std::slice::from_raw_parts(
                lean_sarray_cptr(module_flags),
                lean_sarray_size(module_flags),
            );
            let set = module_set(set, lean_obj::ffi::borrow(&module_names), mflags);
            // writes the image, then logs it as the importing process, removes the key's
            // first-sighting marker and evicts; an environment that cannot be an image leaves
            // `unsaveable`
            let save = || -> Option<()> {
                if slean_base::log("image-stats").is_some() {
                    let t = std::time::Instant::now();
                    let c = census(env, &dep_regions(regions));
                    stats!("slean-image census ({:?}): {c:?}", t.elapsed());
                }
                // spec 011 FR18: the covered files' change times and digests, before the image (a record
                // without its image is never read)
                let t = std::time::Instant::now();
                let recorded = verify::create_key()
                    .ok_or_else(|| "no image key".to_string())
                    .and_then(|key| key_files::record(&path, &files, &key));
                if slean_base::log("image-stats").is_some() {
                    stats!(
                        "slean-image: recorded {} files in {:?} ({:?} unknown)",
                        files.len(),
                        t.elapsed(),
                        recorded
                    );
                }
                if let Err(why) = recorded {
                    log_event_pid_why("save-failed", &fp, importer, &why);
                    return None;
                }
                let t = std::time::Instant::now();
                // spec 011 FR19: an initializers' state the image cannot take costs the state only,
                // never the image. Its `[init]` values holding an external object are left out
                // before compacting (their declarations run again on a hit): a compaction refused
                // on one costs as much as the save (5 s of import Mathlib's 10 s, olean/db), the
                // walk finding them 0.1 s. A state still refused saves without it.
                let stats = slean_base::log("image-stats").is_some();
                let kept: Option<lean_obj::Obj> = match &state {
                    None => None,
                    Some(s) => {
                        let mut skip = init_state::skipped();
                        skip.push(env as usize);
                        match init_state::without_refused(s, &skip) {
                            Ok(None) => Some(s.clone()),
                            Ok(Some((r, n))) => {
                                if stats {
                                    stats!(
                                        "slean-image: kept the initializers' state without {n} [init] values holding an external object (run again on a hit)"
                                    );
                                }
                                Some(r)
                            }
                            Err(why) => {
                                if stats {
                                    let names = init_state::refused_entries(s, 1 << 20, &skip);
                                    stats!(
                                        "slean-image: saved without the initializers' state: entries holding an external object: {}; {why}",
                                        names.join(", ")
                                    );
                                }
                                None
                            }
                        }
                    }
                };
                let kept_raw = kept.as_ref().map(lean_obj::ffi::as_raw);
                let saved =
                    save_image(&path, &fp, env, kept_raw, dep_regions(regions)).or_else(|e| {
                        if kept.is_none() {
                            return Err(e);
                        }
                        if stats {
                            stats!("slean-image: saved without the initializers' state: {e}");
                        }
                        save_image(&path, &fp, env, None, dep_regions(regions))
                    });
                if let Err(e) = saved {
                    log_event_pid_why("save-failed", &fp, importer, &e);
                    // not a failure to write the file (`<path>: <error>`): the environment itself
                    // cannot be an image, and will not be at the next import of this key either
                    if !e.starts_with(&path.display().to_string()) {
                        let _ = std::fs::write(&unsaveable, e.as_bytes());
                        let _ = std::fs::remove_file(&seen);
                    }
                    if slean_base::log("image-stats").is_some() {
                        stats!("slean-image: not saved: {e}");
                    }
                    return None;
                }
                log_event_pid("save", &fp, importer);
                let size = std::fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
                if let Some((slot, bytes)) = &build_slot {
                    add_build_saved_bytes(bytes, size);
                    slot.release();
                }
                if slean_base::log("image-stats").is_some() {
                    stats!("slean-image: saved {size} bytes in {:?}", t.elapsed());
                }
                let _ = std::fs::remove_file(&seen);
                let _ = std::fs::remove_file(path.with_extension("evicted"));
                // spec 011 FR21: an image over a quarter of the budget is not kept, and its key not
                // saved again (its size recorded)
                if too_big(size, max_bytes()) {
                    let _ = std::fs::remove_file(&path);
                    let _ = std::fs::remove_file(marker_path(&path));
                    let _ = std::fs::remove_file(key_files::files_path(&path));
                    let _ = std::fs::write(path.with_extension("toobig"), size.to_string());
                    log_event_pid("too-big-saved", &fp, importer);
                    return None;
                }
                // spec 011 FR29: its base record, then the directory under its budget
                bases::write(path.parent()?, &fp, &set);
                evict(path.parent()?, max_bytes(), &path);
                // spec 011 FR26: the manifest of a hit without the walk, under the import's pre-key
                note_manifest(
                    path.parent()?,
                    &fp,
                    &files,
                    import_shape(
                        lean_obj::ffi::borrow(&module_names),
                        lean_obj::ffi::borrow(&regions),
                        &dep_regions(regions),
                    ),
                );
                Some(())
            };
            // spec 011 FR15: written by a child process, off the import's critical path; the
            // child releases the lock
            if in_background(&save, &_lock) {
                _lock.close_in_parent();
                if let Some((slot, _)) = build_slot {
                    slot.close_in_parent();
                }
                return Some(());
            }
            save()
        })();
        lean_io_result_mk_ok(lean_box(usize::from(saved.is_some())))
    }
}

/// spec 011 FR15: runs `save` in a child process, on Linux and unless `SLEAN_DEBUG=image-sync`,
/// when every other thread of this process is known to hold nothing: whether it did (the caller then
/// forgets its `lock`, which the child releases once it has saved). The child forks the
/// one that saves and exits at once, reaped here, so the saving process outlives no wait and leaves
/// no zombie; it works on a copy-on-write snapshot of this process, whose import goes on as soon
/// as the first child has exited. Saving an image took the import 1.5 s of CPU and wall time for
/// `import Lean`. The child that saves dies after 10 minutes, should it wait for a lock a thread
/// of this process held at the fork.
fn in_background(save: &impl Fn() -> Option<()>, lock: &SaveLock) -> bool {
    #[cfg(target_os = "linux")]
    {
        if slean_base::debug("image-sync") {
            return false;
        }
        // Only when every other thread of the process is known to hold nothing: the task manager's idle
        // workers and the threads waiting for a task, kept so (its lock held across the fork), and
        // `lean_main`'s own thread, blocked joining the shell's. Another thread (a busy worker, a pool
        // of another library) may hold a lock of the C library, its loader or Rust's, which the children
        // would wait for.
        slean_rt::task::with_workers_parked(|holding_nothing| {
            let known = 1 + holding_nothing + usize::from(slean_rt::init::waiting_main_thread());
            threads() == Some(known) && fork_save(save, lock)
        })
        .unwrap_or(false)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (save, lock);
        false
    }
}

/// This process's threads (`/proc/self/status`).
#[cfg(target_os = "linux")]
fn threads() -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status
        .lines()
        .find_map(|l| l.strip_prefix("Threads:"))?
        .trim()
        .parse()
        .ok()
}

/// The forks of [`in_background`]: whether the child that saves was started.
#[cfg(target_os = "linux")]
fn fork_save(save: &impl Fn() -> Option<()>, lock: &SaveLock) -> bool {
    // SAFETY: the children call only `save` (allocating from this thread's heap, which
    // `fork_with_allocator` keeps usable, and from the C library, whose own locks `fork` resets)
    // and `_exit`, which runs no destructor and flushes no stream; `save` takes no lock another
    // thread of this process may hold (`alarm` ends the child that would wait forever regardless).
    unsafe {
        match slean_rt::alloc::fork_with_allocator() {
            -1 => false,
            0 => {
                if slean_rt::alloc::fork_with_allocator() == 0 {
                    // its own session and process group: a harness that kills the importing
                    // process's group once it exits (slean-oracle's runner does) leaves the save to
                    // finish (spec 011 FR15)
                    libc::setsid();
                    libc::alarm(600);
                    let _ = save();
                    lock.release();
                }
                libc::_exit(0)
            }
            child => {
                let mut status = 0;
                while libc::waitpid(child, &mut status, 0) < 0
                    && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted
                {
                }
                true
            }
        }
    }
}

/// How a save sees its key's first-sighting marker (spec 011 FR12).
#[derive(Debug, PartialEq, Eq)]
pub enum Sighting {
    /// No marker: this is the key's first sighting (the marker is written).
    First,
    /// A marker of this process's own Lake build: another module of the build saw the key first.
    SameBuild,
    /// A marker from another build, or from outside Lake: the key recurs, the image is saved.
    Recurrence,
}

/// The sighting a save of a key makes with the key's marker holding `marker` (`None`: no marker),
/// in the build `build` ([`build_epoch`], empty outside Lake).
pub fn recurrence(marker: Option<&[u8]>, build: &str) -> Sighting {
    match marker {
        None => Sighting::First,
        Some(m) if !build.is_empty() && m == build.as_bytes() => Sighting::SameBuild,
        Some(_) => Sighting::Recurrence,
    }
}

/// The Lake build this process belongs to, when its parent is Lake: the parent's pid, its start
/// time (since boot, in clock ticks) and the boot's id, so that no later process, build or boot
/// shares it. `None` when the parent is not Lake (`lean` run by hand, the language server): a key
/// then recurs on its next sighting, as before. Linux only (`/proc`): elsewhere `None`, the second-sighting rule.
pub fn build_epoch() -> Option<String> {
    let (ppid, start) = lake_parent()?;
    let boot = std::fs::read_to_string("/proc/sys/kernel/random/boot_id").unwrap_or_default();
    Some(format!("lake {ppid} {start} {}", boot.trim()))
}

/// `/proc/<pid>/stat`'s fields after the command name's closing parenthesis, from the third
/// (`state`): `ppid` is the fourth field, `starttime` the twenty-second.
fn proc_stat_fields(pid: &str) -> Option<Vec<String>> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let rest = s.get(s.rfind(')')? + 1..)?;
    Some(rest.split_whitespace().map(str::to_owned).collect())
}

/// The Lake process this process was started by, its pid and start time (clock ticks since boot):
/// its parent, or an ancestor through up to three wrappers (`perf stat`, `timeout`, `nice`, a
/// shell script, which may be named `lean`), never past a language server (`lean --server`: its
/// file workers are not one build).
/// spec 011 FR12: a per-module `perf stat` around each `lean` hid Lake, and with it every rule of a
/// Lake build (one save at a time, the same-build check, fresh outputs).
fn lake_parent() -> Option<(String, String)> {
    let mut pid = proc_stat_fields("self")?.get(1)?.clone();
    for _ in 0..4 {
        let comm = std::fs::read_to_string(format!("/proc/{pid}/comm")).ok()?;
        match comm.trim_end() {
            "lake" => {
                let start = proc_stat_fields(&pid)?.get(19)?.clone();
                return Some((pid, start));
            }
            "lean" => {
                let cmdline = std::fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
                if cmdline.split(|&b| b == 0).any(|a| a == b"--server") {
                    return None;
                }
            }
            _ => {}
        }
        pid = proc_stat_fields(&pid)?.get(1)?.clone();
        if pid == "0" || pid == "1" {
            return None;
        }
    }
    None
}

/// When the Lake build this process belongs to started (seconds since the epoch), when its parent
/// is Lake (`/proc/stat`'s boot time plus the parent's start time); `None` otherwise.
#[cfg(unix)]
fn lake_start_unix() -> Option<f64> {
    let (_, start) = lake_parent()?;
    let ticks: f64 = start.parse().ok()?;
    let stat = std::fs::read_to_string("/proc/stat").ok()?;
    let btime: f64 = stat
        .lines()
        .find_map(|l| l.strip_prefix("btime "))?
        .trim()
        .parse()
        .ok()?;
    // SAFETY: `sysconf` only reads a configuration value.
    let hz = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
    (hz > 0).then(|| btime + ticks / hz as f64)
}

#[cfg(not(unix))]
fn lake_start_unix() -> Option<f64> {
    None
}

/// spec 011 FR22: whether a key covers a file written after `start` (the Lake build's start): a
/// module this build compiled, which the next build of the project writes again, so an image of
/// the key would never be found.
pub fn covers_fresh_outputs(files: &[key_files::KeyFile], start: f64) -> bool {
    files.iter().any(|f| {
        f.id.is_some_and(|id| id.mtime as f64 + id.mtime_ns as f64 / 1e9 > start)
    })
}

/// spec 011 FR20: how long a key whose image was evicted unused is not saved again
/// (`SLEAN_TUNE=image-evicted-days`, default 7; 0: saved again at once).
fn evicted_window() -> std::time::Duration {
    let days = slean_base::tune::<u64>("image-evicted-days").unwrap_or(7);
    std::time::Duration::from_secs(days * 24 * 3600)
}

/// spec 011 FR20: whether `evicted` (a key's `.evicted` mark) was left less than `window` ago.
pub fn recently_evicted(evicted: &Path, window: std::time::Duration) -> bool {
    std::fs::metadata(evicted)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.elapsed().ok())
        .is_some_and(|age| age < window)
}

/// spec 011 FR21: whether an image of `size` bytes is over a quarter of the budget `max_bytes`:
/// keeping it would evict most of what the directory holds.
pub fn too_big(size: u64, max_bytes: u64) -> bool {
    size > max_bytes / 4
}

/// spec 011 FR25: whether the image directory `dir` is full (its images, plus one more of their
/// average size, over `max_bytes`) of images all used after `since`: a new image would evict one
/// of them, used more recently than the new key was first seen.
pub fn full_of_newer_uses(dir: &Path, max_bytes: u64, since: std::time::SystemTime) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    let images: Vec<(u64, std::time::SystemTime)> = entries
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            if p.extension()? != "img" {
                return None;
            }
            let m = e.metadata().ok()?;
            let marker = std::fs::metadata(marker_path(&p))
                .and_then(|o| o.modified())
                .ok();
            Some((m.len(), marker.max(m.modified().ok())?))
        })
        .collect();
    if images.is_empty() {
        return false;
    }
    let total: u64 = images.iter().map(|i| i.0).sum();
    if total + total / images.len() as u64 <= max_bytes {
        return false;
    }
    images.iter().all(|&(_, used)| used > since)
}

/// spec 011 FR24: a short name of a Lake build ([`build_epoch`]): FNV-1a of its text, in hex.
pub fn build_tag(epoch: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in epoch.bytes() {
        h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}

/// spec 011 FR24: how many images a Lake build saves at once (`SLEAN_TUNE=image-build-savers`,
/// default a quarter of the machine's threads, from one to four). One at a time stretched a
/// rebuild's saves over ten builds where a few at a time make them in one (perf-daemon, aeneas: 18
/// saves a round against 50); at most four by default, as each saver's compaction takes memory of
/// its own (about 4.8 GB for an `import Mathlib` key, olean/db's measurement) that a 192-thread
/// box's 48 would not have.
pub fn build_savers() -> usize {
    slean_base::tune::<usize>("image-build-savers")
        .filter(|&n| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map_or(1, |n| n.get() / 4)
                .clamp(1, 4)
        })
}

/// spec 011 FR24: one of a Lake build's `savers` slots (`<tag>-<i>.saving`, `tag` the build's
/// `build-<tag>` path), the first free one, with the file of the bytes its holder saved; `None`
/// when all are held.
pub fn take_build_slot(tag: &Path, savers: usize) -> Option<(SaveLock, PathBuf)> {
    (0..savers).find_map(|i| {
        let slot = PathBuf::from(format!("{}-{i}", tag.display()));
        SaveLock::acquire(&slot.with_extension("img")).map(|l| (l, slot.with_extension("bytes")))
    })
}

/// spec 011 FR24: the bytes of the images a Lake build saved so far, summed over its slots (each
/// slot's holder writes only its own `build-<tag>-<i>.bytes`).
pub fn build_saved_bytes_all(tag: &Path, savers: usize) -> u64 {
    (0..savers)
        .map(|i| build_saved_bytes(&PathBuf::from(format!("{}-{i}.bytes", tag.display()))))
        .sum()
}

/// spec 011 FR24: the bytes of the images a Lake build's slot saved so far (its `.bytes` file).
pub fn build_saved_bytes(bytes: &Path) -> u64 {
    std::fs::read_to_string(bytes)
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0)
}

/// spec 011 FR24: adds `n` to a Lake build's saved bytes (by its build slot's holder only).
pub fn add_build_saved_bytes(bytes: &Path, n: u64) {
    let _ = std::fs::write(bytes, (build_saved_bytes(bytes) + n).to_string());
}

/// spec 011 FR24: whether a Lake build's images reached half the budget `max_bytes`: more would
/// evict what the build saved itself before any load.
pub fn build_budget_spent(saved: u64, max_bytes: u64) -> bool {
    saved >= max_bytes / 2
}

/// `slean_import_image_load` and `_save`, for a binary that must keep them in its link (in place
/// of the C defaults of lean-patches/0040).
pub fn entry_points() -> [*const (); 2] {
    [
        slean_import_image_load as *const (),
        slean_import_image_save as *const (),
    ]
}

#[cfg(test)]
mod import_count_tests {
    use super::*;

    /// spec 011 FR9: only a process's first import may save: after a second import starts, the
    /// save is refused (its `reimport` line instead of a marker or an image).
    #[test]
    fn only_the_first_import_of_a_process_saves() {
        forget_imports();
        assert!(first_import());
        note_import();
        assert!(first_import(), "the first import saves");
        note_import();
        assert!(!first_import(), "a re-import does not");
        forget_imports();
        assert!(first_import());
    }
}

#[cfg(test)]
mod save_lock_tests {
    use super::*;

    /// spec 011 FR10: at most one process saves a key: of concurrent savers exactly one takes the
    /// `.saving` lock and the others skip at once; the lock goes with its holder.
    #[test]
    fn concurrent_saves_of_one_key_take_one_lock() {
        let dir = std::env::temp_dir().join(format!("slean-image-lock-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let image = dir.join("0123abcd.img");
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(16));
        let held = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let threads: Vec<_> = (0..16)
            .map(|_| {
                let (image, barrier, held) = (image.clone(), barrier.clone(), held.clone());
                std::thread::spawn(move || {
                    barrier.wait();
                    let lock = SaveLock::acquire(&image);
                    if lock.is_some() {
                        held.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    }
                    // hold it until every thread has tried
                    barrier.wait();
                    drop(lock);
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        assert_eq!(held.load(std::sync::atomic::Ordering::SeqCst), 1);
        assert!(
            !image.with_extension("saving").exists(),
            "the lock goes with its holder"
        );
        let again = SaveLock::acquire(&image);
        assert!(again.is_some());
        assert!(SaveLock::acquire(&image).is_none());
        drop(again);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod epoch_tests {
    use super::*;

    /// spec 011 FR12: a key's first sighting writes its marker; another module of the same Lake
    /// build does not save it; another build, or a run outside Lake, does.
    #[test]
    fn a_key_recurs_only_from_another_build() {
        let a = "lake 4242 777 boot";
        let b = "lake 4243 778 boot";
        assert_eq!(recurrence(None, a), Sighting::First);
        assert_eq!(recurrence(None, ""), Sighting::First);
        assert_eq!(recurrence(Some(a.as_bytes()), a), Sighting::SameBuild);
        assert_eq!(recurrence(Some(a.as_bytes()), b), Sighting::Recurrence);
        assert_eq!(recurrence(Some(a.as_bytes()), ""), Sighting::Recurrence);
        assert_eq!(recurrence(Some(b""), a), Sighting::Recurrence);
        // outside Lake (`lean` by hand): the next sighting saves, as before
        assert_eq!(recurrence(Some(b""), ""), Sighting::Recurrence);
    }

    /// spec 011 FR12: the build of a process started by Lake is Lake's (its pid first); a process
    /// whose parent is not Lake has none. The test runs itself as `lake` (a symbolic link of that
    /// name to its binary), which runs it once more as the child: directly, through wrappers named
    /// `perf` and `lean` (Lake still found), and through `lean --server` (not: a language server's
    /// file workers are not one build).
    #[test]
    #[cfg(target_os = "linux")]
    fn build_epoch_names_a_lake_parent_only() {
        let me = std::env::current_exe().unwrap();
        let this = "epoch_tests::build_epoch_names_a_lake_parent_only";
        let run = |exe: &Path, role: &str| {
            std::process::Command::new(exe)
                .args(["--exact", this, "--nocapture", "--test-threads=1"])
                .env("SLEAN_INTERNAL_EPOCH_ROLE", role)
                .output()
                .unwrap()
        };
        let epoch_of = |child: std::process::Output| -> String {
            let out = String::from_utf8_lossy(&child.stdout).to_string();
            out.lines()
                .find_map(|l| l.split_once("EPOCH:").map(|(_, e)| e.to_string()))
                .unwrap_or_else(|| {
                    panic!("no line: {out} {}", String::from_utf8_lossy(&child.stderr))
                })
        };
        match std::env::var("SLEAN_INTERNAL_EPOCH_ROLE").as_deref() {
            Ok("child") => println!("\nEPOCH:{}", build_epoch().unwrap_or_default()),
            // a process between Lake and `lean` (`perf stat`, a shell): passes the child's line on
            Ok("wrapper") => println!("\nEPOCH:{}", epoch_of(run(&me, "child"))),
            Ok("lake") => {
                let lake = format!("lake {} ", std::process::id());
                let epoch = epoch_of(run(&me, "child"));
                assert!(epoch.starts_with(&lake), "{epoch:?}");
                // through wrappers (`perf stat`; a toolchain's `bin/lean` script), still this build
                let dir = PathBuf::from(std::env::var("SLEAN_INTERNAL_EPOCH_DIR").unwrap());
                for wrapper in ["perf", "lean"] {
                    let epoch = epoch_of(run(&dir.join(wrapper), "wrapper"));
                    assert!(epoch.starts_with(&lake), "through {wrapper}: {epoch:?}");
                }
                // not past a language server (`lean --server`, here its first argument)
                let server = {
                    use std::os::unix::process::CommandExt;
                    std::process::Command::new(dir.join("lean"))
                        .arg0("--server")
                        .args(["--exact", this, "--nocapture", "--test-threads=1"])
                        .env("SLEAN_INTERNAL_EPOCH_ROLE", "wrapper")
                        .output()
                        .unwrap()
                };
                assert_eq!(epoch_of(server), "", "through lean --server");
            }
            _ => {
                assert_eq!(build_epoch(), None, "a test's parent is not Lake");
                let dir = std::env::temp_dir().join(format!("slean-epoch-{}", std::process::id()));
                std::fs::create_dir_all(&dir).unwrap();
                for name in ["lake", "perf", "lean"] {
                    let _ = std::fs::remove_file(dir.join(name));
                    std::os::unix::fs::symlink(&me, dir.join(name)).unwrap();
                }
                let out = std::process::Command::new(dir.join("lake"))
                    .args(["--exact", this, "--nocapture", "--test-threads=1"])
                    .env("SLEAN_INTERNAL_EPOCH_ROLE", "lake")
                    .env("SLEAN_INTERNAL_EPOCH_DIR", &dir)
                    .output()
                    .unwrap();
                std::fs::remove_dir_all(&dir).unwrap();
                assert!(
                    out.status.success(),
                    "{}",
                    String::from_utf8_lossy(&out.stdout)
                );
            }
        }
    }
}

#[cfg(test)]
mod background_tests {
    use super::*;

    /// spec 011 FR15: a background save returns at once; a child process runs the save and then
    /// releases the save lock, while the caller forgets its own; with threads it cannot account for
    /// alive (a test binary's), the save stays in the process.
    #[test]
    fn saves_run_in_a_child_that_releases_the_lock() {
        let dir = std::env::temp_dir().join(format!("slean-image-bg-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let image = dir.join("k.img");
        let out = dir.join("saved");
        let lock = SaveLock::acquire(&image).unwrap();
        let lock_path = image.with_extension("saving");
        let save = || {
            std::thread::sleep(std::time::Duration::from_millis(300));
            std::fs::write(&out, std::process::id().to_string()).ok()
        };
        let t = std::time::Instant::now();
        // (a test binary runs other threads: `in_background` would save in this process)
        assert!(
            !in_background(&save, &lock),
            "threads the save cannot account for"
        );
        assert!(fork_save(&save, &lock));
        lock.close_in_parent();
        assert!(
            t.elapsed() < std::time::Duration::from_millis(250),
            "returned at once"
        );
        assert!(lock_path.exists(), "the child holds the lock");
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while lock_path.exists() && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(!lock_path.exists(), "released by the child");
        let saver: u32 = std::fs::read_to_string(&out).unwrap().parse().unwrap();
        assert_ne!(saver, std::process::id(), "saved by another process");
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod save_policy_tests {
    use super::*;
    use slean_olean_abi::archive::FileId;

    fn temp_dir(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-image-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 011 FR10: one holder at a time, and a lock file nobody holds (left by a saver that died,
    /// or by a release that raced) is taken at once, not after a timeout.
    #[test]
    #[cfg(unix)]
    fn a_lock_nobody_holds_is_taken_at_once() {
        let dir = temp_dir("policy-lock");
        let image = dir.join("k.img");
        std::fs::write(image.with_extension("saving"), b"").unwrap();
        let first = SaveLock::acquire(&image).expect("a leftover lock file is free");
        assert!(SaveLock::acquire(&image).is_none(), "held");
        drop(first);
        assert!(
            !image.with_extension("saving").exists(),
            "removed when dropped"
        );
        let again = SaveLock::acquire(&image).expect("free again");
        // a holder that dies (its file closed without the file being removed) frees it too
        again.close_in_parent();
        assert!(image.with_extension("saving").exists());
        assert!(
            SaveLock::acquire(&image).is_some(),
            "free once no copy holds it"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR20: eviction marks the key of an image no process loaded since it was saved, and
    /// only that one; the mark keeps the key from being saved for the window.
    #[test]
    fn evicting_an_unused_image_marks_its_key() {
        let dir = temp_dir("policy-evict");
        let t0 = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
        for (name, loaded) in [("unused", false), ("used", true)] {
            let img = dir.join(format!("{name}.img"));
            std::fs::write(&img, vec![0u8; 100]).unwrap();
            std::fs::File::options()
                .write(true)
                .open(&img)
                .unwrap()
                .set_modified(t0)
                .unwrap();
            let marker = marker_path(&img);
            std::fs::write(&marker, b"").unwrap();
            let used = if loaded {
                t0 + std::time::Duration::from_secs(600)
            } else {
                t0
            };
            std::fs::File::options()
                .write(true)
                .open(&marker)
                .unwrap()
                .set_modified(used)
                .unwrap();
        }
        evict(&dir, 0, Path::new(""));
        assert!(!dir.join("unused.img").exists() && !dir.join("used.img").exists());
        let mark = dir.join("unused.evicted");
        assert!(mark.exists(), "an image evicted unused marks its key");
        assert!(
            !dir.join("used.evicted").exists(),
            "a loaded image does not"
        );
        let week = std::time::Duration::from_secs(7 * 24 * 3600);
        assert!(recently_evicted(&mark, week));
        assert!(
            !recently_evicted(&mark, std::time::Duration::ZERO),
            "window 0: saved again"
        );
        assert!(!recently_evicted(&dir.join("other.evicted"), week));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR23: markers unchanged for the window and records without their image go;
    /// younger ones and records with their image stay.
    #[test]
    fn old_markers_and_orphan_records_expire() {
        let dir = temp_dir("policy-expire");
        let old = std::time::SystemTime::now() - std::time::Duration::from_secs(40 * 24 * 3600);
        let set = |name: &str, t: Option<std::time::SystemTime>| {
            let p = dir.join(name);
            std::fs::write(&p, b"").unwrap();
            if let Some(t) = t {
                std::fs::File::options()
                    .write(true)
                    .open(&p)
                    .unwrap()
                    .set_modified(t)
                    .unwrap();
            }
        };
        set("a.seen", Some(old));
        set("b.seen", None);
        set("c.evicted", Some(old));
        set("d.files", Some(old));
        set("e.files", Some(old));
        set("e.img", Some(old));
        expire_markers(&dir, 30);
        let mut left: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, ["b.seen", "e.files", "e.img"]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR26: a manifest whose image is gone expires (ten minutes after it was written); one
    /// whose image is there, or a younger one, stays.
    #[test]
    fn a_manifest_expires_with_its_image() {
        let dir = temp_dir("policy-manifest");
        let old = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
        let key = [3u8; 32];
        for (pk, img, aged) in [
            ("pk1", "e", true),
            ("pk2", "gone", true),
            ("pk3", "gone", false),
        ] {
            let m = manifest::Manifest {
                key: img.into(),
                roots: vec![],
                files: vec![],
                regions: vec![],
                inputs: vec![],
            };
            manifest::write(&dir, pk, &m, &key);
            if aged {
                std::fs::File::options()
                    .write(true)
                    .open(manifest::path(&dir, pk))
                    .unwrap()
                    .set_modified(old)
                    .unwrap();
            }
        }
        std::fs::write(dir.join("e.img"), b"").unwrap();
        expire_markers(&dir, 30);
        let mut left: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, ["e.img", "pk1.manifest", "pk3.manifest"]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR28: a compile Lake drives skips images unless `SLEAN_IMAGES=lake` or `always`
    /// asks for them; any other process keeps them (`0` is handled by `image_dir`).
    #[test]
    fn lake_driven_compiles_skip_images_unless_asked() {
        use std::ffi::OsStr;
        assert!(lake_skips(None, true));
        assert!(lake_skips(Some(OsStr::new("load")), true));
        assert!(!lake_skips(Some(OsStr::new("lake")), true));
        assert!(!lake_skips(Some(OsStr::new("always")), true));
        assert!(!lake_skips(None, false));
        assert!(!lake_skips(Some(OsStr::new("load")), false));
    }

    /// spec 011 FR25: a full directory keeps images used since a new key appeared, and gives
    /// way to it when its least recently used image is older than the key.
    #[test]
    fn a_full_directory_keeps_images_used_since_the_key_appeared() {
        let dir = temp_dir("policy-full");
        let now = std::time::SystemTime::now();
        let at = |s: u64| now - std::time::Duration::from_secs(s);
        for (name, used) in [("a", 3600), ("b", 60)] {
            let img = dir.join(format!("{name}.img"));
            std::fs::write(&img, vec![0u8; 100]).unwrap();
            std::fs::File::options()
                .write(true)
                .open(&img)
                .unwrap()
                .set_modified(at(7200))
                .unwrap();
            let marker = marker_path(&img);
            std::fs::write(&marker, b"").unwrap();
            std::fs::File::options()
                .write(true)
                .open(&marker)
                .unwrap()
                .set_modified(at(used))
                .unwrap();
        }
        // room for another: never full
        assert!(!full_of_newer_uses(&dir, 1000, at(1800)));
        // full, `a` last used before the key appeared (30 minutes ago): it may go
        assert!(!full_of_newer_uses(&dir, 250, at(1800)));
        // full, both used since the key appeared (2 hours ago): the key waits
        assert!(full_of_newer_uses(&dir, 250, at(7000)));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR24: at most a build's slots' worth of saves at once per Lake build (here two),
    /// and no more once its images, summed over the slots, reach half the budget; a build's files
    /// are tagged by its epoch.
    #[test]
    fn a_build_saves_a_few_images_at_a_time_and_half_the_budget() {
        let dir = temp_dir("policy-build");
        let tag = dir.join(format!("build-{}", build_tag("lake 12 345 boot")));
        assert_ne!(build_tag("lake 12 345 boot"), build_tag("lake 13 345 boot"));
        // two slots: two savers at once, a third skips
        let (s0, b0) = take_build_slot(&tag, 2).expect("free");
        let (s1, b1) = take_build_slot(&tag, 2).expect("the second slot");
        assert!(take_build_slot(&tag, 2).is_none(), "both slots held");
        assert_ne!(b0, b1);
        assert_eq!(build_saved_bytes_all(&tag, 2), 0);
        add_build_saved_bytes(&b0, 300);
        add_build_saved_bytes(&b1, 199);
        assert_eq!(build_saved_bytes_all(&tag, 2), 499);
        assert!(!build_budget_spent(499, 1000));
        assert!(build_budget_spent(500, 1000));
        s0.release();
        drop(s0);
        let (s2, b2) = take_build_slot(&tag, 2).expect("the first slot again");
        assert_eq!(b2, b0);
        drop((s1, s2));
        assert!((1..=4).contains(&build_savers()) || std::env::var_os("SLEAN_TUNE").is_some());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR21: an image over a quarter of the budget is too big to keep.
    #[test]
    fn images_over_a_quarter_of_the_budget_are_too_big() {
        assert!(!too_big(250, 1000));
        assert!(too_big(251, 1000));
    }

    /// spec 011 FR22: a key covering a file written after the build started covers its outputs.
    #[test]
    fn keys_covering_files_newer_than_the_build_cover_its_outputs() {
        let file = |mtime: i64| key_files::KeyFile {
            path: b"/x.olean".to_vec(),
            id: Some(FileId {
                size: 1,
                mtime,
                mtime_ns: 500_000_000,
                ctime: mtime,
                ctime_ns: 0,
                dev: 1,
                ino: 1,
            }),
            mapped: None,
            vouched: false,
        };
        let absent = key_files::KeyFile {
            path: b"/y.olean".to_vec(),
            id: None,
            mapped: None,
            vouched: false,
        };
        assert!(!covers_fresh_outputs(&[file(99), absent], 100.0));
        assert!(
            covers_fresh_outputs(&[file(99), file(100)], 100.0),
            "100.5 > 100"
        );
    }
}

#[cfg(test)]
mod region_identity_tests {
    use super::*;
    use slean_olean_abi::archive::FileId;

    fn key(path: &[u8], id: FileId, content: bool) -> String {
        let mut d = Digest::new();
        region_identity(&mut d, path, Some(id), content, None);
        d.finish()
    }

    /// spec 011 FR27: a region file read in place keys by the digest of its bytes: the same bytes at
    /// another path and identity (a fresh copy of the tree) give the same key, other bytes another;
    /// without a digest it keys by its path and identity, as before.
    #[test]
    fn regions_read_in_place_key_by_their_bytes() {
        let id = |ino: u64, ctime: i64| FileId {
            size: 4096,
            mtime: 100,
            mtime_ns: 64,
            ctime,
            ctime_ns: 1,
            dev: 7,
            ino,
        };
        let by = |path: &[u8], id: FileId, digest: Option<[u8; 32]>| {
            let mut d = Digest::new();
            region_identity(&mut d, path, Some(id), false, digest);
            d.finish()
        };
        let (a, b) = (
            b"/work/a/lib/lean/M.olean".as_slice(),
            b"/work/b/lib/lean/M.olean".as_slice(),
        );
        assert_eq!(
            by(a, id(1, 10), Some([5; 32])),
            by(b, id(2, 20), Some([5; 32]))
        );
        assert_ne!(
            by(a, id(1, 10), Some([5; 32])),
            by(a, id(1, 10), Some([6; 32]))
        );
        assert_ne!(by(a, id(1, 10), None), by(b, id(2, 20), None));
        assert_ne!(by(a, id(1, 10), None), by(a, id(1, 10), Some([5; 32])));
    }

    /// spec 011 FR17: a region of a content-addressed archive keys by its path alone, so the
    /// archive written again with the same bytes (a new inode and change time, which the reader
    /// records as the region's identity) leaves the key unchanged; a region file of its own still
    /// keys by its identity (the positive control).
    #[test]
    fn content_addressed_regions_key_by_their_path() {
        let path = b"/cache/regions/0123abcd/m.olean";
        let first = FileId {
            size: 4096,
            mtime: 100,
            mtime_ns: 64,
            ctime: 100,
            ctime_ns: 1,
            dev: 7,
            ino: 11,
        };
        let rewritten = FileId {
            ctime: 200,
            ino: 12,
            ..first
        };
        assert_eq!(key(path, first, true), key(path, rewritten, true));
        assert_ne!(key(path, first, false), key(path, rewritten, false));
        assert_ne!(
            key(path, first, true),
            key(b"/cache/regions/4567ef00/m.olean", first, true),
            "another content id is another key"
        );
    }
}

/// spec 011 FR19: whether the last import's miss will be followed by a save that writes an image
/// ([`save_follows`]), which the recording of the initializers' state is for.
static SAVE_FOLLOWS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 011 FR29: the most modules an import may have beyond its best saved base and still not be
/// saved as an image of its own: it extends the base instead, each time (unless
/// `SLEAN_IMAGES=always`). A small leaf edit of a project (`import Mathlib` and a few of its own
/// modules) would otherwise save a copy of the base under the 2 GiB budget, which holds one
/// `import Mathlib` image.
pub const SAVE_MIN_DELTA: u32 = 200;

/// spec 011 FR29: whether a miss whose best base leaves `delta` modules to add (`None`: no base)
/// may be saved as an image of its own.
pub fn delta_saves(delta: Option<u32>) -> bool {
    delta.is_none_or(|d| d > SAVE_MIN_DELTA)
}

/// spec 011 FR29: the key of the last miss when its best base was within [`SAVE_MIN_DELTA`] of it:
/// its save writes nothing.
static SMALL_DELTA: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

/// spec 011 FR31: the key of the last miss and the best base it found, when no save follows it: the
/// image the import extends.
static EXTEND_BASE: std::sync::Mutex<Option<(String, bases::BaseMatch)>> =
    std::sync::Mutex::new(None);

/// spec 011 FR31: the key of the import the last [`slean_import_image_extend_base`] handed a base
/// for (its extended import's manifest names it).
static EXTENDED: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

/// spec 011 FR31: `slean_import_image_extend_base : Option (String × Nat)` (no world argument; the
/// importer calls it right after a miss): the image the import extends, its key and its module
/// count, the base the miss found when no save follows; taken (a second call answers none).
#[unsafe(no_mangle)]
pub extern "C" fn slean_import_image_extend_base() -> lean_obj::Obj {
    use lean_obj::Value as _;
    let base = EXTEND_BASE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .map(|(fp, b)| {
            *EXTENDED.lock().unwrap_or_else(|e| e.into_inner()) = Some(fp);
            b
        });
    match base {
        // `some (key, modules)`
        Some(b) => {
            let pair = lean_obj::Obj::new_ctor(
                0,
                [
                    lean_obj::LString::new(&b.key).into_obj(),
                    lean_obj::Nat::small(b.modules as usize).into_obj(),
                ],
                0,
            )
            .finish();
            lean_obj::Obj::new_ctor(1, [pair], 0).finish()
        }
        None => lean_obj::Obj::boxed(0),
    }
}

/// spec 011 FR31: `slean_import_image_load_base (key : @& String) (opts : @& Options) (trustLevel :
/// UInt32) (flags : UInt32) (moduleNames : @& Array Name) (regions : @& Array CompactedRegion)
/// (allRegions : @& Array CompactedRegion) : IO (Option Environment)`: the base image `key`, the
/// import of its first `moduleNames` (the importer's first modules, `regions` theirs, data parts
/// then IR parts, as the image's key named them), its files checked against the record of the
/// files its key covers (FR18), and its references into the importer's mapped regions
/// (`allRegions`) checked as a hit's are; `none` when it does not hold. Its initializers' state is
/// kept for `slean_import_image_init_restore` (FR19).
///
/// # Safety
/// Called with the declared argument types, the objects borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_load_base(
    key: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
    all_regions: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the arguments have the declared types, borrowed for the call; the dependency regions
    // are the importer's parts, mapped for the process.
    unsafe {
        let found = (|| {
            let dir = image_dir()?;
            let fp = CStr::from_ptr(lean_string_cstr(key) as *const std::ffi::c_char)
                .to_str()
                .ok()?
                .to_owned();
            let path = dir.join(format!("{fp}.img"));
            // the files the base's key covers: its regions, then the binary and its libraries (its
            // imports are part of the key, not of the files)
            let no_imports = lean_mk_empty_array();
            let files = import_fingerprint(
                no_imports,
                opts,
                trust_level,
                flags,
                module_names,
                regions,
                Stage::Load,
            )
            .map(|(_, files, _)| files);
            lean_dec(no_imports);
            let files = files.ok()?;
            let checked = verify::load_key()
                .ok_or_else(|| "no image key".to_string())
                .and_then(|k| key_files::check(&path, &files, &k));
            if let Err(why) = checked {
                log_event_why("base-reject", &fp, &why);
                return None;
            }
            match load_image_why(&path, &fp, dep_regions(all_regions)) {
                Ok((env, state)) => {
                    init_state::set_loaded(state.map(|s| lean_obj::ffi::from_raw(s)));
                    log_event("base-hit", &fp);
                    touch(&marker_path(&path));
                    Some(env)
                }
                Err(why) => {
                    log_event_why("base-reject", &fp, &why);
                    None
                }
            }
        })();
        let r = match found {
            Some(env) => {
                let some = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(some, 0, env);
                some
            }
            None => lean_box(0),
        };
        lean_io_result_mk_ok(r)
    }
}

/// spec 011 FR19: whether [`slean_import_image_save`] would write the image at `path` after this
/// miss: the checks it makes before compacting, without their side effects (a first sighting's
/// marker). `images` is `SLEAN_IMAGES`, `first` whether this is the process's first import,
/// `build` its Lake build ([`build_epoch`]). The recording costs a miss of import Mathlib 7.5%
/// of its instructions (olean/db: 4.99 G against 4.64 G with images off), for nothing when no
/// image is saved.
pub fn save_follows(
    path: &Path,
    images: Option<&std::ffi::OsStr>,
    first: bool,
    build: &str,
) -> bool {
    if !saving(images) || !first || path.exists() || path.with_extension("unsaveable").exists() {
        return false;
    }
    if images.is_some_and(|v| v == "always") {
        return true;
    }
    recurrence(
        std::fs::read(path.with_extension("seen")).ok().as_deref(),
        build,
    ) == Sighting::Recurrence
        && !recently_evicted(&path.with_extension("evicted"), evicted_window())
        && !std::fs::read_to_string(path.with_extension("toobig"))
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .is_some_and(|size| too_big(size, max_bytes()))
}

/// spec 011 FR32: `slean_import_image_will_save : Bool` (no world argument): whether the last miss's
/// save will write an image ([`save_follows`]), which the import's walk then finalizes cold for
/// (recording what its initializers change, FR19) rather than extending a base.
#[unsafe(no_mangle)]
pub extern "C" fn slean_import_image_will_save() -> u8 {
    u8::from(SAVE_FOLLOWS.load(std::sync::atomic::Ordering::Relaxed))
}

/// spec 011 FR19: `slean_import_image_init_begin : IO Bool` (no world argument; the importer calls
/// it right before the import runs its modules' initializers, on a miss): starts recording what
/// they change (`init_state::begin`), for the image the import saves.
#[unsafe(no_mangle)]
pub extern "C" fn slean_import_image_init_begin() -> u8 {
    // only for a miss whose save will write an image (the load decided it)
    if !SAVE_FOLLOWS.swap(false, std::sync::atomic::Ordering::Relaxed) {
        return 0;
    }
    u8::from(init_state::begin())
}

/// spec 011 FR19: `slean_import_image_init_end` (right after the initializers ran): stops the
/// recording and keeps what they changed for the image the import saves next, when an image can
/// hold it. Whether it kept a state.
#[unsafe(no_mangle)]
pub extern "C" fn slean_import_image_init_end() -> u8 {
    let r = init_state::end();
    if slean_base::log("image-stats").is_some() {
        match &r {
            Ok(s) => stats!("slean-image: initializers' state kept: {s:?}"),
            Err(why) => stats!("slean-image: no initializers' state: {why}"),
        }
    }
    u8::from(r.is_ok())
}

/// spec 011 FR19: [`slean_import_image_init_end`], `env` (the import's environment, borrowed: the
/// image's root, which the initializers' interpreted closures hold) kept as it is without being
/// walked by the state's rewrite ([`init_state::end_skipping`]).
///
/// # Safety
/// `env` is a live object (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_init_end_skipping(env: b_lean_obj_arg) -> u8 {
    let slot: *mut slean_rt::lean::lean_object = env.cast();
    // SAFETY: a live object the caller lends: the slot borrows it for this call.
    let env: &lean_obj::Obj = unsafe { lean_obj::ffi::borrow(&slot) };
    let r = init_state::end_skipping(std::slice::from_ref(env));
    if slean_base::log("image-stats").is_some() {
        match &r {
            Ok(s) => stats!("slean-image: initializers' state kept: {s:?}"),
            Err(why) => stats!("slean-image: no initializers' state: {why}"),
        }
    }
    u8::from(r.is_ok())
}

/// spec 011 FR19: `slean_import_image_init_take_rerun : Array (Array Obj)` (no world argument; on a
/// hit, right after the restore): the `[init]` declarations whose values the restored state left out
/// (`init_state::take_rerun`: they held an external object), in their original order, taken, each
/// name as the array of its components (`init_state::name_obj`: strings and boxed small numbers, not
/// a Lean `Name`): the importer makes the names and runs each again (olean/db's import wiring, a
/// small interface addition).
#[unsafe(no_mangle)]
pub extern "C" fn slean_import_image_init_take_rerun() -> lean_obj::Obj {
    let names = init_state::take_rerun()
        .iter()
        .map(init_state::name_obj)
        .collect();
    lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(names))
}

/// spec 011 FR19: `slean_import_image_init_restore` (on a hit, instead of running the modules'
/// initializers): restores what the image's initializers changed. False when the image holds no
/// state or it cannot be restored: the importer then runs the initializers.
#[unsafe(no_mangle)]
pub extern "C" fn slean_import_image_init_restore() -> u8 {
    let r = init_state::restore();
    if slean_base::log("image-stats").is_some() {
        match &r {
            Ok(s) => stats!("slean-image: initializers' state restored: {s:?}"),
            Err(why) => stats!("slean-image: initializers run: {why}"),
        }
    }
    u8::from(r.is_ok())
}

#[cfg(test)]
mod delta_saves_tests {
    use super::*;

    /// spec 011 FR29: an import more than `SAVE_MIN_DELTA` modules beyond its best base, or with no
    /// base, may be saved; one within it extends the base instead.
    #[test]
    fn small_deltas_extend_their_base_instead_of_saving() {
        assert!(delta_saves(None));
        assert!(delta_saves(Some(SAVE_MIN_DELTA + 1)));
        assert!(!delta_saves(Some(SAVE_MIN_DELTA)));
        assert!(!delta_saves(Some(43)));
        assert!(!delta_saves(Some(0)));
    }
}

#[cfg(test)]
mod save_follows_tests {
    use super::*;

    /// spec 011 FR19: a miss records the initializers' state only when its save will write an
    /// image: images saved (not `0` or `load`), the process's first import, no image, no
    /// unsaveable mark, and the key's recurrence (no first sighting, no other module of the same
    /// build, not recently evicted, not too big), unless `SLEAN_IMAGES=always`.
    #[test]
    fn the_recording_runs_only_when_a_save_follows() {
        let dir = std::env::temp_dir().join(format!("slean-save-follows-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("k.img");
        let os = |s: &str| std::ffi::OsString::from(s);
        let (always, off, load) = (os("always"), os("0"), os("load"));
        // first sighting: no marker yet, nothing saved (the save only writes the marker)
        assert!(!save_follows(&path, None, true, ""));
        assert!(save_follows(&path, Some(&always), true, ""));
        assert!(!save_follows(&path, Some(&off), true, ""));
        assert!(!save_follows(&path, Some(&load), true, ""));
        assert!(
            !save_follows(&path, Some(&always), false, ""),
            "a re-import"
        );
        // a marker from another build: the key recurs
        std::fs::write(path.with_extension("seen"), b"lake 1 2 b").unwrap();
        assert!(save_follows(&path, None, true, ""));
        assert!(save_follows(&path, None, true, "lake 3 4 b"));
        assert!(
            !save_follows(&path, None, true, "lake 1 2 b"),
            "the same build"
        );
        // too big for the budget, or unsaveable, or already saved
        std::fs::write(path.with_extension("toobig"), u64::MAX.to_string()).unwrap();
        assert!(!save_follows(&path, None, true, ""));
        std::fs::remove_file(path.with_extension("toobig")).unwrap();
        std::fs::write(path.with_extension("unsaveable"), b"").unwrap();
        assert!(!save_follows(&path, Some(&always), true, ""));
        std::fs::remove_file(path.with_extension("unsaveable")).unwrap();
        std::fs::write(&path, b"").unwrap();
        assert!(!save_follows(&path, Some(&always), true, ""));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

// ----- spec 011 FR26: a hit without the import's walk -----

/// The pre-key of the current import and its search path (set by [`slean_import_image_fast`], for
/// the save that may follow its miss to write the image's manifest under).
static PREKEY: std::sync::Mutex<Option<(String, Vec<String>)>> = std::sync::Mutex::new(None);

/// spec 011 FR26: the rest of an import's pre-key, after its imports, options, trust level, flags
/// and Lake's artifacts: the search path, and the binary and its libraries (each by identity),
/// and the ahead-of-time libraries the search path has (spec 015 FR37: decided only as modules are
/// read, which a hit before the walk skips, so a library that appeared or was relinked since an
/// image was saved must miss it).
fn prekey_tail(d: &mut Digest, search: &[String]) -> String {
    d.u64(search.len() as u64);
    for s in search {
        d.bytes(s.as_bytes());
    }
    d.binary(&sorted_lib_ids(loaded_libs().into_iter().map(|l| l.id)));
    let aot = slean_ir::jit::aot::registered_library_files();
    d.u64(aot.len() as u64);
    for f in &aot {
        d.bytes(f.as_bytes());
    }
    d.finish()
}

/// spec 011 FR26: `slean_import_image_fast : Array Import → Options → UInt32 → UInt32 → Array
/// String → (arts : _) → IO (Option Environment)` (the import's search path, Lake's artifacts): the
/// environment of an import image, before the import's walk, when the manifest its save wrote
/// under this import's pre-key ([`manifest`]) still holds: the image's record of the files it covers
/// checks (`key_files::check`, as a hit after the walk), each root package is still found in the
/// same search-path entry, every other file that decided the regions is as it was, and each region
/// maps at its base address. The regions are mapped unread: the image's authenticated record vouches
/// for every file's identity, which the process that saved the image read validated (spec 017
/// FR22). `none` otherwise, nothing left mapped: the import then walks as before.
///
/// # Safety
/// Called by compiled Lean with the declared argument types, the objects borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_fast(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    search: b_lean_obj_arg,
    arts: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the objects have the declared types and stay borrowed for the call (the caller's
    // contract): the search path's strings are read below their `lean_string_size`, the imports,
    // options and artifacts digested as plain data. Each region is mapped unread under
    // `map_vouched`'s contract: the image's authenticated record checked its file's identity just
    // before (and the manifest, sealed under the same key, names the file). When the hit cannot
    // finish, the regions mapped are released before any of their objects was handed out.
    unsafe {
        *PREKEY.lock().unwrap_or_else(|e| e.into_inner()) = None;
        let found = (|| {
            let dir = image_dir()?;
            load_aot_libraries();
            let search: Vec<String> = (0..lean_array_size(search))
                .map(|i| {
                    let s = lean_array_get_core(search, i);
                    let b =
                        std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1);
                    String::from_utf8_lossy(b).into_owned()
                })
                .collect();
            let mut d = Digest::new();
            d.bytes(b"slean import prekey v1");
            d.u64(trust_level as u64);
            d.u64(flags as u64);
            let digested = d
                .object(imports)
                .and_then(|()| d.object(opts))
                .and_then(|()| d.object(arts));
            if let Err(why) = digested {
                stats!("slean-image: no pre-key: {why}");
                return None;
            }
            let pk = prekey_tail(&mut d, &search);
            *PREKEY.lock().unwrap_or_else(|e| e.into_inner()) = Some((pk.clone(), search.clone()));
            let key = verify::load_key()?;
            let m = fast_hit_checks(&dir, &pk, &search, &key)?;
            let img = dir.join(format!("{}.img", m.key));
            let ids = manifest::identities(&m);
            let files: Vec<key_files::KeyFile> = m
                .files
                .iter()
                .zip(&ids)
                .map(|(p, id)| key_files::KeyFile {
                    path: p.clone(),
                    id: *id,
                    mapped: None,
                    vouched: false,
                })
                .collect();
            if let Err(why) = key_files::check(&img, &files, &key) {
                log_event_why("fast-reject", &m.key, &why);
                return None;
            }
            // spec 015 FR37: the ahead-of-time libraries the saving process had loaded (the
            // record's libraries), which the image's closures point into, loaded before it maps as
            // the walk would have loaded them.
            let recorded: Vec<&Path> = m
                .files
                .iter()
                .filter_map(|f| std::str::from_utf8(f).ok().map(Path::new))
                .collect();
            slean_ir::jit::aot::note_libraries(&recorded);
            load_aot_libraries();
            let release = |done: &[&manifest::Region]| {
                for r in done {
                    let p = std::str::from_utf8(m.region_path(r)).unwrap_or_default();
                    slean_olean_abi::reader::forget_vouched(p, r.base);
                    slean_olean_abi::reader::release(r.base as *mut u8, r.size as usize, true);
                }
            };
            slean_olean_abi::reader::reserve_vouched(m.regions.len());
            let mut mapped: Vec<&manifest::Region> = Vec::with_capacity(m.regions.len());
            for r in &m.regions {
                // a region cache entry's region: not in the record, its archive an input (checked)
                let id = match r.file {
                    Some(i) => ids.get(i as usize).copied().flatten(),
                    None => slean_olean_abi::archive::FileId::of_path(&r.path),
                };
                let ok = std::str::from_utf8(m.region_path(r)).ok().zip(id);
                let mapped_one = ok.and_then(|(p, id)| {
                    slean_olean_abi::reader::map_vouched(
                        p,
                        id,
                        r.base,
                        r.size,
                        r.data_off,
                        r.data_size,
                    )
                });
                if mapped_one.is_none() {
                    release(&mapped);
                    log_event_why(
                        "fast-reject",
                        &m.key,
                        &format!(
                            "{} could not be mapped at its base address",
                            String::from_utf8_lossy(m.region_path(r))
                        ),
                    );
                    return None;
                }
                mapped.push(r);
            }
            let views: Vec<RegionView> = m
                .regions
                .iter()
                .map(|r| RegionView {
                    begin: r.base as usize,
                    size: r.size as usize,
                    base_addr: r.base as usize,
                })
                .collect();
            match load_image_why(&img, &m.key, views) {
                Ok((env, state)) => {
                    init_state::set_loaded(state.map(|s| lean_obj::ffi::from_raw(s)));
                    note_import();
                    // the `.slean` files the walk would have read modules from (their proof caches)
                    slean_olean::archive::note_inputs_as(&m.inputs);
                    log_event("fast-hit", &m.key);
                    touch(&marker_path(&img));
                    Some(env)
                }
                Err(why) => {
                    release(&mapped);
                    log_event_why("fast-reject", &m.key, &why);
                    None
                }
            }
        })();
        let r = match found {
            Some(env) => {
                let some = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(some, 0, env);
                some
            }
            None => lean_box(0),
        };
        lean_io_result_mk_ok(r)
    }
}

// ----- spec 011 FR31: an extended import without the walk -----

/// spec 011 FR31: `slean_import_image_note_extend (baseKey : @& String) (baseModules : UInt32)
/// (moduleNames : @& Array Name) (regions : @& Array CompactedRegion) (shape : @& ByteArray) :
/// UInt8` (no world argument; the importer calls it after an import extended the base image
/// `baseKey`): writes the extended import's manifest under the pre-key [`slean_import_image_fast`]
/// computed, so that the next run of the import maps its regions and extends the base without the
/// walk ([`slean_import_image_fast_extend`]). Whether it wrote one.
///
/// # Safety
/// Called with the declared argument types, the objects borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_note_extend(
    base_key: b_lean_obj_arg,
    base_modules: u32,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
    shape: b_lean_obj_arg,
) -> u8 {
    // SAFETY: the arguments have the declared types, borrowed for the call: a `CompactedRegion`'s
    // field 0 is its file name and field 1 its root, its third scalar its root's offset in its
    // buffer and the byte at 40 whether it is mapped (slean-olean-abi's `mk_compacted_region`).
    unsafe {
        // the base image's key, which the log lines name
        let fp = CStr::from_ptr(lean_string_cstr(base_key) as *const std::ffi::c_char)
            .to_str()
            .map(str::to_owned);
        let made = (|| -> Result<String, String> {
            let fp = fp
                .clone()
                .map_err(|_| "a base key that is not UTF-8".to_string())?;
            if !saving(std::env::var_os("SLEAN_IMAGES").as_deref()) {
                return Err("images are not saved".into());
            }
            if skipped_under_lake() {
                return Err("under Lake".into());
            }
            // spec 017 FR54: a module a pack built (a region of no bytes) lives on the heap: an
            // image would compact the whole import again (`import Mathlib`: minutes)
            if dep_regions(regions).iter().any(|r| r.size == 0) {
                return Err("a module a pack built".into());
            }
            let dir = image_dir().ok_or_else(|| "no image directory".to_string())?;
            let (pk, search) = PREKEY
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .clone()
                .ok_or_else(|| "the import computed no pre-key".to_string())?;
            let key = verify::load_key().ok_or_else(|| "no image key".to_string())?;
            let views = dep_regions(regions);
            let names = lean_obj::ffi::borrow(&module_names);
            let shape_r = import_shape(names, lean_obj::ffi::borrow(&regions), &views)
                .ok_or_else(|| "a module name without a string root".to_string())?;
            // the files of the regions (a region cache entry's is its path, not a file of these)
            let n = lean_array_size(regions);
            let mut files: Vec<key_files::KeyFile> = Vec::new();
            let mut seen: std::collections::HashSet<Vec<u8>> = Default::default();
            for (path, _) in &shape_r.regions {
                let p = std::str::from_utf8(path)
                    .map_err(|_| "a region path that is not UTF-8".to_string())?;
                if !slean_olean_abi::archive::content_addressed(p) && seen.insert(path.clone()) {
                    files.push(key_files::KeyFile {
                        path: path.clone(),
                        id: slean_olean_abi::reader::read_identity(p),
                        mapped: None,
                        vouched: false,
                    });
                }
            }
            let m = manifest_of(&fp, &files, &shape_r, &search)?;
            // the identity of each file when the walk read it validated (`map_vouched`'s contract)
            let ids: Vec<Option<slean_olean_abi::archive::FileId>> = m
                .files
                .iter()
                .map(|p| {
                    std::str::from_utf8(p)
                        .ok()
                        .and_then(slean_olean_abi::reader::read_identity)
                })
                .collect();
            if ids.iter().any(Option::is_none) {
                return Err("a file the process did not read validated".into());
            }
            let roots = (0..n)
                .map(|i| {
                    let r = lean_array_get_core(regions, i);
                    (
                        lean_ctor_get(r, 1) as u64,
                        lean_ctor_get_usize(r, 4) as u64,
                        lean_ctor_get_uint8(r, 8 * 5) != 0,
                    )
                })
                .collect();
            let bytes =
                std::slice::from_raw_parts(lean_sarray_cptr(shape), lean_sarray_size(shape))
                    .to_vec();
            let import_key = EXTENDED
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
                .ok_or_else(|| "no extended import's key".to_string())?;
            let e = manifest::Extend {
                m,
                import_key,
                base_modules,
                roots,
                ids,
                shape: bytes,
            };
            manifest::write_extend(&dir, &pk, &e, &key);
            Ok(fp)
        })();
        match made {
            Ok(fp) => {
                log_event("extend-manifest", &fp);
                1
            }
            // spec 011 FR31: why no run of the import can extend the base without the walk
            Err(why) => {
                log_event_why("extend-manifest-skip", fp.as_deref().unwrap_or("?"), &why);
                0
            }
        }
    }
}

/// spec 011 FR31: `slean_import_image_fast_extend : IO (Option (Environment × Nat × ByteArray ×
/// Array CompactedRegion))` (right after [`slean_import_image_fast`] missed, its pre-key known):
/// the extended import's manifest under that pre-key, when it authenticates, its base's image is
/// there, its roots, inputs and every file are as they were (each file's identity the one its walk
/// read validated), and no region's range is held by a mapping of the process: every region mapped
/// at its base address as the manifest says, the base image loaded, its module count, the
/// importer's shape of the import and the regions (data parts, then IR parts, as the walk made them);
/// none otherwise (nothing mapped).
///
/// # Safety
/// Called with the declared types. Each region is mapped unread under `map_vouched`'s contract: the
/// manifest, sealed under the image key, records the identity of the file the process that wrote it
/// read validated, checked just before; a region's root is the address that process validated it
/// at, the region mapped there.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_fast_extend() -> lean_obj_res {
    // SAFETY: see the function's contract; the regions mapped are released before any of their
    // objects is handed out when the import cannot finish.
    unsafe {
        let found = (|| {
            if skipped_under_lake() {
                return None;
            }
            let dir = image_dir()?;
            let (pk, search) = PREKEY.lock().unwrap_or_else(|e| e.into_inner()).clone()?;
            let key = verify::load_key()?;
            let Some(e) = manifest::read_extend(&dir, &pk, &key) else {
                // spec 011 FR31: an extended import's manifest that is there but does not read
                // (its seal, its encoding) is named; none at all is the common case and is not
                if manifest::extend_path(&dir, &pk).exists() {
                    log_event_why("fast-extend-reject", &pk, "its manifest does not read");
                }
                return None;
            };
            let m = &e.m;
            let img = dir.join(format!("{}.img", m.key));
            let reject = |why: &str| log_event_why("fast-extend-reject", &m.key, why);
            if !img.exists() {
                reject("its base image is gone");
                return None;
            }
            // the import's key recurs: its walk saves its own image (FR12), which a fast hit then maps
            let own = dir.join(format!("{}.img", e.import_key));
            if save_follows(
                &own,
                std::env::var_os("SLEAN_IMAGES").as_deref(),
                first_import(),
                &build_epoch().unwrap_or_default(),
            ) {
                log_event("fast-extend-declined", &e.import_key);
                return None;
            }
            if !manifest::roots_hold(m, &search) {
                reject("a root package is found elsewhere");
                return None;
            }
            if !manifest::inputs_hold(m) {
                reject("a `.slean`, a store or a region cache entry changed");
                return None;
            }
            if manifest::mapped_ranges()
                .and_then(|ranges| manifest::first_collision(m, &ranges))
                .is_some()
            {
                reject("a region's range is mapped");
                return None;
            }
            let ids = manifest::identities(m);
            if ids != e.ids {
                reject("a file changed since the import's walk");
                return None;
            }
            let release = |done: &[&manifest::Region]| {
                for r in done {
                    let p = std::str::from_utf8(m.region_path(r)).unwrap_or_default();
                    slean_olean_abi::reader::forget_vouched(p, r.base);
                    slean_olean_abi::reader::release(r.base as *mut u8, r.size as usize, true);
                }
            };
            slean_olean_abi::reader::reserve_vouched(m.regions.len());
            let mut mapped: Vec<&manifest::Region> = Vec::with_capacity(m.regions.len());
            for r in &m.regions {
                let id = match r.file {
                    Some(i) => ids.get(i as usize).copied().flatten(),
                    None => slean_olean_abi::archive::FileId::of_path(&r.path),
                };
                let ok = std::str::from_utf8(m.region_path(r)).ok().zip(id);
                let mapped_one = ok.and_then(|(p, id)| {
                    slean_olean_abi::reader::map_vouched(
                        p,
                        id,
                        r.base,
                        r.size,
                        r.data_off,
                        r.data_size,
                    )
                });
                if mapped_one.is_none() {
                    release(&mapped);
                    reject(&format!(
                        "{} could not be mapped at its base address",
                        String::from_utf8_lossy(m.region_path(r))
                    ));
                    return None;
                }
                mapped.push(r);
            }
            let views: Vec<RegionView> = m
                .regions
                .iter()
                .map(|r| RegionView {
                    begin: r.base as usize,
                    size: r.size as usize,
                    base_addr: r.base as usize,
                })
                .collect();
            let (env, state) = match load_image_why(&img, &m.key, views) {
                Ok(loaded) => loaded,
                Err(why) => {
                    release(&mapped);
                    reject(&why);
                    return None;
                }
            };
            init_state::set_loaded(state.map(|s| lean_obj::ffi::from_raw(s)));
            note_import();
            slean_olean::archive::note_inputs_as(&m.inputs);
            log_event("fast-extend", &m.key);
            touch(&marker_path(&img));
            // the regions as the walk made them (`mk_compacted_region`'s layout)
            let regions = lean_alloc_array(m.regions.len(), m.regions.len());
            for (i, (r, &(root, offset, is_mmap))) in m.regions.iter().zip(&e.roots).enumerate() {
                let path = lean_mk_string_from_bytes(
                    m.region_path(r).as_ptr() as *const std::ffi::c_char,
                    m.region_path(r).len(),
                );
                let o = lean_alloc_ctor(0, 2, 8 * 3 + 1);
                lean_ctor_set(o, 0, path);
                lean_ctor_set(o, 1, root as usize as *mut lean_object);
                lean_ctor_set_usize(o, 2, r.size as usize);
                lean_ctor_set_usize(o, 3, r.base as usize);
                lean_ctor_set_usize(o, 4, offset as usize);
                lean_ctor_set_uint8(o, 8 * 5, u8::from(is_mmap));
                lean_array_set_core(regions, i, o);
            }
            let shape = lean_alloc_sarray(1, e.shape.len(), e.shape.len());
            std::ptr::copy_nonoverlapping(e.shape.as_ptr(), lean_sarray_cptr(shape), e.shape.len());
            Some((env, e.base_modules, shape, regions))
        })();
        let r = match found {
            // `some (env, modules, shape, regions)`
            Some((env, modules, shape, regions)) => {
                let inner = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(inner, 0, shape);
                lean_ctor_set(inner, 1, regions);
                let mid = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(mid, 0, lean_usize_to_nat(modules as usize));
                lean_ctor_set(mid, 1, inner);
                let outer = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(outer, 0, env);
                lean_ctor_set(outer, 1, mid);
                let some = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(some, 0, outer);
                some
            }
            None => lean_box(0),
        };
        lean_io_result_mk_ok(r)
    }
}

/// spec 011 FR26: the manifest under the pre-key `pk`, when it authenticates under `key`, its image
/// is there, every root package is still found in the same search-path entry, every other file that
/// decided the regions is as it was, and no region's range is held by a mapping of the process (made
/// before the import: a thread's stack, the allocator's; the walk reads such a region elsewhere).
fn fast_hit_checks(
    dir: &Path,
    pk: &str,
    search: &[String],
    key: &[u8; 32],
) -> Option<manifest::Manifest> {
    let m = manifest::read(dir, pk, key)?;
    if !dir.join(format!("{}.img", m.key)).exists() {
        return None;
    }
    let why = if !manifest::roots_hold(&m, search) {
        Some("a root package is found elsewhere".to_string())
    } else if !manifest::inputs_hold(&m) {
        Some("a `.slean`, a store or a region cache entry changed".to_string())
    } else {
        manifest::mapped_ranges()
            .and_then(|ranges| manifest::first_collision(&m, &ranges))
            .map(|(i, (s, e))| {
                let r = &m.regions[i];
                format!(
                    "{} ({:#x}-{:#x}) overlaps the mapping {s:#x}-{e:#x}",
                    String::from_utf8_lossy(m.region_path(r)),
                    r.base,
                    r.base + r.size
                )
            })
    };
    match why {
        Some(why) => {
            log_event_why("fast-reject", &m.key, &why);
            None
        }
        None => Some(m),
    }
}

/// spec 011 FR26: what a manifest records of an import's walk: each region's file and range, and the
/// root package of each module (its name's first component).
pub struct ImportShape {
    regions: Vec<(Vec<u8>, RegionView)>,
    roots: Vec<Vec<u8>>,
}

/// spec 011 FR26: the [`ImportShape`] of an import's `module_names` and `regions` (`Array Name`,
/// `Array CompactedRegion`; `views`, their ranges); `None` for a module name without a string root.
pub fn import_shape(
    module_names: &lean_obj::LArray<lean_obj::Obj>,
    regions: &lean_obj::LArray<lean_obj::Obj>,
    views: &[RegionView],
) -> Option<ImportShape> {
    use lean_obj::Value as _;
    let mut rs = Vec::with_capacity(views.len());
    for (r, v) in regions.iter().zip(views) {
        // a `CompactedRegion`'s first field is its file name
        let fname = r.ctor()?.fields().first()?.clone();
        rs.push((lean_obj::LString::cast_ref(&fname).as_bytes().to_vec(), *v));
    }
    let mut roots: Vec<Vec<u8>> = Vec::new();
    for n in module_names.iter() {
        // `Name.str p s` (tag 1) and `Name.num p i` (tag 2), down to `Name.anonymous` (a scalar)
        let mut n = n.clone();
        let mut first: Option<Vec<u8>> = None;
        while let Some(c) = n.ctor() {
            let fields = c.fields();
            first = match (c.tag(), fields.get(1)) {
                (1, Some(s)) => Some(lean_obj::LString::cast_ref(s).as_bytes().to_vec()),
                _ => None,
            };
            let prefix = fields.first()?.clone();
            n = prefix;
        }
        let r = first?;
        if !roots.contains(&r) {
            roots.push(r);
        }
    }
    Some(ImportShape { regions: rs, roots })
}

/// spec 011 FR26: writes the manifest of the image `fp` (saved, or hit after the walk) under the pre-key
/// of the import [`slean_import_image_fast`] tried, unless the manifest there already names it.
fn note_manifest(dir: &Path, fp: &str, files: &[key_files::KeyFile], shape: Option<ImportShape>) {
    let pending = PREKEY.lock().unwrap_or_else(|e| e.into_inner()).clone();
    let Some((pk, search)) = pending else {
        stats!("slean-image: no manifest for {fp}: the import computed no pre-key");
        return;
    };
    if manifest::key_of(dir, &pk).as_deref() == Some(fp) {
        return;
    }
    let Some(key) = verify::load_key() else {
        return;
    };
    let made = shape
        .ok_or_else(|| "a module name without a string root".to_string())
        .and_then(|s| manifest_of(fp, files, &s, &search));
    match made {
        Ok(m) => manifest::write(dir, &pk, &m, &key),
        Err(why) => stats!("slean-image: no manifest for {fp}: {why}"),
    }
}

/// spec 011 FR26: the manifest of the image `key` just saved or hit, for the import whose pre-key
/// [`slean_import_image_fast`] computed: an error when one of its regions is not at its base address
/// or was not validated in this process, or a root package is not found.
fn manifest_of(
    key: &str,
    files: &[key_files::KeyFile],
    shape: &ImportShape,
    search: &[String],
) -> Result<manifest::Manifest, String> {
    let index: std::collections::HashMap<&[u8], u32> = files
        .iter()
        .enumerate()
        .map(|(i, f)| (f.path.as_slice(), i as u32))
        .collect();
    let mut ca_inputs: Vec<(Vec<u8>, Option<slean_olean_abi::archive::FileId>)> = Vec::new();
    let mut rs = Vec::with_capacity(shape.regions.len());
    for (path, v) in &shape.regions {
        let p =
            std::str::from_utf8(path).map_err(|_| "a region path that is not UTF-8".to_string())?;
        if v.begin != v.base_addr {
            return Err(format!("{p} is not at its base address"));
        }
        // A region cache entry's region: its identity is its path (not in the image's record);
        // its archive's identity is an input, and so is the `.slean` it was decoded from.
        if slean_olean_abi::archive::content_addressed(p) {
            let (file, id) = slean_olean_abi::archive::content_archive(p)
                .ok_or_else(|| format!("{p}: no content-addressed archive"))?;
            ca_inputs.push((file, Some(id)));
        }
        let (data_off, data_size) = slean_olean_abi::reader::region_data_section(v.begin)
            .ok_or_else(|| format!("{p} was not validated in this process"))?;
        let file = index.get(path.as_slice()).copied();
        rs.push(manifest::Region {
            file,
            path: if file.is_some() {
                Vec::new()
            } else {
                path.clone()
            },
            base: v.base_addr as u64,
            size: v.size as u64,
            data_off,
            data_size,
        });
    }
    let roots = shape
        .roots
        .iter()
        .map(|r| {
            manifest::resolve_root(search, r)
                .map(|i| (r.clone(), i))
                .ok_or_else(|| {
                    format!(
                        "the root package {} is not on the search path",
                        String::from_utf8_lossy(r)
                    )
                })
        })
        .collect::<Result<Vec<_>, String>>()?;
    // the search path's stores (whether each is there), and what decided the `.slean` reads
    let mut inputs = slean_olean::archive::inputs();
    for d in search {
        let p = Path::new(d).join(".store.slean");
        let p = p.as_os_str().as_encoded_bytes().to_vec();
        let id = slean_olean_abi::archive::FileId::of_path(&p);
        inputs.push((p, id));
    }
    if !ca_inputs.is_empty() && slean_olean::archive::inputs().is_empty() {
        return Err("content-addressed regions without the `.slean` they were read from".into());
    }
    inputs.extend(ca_inputs);
    inputs.sort_by(|a, b| a.0.cmp(&b.0));
    inputs.dedup_by(|a, b| a.0 == b.0);
    Ok(manifest::Manifest {
        key: key.to_owned(),
        roots,
        files: files.iter().map(|f| f.path.clone()).collect(),
        regions: rs,
        inputs,
    })
}
