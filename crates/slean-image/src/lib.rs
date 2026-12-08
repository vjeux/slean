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
//! of the running binary and its loaded libraries. Images live in `$SLEAN_IMAGE_DIR`, else
//! `$XDG_CACHE_HOME/slean/images`, else `~/.cache/slean/images`; `SLEAN_IMAGES=0` disables them.
//! An image is written the second time its key misses (the first miss leaves a marker), so
//! one-off imports cost nothing; the directory is kept under `$SLEAN_IMAGE_MAX_BYTES` (default
//! 20 GiB) by evicting the least recently used images.
//! A miss, a stale or torn file, or an object graph that cannot be compacted (external objects)
//! falls back to Lean's own import.

// `lean.h` names (LeanArray, ...) in patterns.
#![allow(non_upper_case_globals, clippy::missing_safety_doc)]

use slean_olean::writer::{Compactor, base_address};
use slean_olean_abi::RegionView;
use slean_olean_abi::externs::{SaveState, dep_regions, save_part};
use slean_olean_abi::libs::loaded_libs;
use slean_olean_abi::reader::read_file;
use slean_rt::lean::*;
use std::ffi::CStr;
use std::hash::Hasher;
use std::io::Write;
use std::path::{Path, PathBuf};

/// A 128-bit digest: two independent SipHash-1-3 streams (std's `DefaultHasher` with fixed
/// keys, so stable within one build of the binary, which the key includes).
pub struct Digest {
    a: std::hash::DefaultHasher,
    b: std::hash::DefaultHasher,
}

impl Default for Digest {
    fn default() -> Self {
        Self::new()
    }
}

impl Digest {
    pub fn new() -> Digest {
        let mut b = std::hash::DefaultHasher::new();
        b.write(b"slean-image second stream");
        Digest {
            a: std::hash::DefaultHasher::new(),
            b,
        }
    }
    pub fn bytes(&mut self, s: &[u8]) {
        self.u64(s.len() as u64);
        self.a.write(s);
        self.b.write(s);
    }
    pub fn u64(&mut self, x: u64) {
        self.a.write_u64(x);
        self.b.write_u64(x);
    }
    /// 32 hex digits.
    pub fn finish(&self) -> String {
        format!("{:016x}{:016x}", self.a.finish(), self.b.finish())
    }

    /// The structure of a Lean value: constructor tags, fields, scalar bytes, strings, arrays
    /// and numbers. Key material is plain data; any other object kind is an error.
    pub unsafe fn object(&mut self, o: b_lean_obj_arg) -> Result<(), String> {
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

    /// A file's identity: its path and `(size, mtime_ns, dev, ino)`, or its absence.
    pub fn file(&mut self, path: &[u8]) {
        self.bytes(path);
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        let Ok(c) = std::ffi::CString::new(path) else {
            self.u64(0);
            return;
        };
        // SAFETY: `st` is written by stat.
        if unsafe { libc::stat(c.as_ptr(), &mut st) } != 0 {
            self.u64(0);
            return;
        }
        self.u64(1);
        self.u64(st.st_size as u64);
        self.u64(st.st_mtime as u64);
        self.u64(st.st_mtime_nsec as u64);
        self.u64(st.st_dev);
        self.u64(st.st_ino);
    }

    /// The running binary and every loaded library, by file identity.
    pub fn binary(&mut self) {
        let exe = std::fs::read_link("/proc/self/exe").unwrap_or_default();
        self.file(exe.as_os_str().as_encoded_bytes());
        for l in loaded_libs() {
            if !l.id.is_empty() {
                self.file(l.id.as_bytes());
            }
        }
    }
}

/// The directory of the import cache, or `None` when images are disabled.
pub fn image_dir() -> Option<PathBuf> {
    if std::env::var_os("SLEAN_IMAGES").is_some_and(|v| v == "0") {
        return None;
    }
    if let Some(d) = std::env::var_os("SLEAN_IMAGE_DIR") {
        return Some(PathBuf::from(d));
    }
    if let Some(d) = std::env::var_os("XDG_CACHE_HOME").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(d).join("slean").join("images"));
    }
    let home = std::env::var_os("HOME").filter(|d| !d.is_empty())?;
    Some(
        PathBuf::from(home)
            .join(".cache")
            .join("slean")
            .join("images"),
    )
}

/// The fingerprint of an import: everything `finalizeImport`'s result depends on (see the crate
/// documentation). `regions` is the `Array CompactedRegion` of the imported modules' parts.
pub unsafe fn import_fingerprint(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
) -> Result<String, String> {
    unsafe {
        let mut d = Digest::new();
        d.bytes(b"slean import image v1");
        d.binary();
        d.u64(trust_level as u64);
        d.u64(flags as u64);
        d.object(imports)?;
        d.object(opts)?;
        d.object(module_names)?;
        for r in dep_regions(regions) {
            d.u64(r.size as u64);
            d.u64(r.base_addr as u64);
        }
        for i in 0..lean_array_size(regions) {
            let fname = lean_ctor_get(lean_array_get_core(regions, i), 0);
            d.file(std::slice::from_raw_parts(
                lean_string_cstr(fname),
                lean_string_size(fname) - 1,
            ));
        }
        Ok(d.finish())
    }
}

/// Snapshot `root` into the image file `path` (written to a temporary name and renamed into
/// place), with `fingerprint` checked again on load. Objects of `deps` are referenced, not
/// copied. Fails on objects that cannot be compacted (external objects).
pub unsafe fn save_image(
    path: &Path,
    fingerprint: &str,
    root: b_lean_obj_arg,
    deps: Vec<RegionView>,
) -> Result<(), String> {
    unsafe {
        let mut deps = deps;
        deps.sort_by_key(|d| d.begin);
        let mut h = std::hash::DefaultHasher::new();
        h.write(fingerprint.as_bytes());
        let mut compactor = Compactor::new(base_address(h.finish()));
        compactor.allow_closures = true;
        let mut st = SaveState {
            compactor,
            deps,
            libs: loaded_libs(),
        };
        let pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, mk_string(fingerprint));
        lean_inc(root);
        lean_ctor_set(pair, 1, root);
        let bytes = save_part(&mut st, pair, true);
        lean_dec(pair);
        let bytes = bytes?;
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
        let written = std::fs::File::create(&tmp).and_then(|mut f| {
            f.write_all(&bytes)?;
            f.sync_data()
        });
        if let Err(e) = written.and_then(|_| std::fs::rename(&tmp, path)) {
            let _ = std::fs::remove_file(&tmp);
            return Err(format!("{}: {e}", path.display()));
        }
        Ok(())
    }
}

/// Map the image file `path` back and return its root (owned; persistent objects), or `None`
/// when the file does not exist, is not a valid image, or was saved under another fingerprint.
/// The regions `deps` must stay loaded as long as the result is used.
pub unsafe fn load_image(
    path: &Path,
    fingerprint: &str,
    deps: Vec<RegionView>,
) -> Option<*mut lean_object> {
    unsafe {
        let p = path.to_str()?;
        if !path.exists() {
            return None;
        }
        let l = read_file(p, deps).ok()?;
        let pair = l.root;
        let ok =
            !lean_is_scalar(pair) && lean_ptr_tag(pair) == 0 && lean_ctor_num_objs(pair) == 2 && {
                let s = lean_ctor_get(pair, 0);
                !lean_is_scalar(s)
                    && lean_ptr_tag(s) == LeanString
                    && CStr::from_ptr(lean_string_cstr(s) as *const std::ffi::c_char).to_bytes()
                        == fingerprint.as_bytes()
            };
        if !ok {
            slean_olean_abi::reader::release(l.buffer, l.size, l.is_mmap);
            return None;
        }
        // The image stays mapped for the rest of the process, as imported regions do.
        Some(lean_ctor_get(pair, 1))
    }
}

/// The image file of an import fingerprint.
pub fn import_image_path(fingerprint: &str) -> Option<PathBuf> {
    Some(image_dir()?.join(format!("{fingerprint}.img")))
}

/// Marks `path` as just used (its modification time orders eviction).
fn touch(path: &Path) {
    if let Ok(f) = std::fs::File::options().append(true).open(path) {
        let _ = f.set_modified(std::time::SystemTime::now());
    }
}

/// Evicts the least recently used images of `dir` until they total at most `max_bytes`, never
/// `keep`.
pub fn evict(dir: &Path, max_bytes: u64, keep: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut images: Vec<(std::time::SystemTime, u64, PathBuf)> = entries
        .filter_map(|e| {
            let e = e.ok()?;
            let p = e.path();
            if p.extension()? != "img" {
                return None;
            }
            let m = e.metadata().ok()?;
            Some((m.modified().ok()?, m.len(), p))
        })
        .collect();
    let mut total: u64 = images.iter().map(|i| i.1).sum();
    images.sort();
    for (_, len, p) in images {
        if total <= max_bytes {
            break;
        }
        if p != keep && std::fs::remove_file(&p).is_ok() {
            total -= len;
        }
    }
}

fn max_bytes() -> u64 {
    std::env::var("SLEAN_IMAGE_MAX_BYTES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20 << 30)
}

/// `slean_import_image_load (imports : @& Array Import) (opts : @& Options) (trustLevel : UInt32)
/// (flags : UInt32) (moduleNames : @& Array Name) (regions : @& Array CompactedRegion) :
/// IO (Option Environment)`: the environment of a previous identical import, mapped back from
/// the cache, or `none`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_load(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let found = (|| {
            let fp = import_fingerprint(imports, opts, trust_level, flags, module_names, regions)
                .ok()?;
            let path = import_image_path(&fp)?;
            let env = load_image(&path, &fp, dep_regions(regions))?;
            touch(&path);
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

/// `slean_import_image_save (imports : @& Array Import) (opts : @& Options) (trustLevel : UInt32)
/// (flags : UInt32) (moduleNames : @& Array Name) (regions : @& Array CompactedRegion)
/// (env : @& Environment) : IO Bool`: snapshot `env` for later identical imports; `false` when
/// images are disabled or `env` cannot be snapshotted.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_import_image_save(
    imports: b_lean_obj_arg,
    opts: b_lean_obj_arg,
    trust_level: u32,
    flags: u32,
    module_names: b_lean_obj_arg,
    regions: b_lean_obj_arg,
    env: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let saved = (|| {
            let fp = import_fingerprint(imports, opts, trust_level, flags, module_names, regions)
                .ok()?;
            let path = import_image_path(&fp)?;
            if path.exists() {
                return Some(());
            }
            // the first miss of a key only leaves a marker
            let seen = path.with_extension("seen");
            if !seen.exists() {
                std::fs::create_dir_all(seen.parent()?).ok()?;
                std::fs::write(&seen, b"").ok()?;
                return None;
            }
            save_image(&path, &fp, env, dep_regions(regions)).ok()?;
            let _ = std::fs::remove_file(&seen);
            evict(path.parent()?, max_bytes(), &path);
            Some(())
        })();
        lean_io_result_mk_ok(lean_box(usize::from(saved.is_some())))
    }
}
