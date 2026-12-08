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
//! region file's identity (path, size, mtime, ctime, device, inode) and base address, and the identity
//! of the running binary and its loaded libraries. Images live in `$SLEAN_IMAGE_DIR`, else
//! `$XDG_CACHE_HOME/slean/images`, else `~/.cache/slean/images`; `SLEAN_IMAGES=0` disables them,
//! `SLEAN_IMAGE_STATS` prints what each saved image holds and costs, and `SLEAN_IMAGE_LOG=<file>`
//! appends one line per lookup and save (hit, miss, reject, marker, save, save-failed).
//! An image is written the second time its key misses (the first miss leaves a marker), so
//! one-off imports cost nothing (`SLEAN_IMAGES=always` writes it on the first miss); the directory is kept under `$SLEAN_IMAGE_MAX_BYTES` (default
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

    /// A file's identity: its path and `(size, mtime, ctime, dev, ino)`, or its absence. The
    /// change time cannot be set from user space and moves on every write, rename into place or
    /// inode reuse, so a file with other contents never has the identity an image recorded,
    /// even when a tool restores its size and modification time.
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
        self.u64(st.st_ctime as u64);
        self.u64(st.st_ctime_nsec as u64);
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

/// The symbol name of a code address (`dladdr`), or the address.
fn code_name(f: *mut core::ffi::c_void) -> String {
    unsafe {
        let mut info: libc::Dl_info = std::mem::zeroed();
        if libc::dladdr(f, &mut info) != 0 {
            if !info.dli_sname.is_null() {
                return CStr::from_ptr(info.dli_sname)
                    .to_string_lossy()
                    .into_owned();
            }
            // a local symbol: its offset in the file, for `nm`
            let file = if info.dli_fname.is_null() {
                String::new()
            } else {
                CStr::from_ptr(info.dli_fname)
                    .to_string_lossy()
                    .into_owned()
            };
            return format!("{file}+{:#x}", f as usize - info.dli_fbase as usize);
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

/// Counts the objects a snapshot of `root` would copy, without forcing or waiting for anything.
pub unsafe fn census(root: b_lean_obj_arg, deps: &[RegionView]) -> Census {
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
            // an unevaluated thunk stays unevaluated: forcing it at save time would move its
            // evaluation (and allocations, i.e. heartbeats) out of the command that forces it
            lazy_thunks: true,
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
        let stats = std::env::var_os("SLEAN_IMAGE_STATS").is_some();
        let moved = deps.iter().filter(|d| d.begin != d.base_addr).count();
        let ndeps = deps.len();
        let t = std::time::Instant::now();
        let l = read_file(p, deps).ok()?;
        if stats {
            eprintln!(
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

/// Appends `<event> <fingerprint> <pid>` to `$SLEAN_IMAGE_LOG`, if set (one `write` in append mode,
/// so concurrent processes do not interleave lines).
fn log_event(event: &str, fp: &str) {
    let Some(log) = std::env::var_os("SLEAN_IMAGE_LOG") else {
        return;
    };
    if let Ok(mut f) = std::fs::File::options().append(true).create(true).open(log) {
        let _ = f.write_all(format!("{event} {fp} {}\n", std::process::id()).as_bytes());
    }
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
            let dir = image_dir()?;
            let fp = import_fingerprint(imports, opts, trust_level, flags, module_names, regions)
                .ok()?;
            let path = dir.join(format!("{fp}.img"));
            if !path.exists() {
                log_event("miss", &fp);
                return None;
            }
            let Some(env) = load_image(&path, &fp, dep_regions(regions)) else {
                log_event("reject", &fp);
                return None;
            };
            log_event("hit", &fp);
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
            let dir = image_dir()?;
            let fp = import_fingerprint(imports, opts, trust_level, flags, module_names, regions)
                .ok()?;
            let path = dir.join(format!("{fp}.img"));
            if path.exists() {
                return Some(());
            }
            // the first miss of a key only leaves a marker (unless `SLEAN_IMAGES=always`)
            let seen = path.with_extension("seen");
            let always = std::env::var_os("SLEAN_IMAGES").is_some_and(|v| v == "always");
            if !always && !seen.exists() {
                std::fs::create_dir_all(seen.parent()?).ok()?;
                std::fs::write(&seen, b"").ok()?;
                log_event("marker", &fp);
                return None;
            }
            if std::env::var_os("SLEAN_IMAGE_STATS").is_some() {
                let t = std::time::Instant::now();
                let c = census(env, &dep_regions(regions));
                eprintln!("slean-image census ({:?}): {c:?}", t.elapsed());
            }
            let t = std::time::Instant::now();
            if let Err(e) = save_image(&path, &fp, env, dep_regions(regions)) {
                log_event("save-failed", &fp);
                if std::env::var_os("SLEAN_IMAGE_STATS").is_some() {
                    eprintln!("slean-image: not saved: {e}");
                }
                return None;
            }
            log_event("save", &fp);
            if std::env::var_os("SLEAN_IMAGE_STATS").is_some() {
                let size = std::fs::metadata(&path).map(|m| m.len()).unwrap_or(0);
                eprintln!("slean-image: saved {size} bytes in {:?}", t.elapsed());
            }
            let _ = std::fs::remove_file(&seen);
            evict(path.parent()?, max_bytes(), &path);
            Some(())
        })();
        lean_io_result_mk_ok(lean_box(usize::from(saved.is_some())))
    }
}

/// `slean_import_image_load` and `_save`, for a binary that must keep them in its link (in place
/// of the C defaults of lean-patches/0040).
pub fn entry_points() -> [*const (); 2] {
    [
        slean_import_image_load as *const (),
        slean_import_image_save as *const (),
    ]
}
