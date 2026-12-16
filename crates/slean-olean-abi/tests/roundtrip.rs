//! The compacted-region externs against the reference toolchain's .olean files, on slean-rt's own
//! runtime: reading chains (mapped, and relocated when the base address is taken), saving them
//! back byte for byte, round trips of fresh objects, closures (format v3), and Lean's error
//! messages.

use slean_olean_abi::externs::{
    lean_compacted_region_free, lean_compacted_region_read, lean_compacted_region_save,
};
use slean_rt::lean::*;
use slean_term::hash::{ANONYMOUS_NAME_HASH, lean_string_hash, name_str_hash};
use std::ffi::{CStr, c_void};
use std::path::{Path, PathBuf};
use std::sync::Once;

/// `MAP_FIXED_NOREPLACE` where the kernel has it (Linux); elsewhere (macOS) none: the address is
/// a hint, which the kernel honors when the range is free (the test asserts it got it).
#[cfg(target_os = "linux")]
const MAP_NOREPLACE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(not(target_os = "linux"))]
const MAP_NOREPLACE: libc::c_int = 0;

// Lean's `Init` exports that slean-rt's runtime refers to (the tests link no compiled Lean code).

/// `IO.userError` (`IO.Error.userError` is the 19th constructor of `IO.Error`).
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let e = lean_alloc_ctor(18, 1, 0);
        lean_ctor_set(e, 0, s);
        e
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_eprintln(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        eprintln!(
            "{}",
            CStr::from_ptr(lean_string_cstr(s) as *const std::ffi::c_char).to_string_lossy()
        );
        lean_dec(s);
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// `IO.FS.Stream.ofHandle`: the runtime wraps the standard handles at initialization; these tests
/// never use the streams, so the handle stands in for its stream.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_stream_of_handle(h: *mut lean_object) -> *mut lean_object {
    h
}

fn init() {
    static INIT: Once = Once::new();
    // Initializes slean-rt once for the test process.
    INIT.call_once(|| {
        // A validation record and key of this test process's own (spec 017 FR22).
        let d = std::env::temp_dir().join(format!("slean-roundtrip-{}", std::process::id()));
        // SAFETY: before any thread of this process reads the environment.
        unsafe {
            std::env::set_var("XDG_CACHE_HOME", d.join("cache-home"));
            std::env::set_var("XDG_CONFIG_HOME", d.join("config"));
            lean_initialize_runtime_module();
        }
    });
}

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

unsafe fn mk_str(s: &str) -> *mut lean_object {
    unsafe { mk_string(s) }
}

/// A `Name` object with its cached hash (`Name.str` has a computed `hash` field).
unsafe fn mk_name(dotted: &str) -> *mut lean_object {
    unsafe {
        let mut n = lean_box(0);
        let mut h = ANONYMOUS_NAME_HASH;
        for part in dotted.split('.') {
            h = name_str_hash(h, lean_string_hash(part));
            let o = lean_alloc_ctor(1, 2, 8);
            lean_ctor_set(o, 0, n);
            lean_ctor_set(o, 1, mk_str(part));
            lean_ctor_set_uint64(o, 16, h);
            n = o;
        }
        n
    }
}

unsafe fn mk_array(items: &[*mut lean_object]) -> *mut lean_object {
    unsafe {
        let a = lean_alloc_array(items.len(), items.len());
        for (i, &x) in items.iter().enumerate() {
            lean_inc(x);
            *lean_array_cptr(a).add(i) = x;
        }
        a
    }
}

/// The value of an `IO` result (owned), or the error message.
unsafe fn io_value(r: *mut lean_object) -> Result<*mut lean_object, String> {
    unsafe {
        if lean_io_result_is_ok(r) {
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            Ok(v)
        } else {
            let e = lean_ctor_get(r, 0);
            let msg = lean_ctor_get(e, 0);
            let s = CStr::from_ptr(lean_string_cstr(msg) as *const std::ffi::c_char)
                .to_string_lossy()
                .into_owned();
            lean_dec(r);
            Err(s)
        }
    }
}

/// The part files of a module, in chain order.
fn parts(base: &Path) -> Vec<PathBuf> {
    let mut v = vec![base.to_path_buf()];
    for ext in ["olean.server", "olean.private"] {
        let p = base.with_extension(ext);
        if p.exists() {
            v.push(p);
        }
    }
    v
}

/// Read a module's chain as `readModuleDataPartsOfMod` does: each part with the earlier parts
/// as dependency regions. Returns (root, region) per part.
unsafe fn read_chain(files: &[PathBuf]) -> Vec<(*mut lean_object, *mut lean_object)> {
    unsafe {
        let mut out: Vec<(*mut lean_object, *mut lean_object)> = Vec::new();
        for f in files {
            let regions: Vec<*mut lean_object> = out.iter().map(|p| p.1).collect();
            let deps = mk_array(&regions);
            let name = mk_str(f.to_str().unwrap());
            let pair =
                io_value(lean_compacted_region_read(name, deps)).unwrap_or_else(|e| panic!("{e}"));
            lean_dec(name);
            lean_dec(deps);
            let root = lean_ctor_get(pair, 0);
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            lean_dec(pair);
            out.push((root, region));
        }
        out
    }
}

/// Save the roots as one chain (as `saveModuleDataParts`), returning the written files' bytes.
unsafe fn save_chain(module: &str, roots: &[*mut lean_object], dir: &Path) -> Vec<Vec<u8>> {
    unsafe {
        let key = mk_name(module);
        let deps = mk_array(&[]);
        let mut prev = lean_box(0);
        let mut out = Vec::new();
        for (i, &root) in roots.iter().enumerate() {
            let f = dir.join(format!("part{i}.olean"));
            let name = mk_str(f.to_str().unwrap());
            let handle = io_value(lean_compacted_region_save(name, key, root, deps, prev, 0))
                .unwrap_or_else(|e| panic!("{e}"));
            lean_dec(name);
            out.push(std::fs::read(&f).unwrap());
            std::fs::remove_file(&f).unwrap();
            let some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, handle);
            prev = some;
        }
        lean_dec(prev);
        lean_dec(deps);
        lean_dec(key);
        out
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-olean-abi-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn module_name(lib: &Path, olean: &Path) -> String {
    olean
        .strip_prefix(lib)
        .unwrap()
        .with_extension("")
        .to_str()
        .unwrap()
        .replace('/', ".")
}

/// Panics unless `saved` is `f`'s bytes, naming the first byte that differs.
fn assert_same_bytes(f: &Path, saved: &[u8]) {
    let orig = std::fs::read(f).unwrap();
    if orig == saved {
        return;
    }
    let at = orig
        .iter()
        .zip(saved)
        .position(|(a, b)| a != b)
        .unwrap_or(orig.len().min(saved.len()));
    panic!(
        "{} differs from byte {at} ({} bytes read, {} saved): {:02x?} read, {:02x?} saved",
        f.display(),
        orig.len(),
        saved.len(),
        &orig[at..orig.len().min(at + 16)],
        &saved[at..saved.len().min(at + 16)],
    );
}

/// spec 017 FR1: a region read and saved back gives the same bytes, a module's `.olean` parts
/// included: each big number object is written as its own copy, as Lean's compactor writes it
/// (Prelude's parts hold equal big numbers in distinct objects).
#[test]
fn read_and_save_back_byte_for_byte() {
    init();
    let lib = lib_lean();
    let dir = temp_dir("roundtrip");
    for m in ["Init/Prelude.olean", "Init/Core.olean", "Lean/Expr.olean"] {
        let base = lib.join(m);
        let files = parts(&base);
        // SAFETY: reads and saves Lean objects through the externs.
        unsafe {
            let chain = read_chain(&files);
            let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
            let saved = save_chain(&module_name(&lib, &base), &roots, &dir);
            for (f, s) in files.iter().zip(&saved) {
                assert_same_bytes(f, s);
            }
            for (_, region) in chain.into_iter().rev() {
                io_value(lean_compacted_region_free(region)).unwrap();
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// With the base address taken, the chain is read into heap buffers and every pointer is fixed
/// (the dependent parts through their dependency regions); the objects still save back to the
/// same bytes.
/// spec 017 FR1: a chain of relocated regions saves back byte for byte.
#[test]
fn relocated_chain_saves_back_byte_for_byte() {
    init();
    let lib = lib_lean();
    let dir = temp_dir("relocated");
    let base = lib.join("Init/Data/Nat/Basic.olean");
    let files = parts(&base);
    let bytes = std::fs::read(&files[0]).unwrap();
    let addr = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) as usize;
    // SAFETY: an anonymous page at the module's base address (never replacing a mapping), then
    // reads and saves through the externs.
    unsafe {
        let block = libc::mmap(
            addr as *mut c_void,
            4096,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | MAP_NOREPLACE,
            -1,
            0,
        );
        assert_eq!(block as usize, addr, "could not reserve the base address");
        let chain = read_chain(&files);
        let region0 = chain[0].1;
        assert_eq!(
            lean_ctor_get_uint8(region0, 40),
            0,
            "part 0 must not be mapped"
        );
        let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
        let saved = save_chain(&module_name(&lib, &base), &roots, &dir);
        for (f, s) in files.iter().zip(&saved) {
            assert!(std::fs::read(f).unwrap() == *s, "{} differs", f.display());
        }
        for (_, region) in chain.into_iter().rev() {
            io_value(lean_compacted_region_free(region)).unwrap();
        }
        libc::munmap(block, 4096);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

unsafe extern "C" fn dummy_fn(x: *mut lean_object) -> *mut lean_object {
    x
}

/// Fresh objects of every kind round-trip; closures need `allowClosures` (format v3).
#[test]
fn fresh_objects_round_trip() {
    init();
    let dir = temp_dir("fresh");
    // SAFETY: builds objects with slean-rt and passes them through the externs.
    unsafe {
        let big = lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        let s = mk_str("héllo");
        let arr = mk_array(&[s, big, lean_box(7)]);
        let ctor = lean_alloc_ctor(3, 2, 8);
        lean_ctor_set(ctor, 0, arr);
        lean_ctor_set(ctor, 1, mk_str("héllo"));
        lean_ctor_set_uint64(ctor, 16, 0xdead_beef);
        lean_dec(s);
        lean_dec(big);
        let key = mk_name("Fresh.Module");
        let deps = mk_array(&[]);
        let f = dir.join("fresh.olean");
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            ctor,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap();
        lean_dec(handle);
        let pair = io_value(lean_compacted_region_read(fname, deps)).unwrap();
        let root = lean_ctor_get(pair, 0);
        assert_eq!(lean_ptr_tag(root), 3);
        assert_eq!(lean_ctor_get_uint64(root, 16), 0xdead_beef);
        let a = lean_ctor_get(root, 0);
        assert_eq!(lean_array_size(a), 3);
        let s1 = lean_array_get_core(a, 0);
        let s2 = lean_ctor_get(root, 1);
        assert_eq!(s1, s2, "equal strings are shared");
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(s1) as *const _)
                .to_str()
                .unwrap(),
            "héllo"
        );
        let n = lean_array_get_core(a, 1);
        let back = lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        assert!(lean_nat_eq(n, back));
        lean_dec(back);
        assert_eq!(lean_array_get_core(a, 2), lean_box(7));
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        io_value(lean_compacted_region_free(region)).unwrap();

        // A closure is refused in v2 and kept (code pointer and captured values) in v3.
        let clo = lean_alloc_closure(dummy_fn as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, mk_str("captured"));
        let f3 = dir.join("closure.olean");
        let fname3 = mk_str(f3.to_str().unwrap());
        let err = io_value(lean_compacted_region_save(
            fname3,
            key,
            clo,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert!(err.contains("Closures cannot be compacted"), "{err}");
        let handle = io_value(lean_compacted_region_save(
            fname3,
            key,
            clo,
            deps,
            lean_box(0),
            1,
        ))
        .unwrap();
        lean_dec(handle);
        let closures_format = if slean_version::HAS_OLEAN_V4 { 4 } else { 3 };
        assert_eq!(
            std::fs::read(&f3).unwrap()[5],
            closures_format,
            "format v3 (v4 from v4.37)"
        );
        // spec 017 FR22: Lean's reader reads the v3/v4 region back as this user's own snapshot
        // (sealed when saved); a copy of it (another identity, no seal) is refused, and
        // slean-image's policy reads it, code pointer and captured values kept.
        let own = io_value(lean_compacted_region_read(fname3, deps))
            .expect("this user's own snapshot reads");
        let region = lean_ctor_get(own, 1);
        lean_inc(region);
        lean_dec(own);
        lean_dec(io_value(lean_compacted_region_free(region)).unwrap());
        let copy = f3.with_extension("copy");
        std::fs::copy(&f3, &copy).unwrap();
        let fcopy = mk_str(copy.to_str().unwrap());
        let refused = io_value(lean_compacted_region_read(fcopy, deps)).unwrap_err();
        lean_dec(fcopy);
        assert!(
            refused.contains(slean_olean_abi::reader::REFUSED),
            "{refused}"
        );
        let l = slean_olean_abi::reader::read_file_with(
            f3.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::IMAGE,
        )
        .unwrap();
        let root = l.root;
        assert_eq!(lean_ptr_tag(root), LeanClosure);
        assert_eq!(lean_closure_fun(root), dummy_fn as *mut c_void);
        assert_eq!(lean_closure_arity(root), 2);
        let cap = lean_closure_get(root, 0);
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(cap) as *const _)
                .to_str()
                .unwrap(),
            "captured"
        );
        slean_olean_abi::reader::release(l.buffer, l.size, l.is_mmap);
        lean_dec(clo);
        lean_dec(ctor);
        lean_dec(fname);
        lean_dec(fname3);
        lean_dec(deps);
        lean_dec(key);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 003 FR15: an external object whose value gives a replacement is written as that
/// replacement, once however often the graph reaches it (in a constructor and in an array here),
/// and an external whose value gives none is refused.
#[test]
fn live_externals_compact_as_their_replacement() {
    use lean_obj::Value;
    use lean_obj::external::{ExternalClass, ExternalValue};
    struct Replaced(u64);
    impl ExternalValue for Replaced {
        fn compact_as(&self) -> Option<lean_obj::Obj> {
            Some(
                lean_obj::Obj::new_ctor(
                    2,
                    [
                        lean_obj::LString::new("replaced").into_obj(),
                        lean_obj::Obj::boxed(self.0 as usize),
                    ],
                    0,
                )
                .finish(),
            )
        }
    }
    struct Opaque;
    impl ExternalValue for Opaque {}
    init();
    let dir = temp_dir("external");
    // SAFETY: builds objects with slean-rt and passes them through the externs.
    unsafe {
        let ext = lean_obj::ffi::into_raw(ExternalClass::<Replaced>::of().wrap(Replaced(5)));
        lean_inc(ext);
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, ext);
        let root = mk_array(&[r, ext]);
        lean_dec(r);
        lean_dec(ext);
        let key = mk_name("External.Module");
        let deps = mk_array(&[]);
        let f = dir.join("external.olean");
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            root,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap();
        lean_dec(handle);
        let pair = io_value(lean_compacted_region_read(fname, deps)).unwrap();
        let back = lean_ctor_get(pair, 0);
        assert_eq!(lean_array_size(back), 2);
        let in_ctor = lean_ctor_get(lean_array_get_core(back, 0), 0);
        let in_array = lean_array_get_core(back, 1);
        assert_eq!(in_ctor, in_array, "one replacement for the one external");
        assert_eq!(lean_ptr_tag(in_array), 2);
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(lean_ctor_get(in_array, 0)) as *const _)
                .to_str()
                .unwrap(),
            "replaced"
        );
        assert_eq!(lean_ctor_get(in_array, 1), lean_box(5));
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        io_value(lean_compacted_region_free(region)).unwrap();

        let opaque = lean_obj::ffi::into_raw(ExternalClass::<Opaque>::of().wrap(Opaque));
        let f2 = dir.join("opaque.olean");
        let fname2 = mk_str(f2.to_str().unwrap());
        let err = io_value(lean_compacted_region_save(
            fname2,
            key,
            opaque,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert!(
            err.contains("external objects cannot be compacted"),
            "{err}"
        );
        lean_dec(opaque);
        lean_dec(root);
        lean_dec(fname);
        lean_dec(fname2);
        lean_dec(deps);
        lean_dec(key);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn errors_are_leans() {
    init();
    let dir = temp_dir("errors");
    // SAFETY: calls the externs on bad inputs.
    unsafe {
        let deps = mk_array(&[]);
        let missing = dir.join("missing.olean");
        let name = mk_str(missing.to_str().unwrap());
        let e = io_value(lean_compacted_region_read(name, deps)).unwrap_err();
        assert_eq!(
            e,
            format!(
                "failed to open file '{}': No such file or directory",
                missing.display()
            )
        );
        lean_dec(name);
        let garbage = dir.join("garbage.olean");
        std::fs::write(&garbage, vec![7u8; 200]).unwrap();
        let name = mk_str(garbage.to_str().unwrap());
        let e = io_value(lean_compacted_region_read(name, deps)).unwrap_err();
        assert_eq!(
            e,
            format!(
                "failed to read file '{}', invalid header",
                garbage.display()
            )
        );
        lean_dec(name);
        let key = mk_name("M");
        let nodir = dir.join("no/such/dir/x.olean");
        let name = mk_str(nodir.to_str().unwrap());
        let e = io_value(lean_compacted_region_save(
            name,
            key,
            lean_box(1),
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert_eq!(
            e,
            format!(
                "failed to write '{}': failed to create file",
                nodir.display()
            )
        );
        lean_dec(name);
        lean_dec(key);
        lean_dec(deps);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Regions read through a directory's region archive: mapped from the archive (counted by
/// `archive::hits`), the same objects as from the files (they save back to the files' bytes), and
/// a part whose file was rewritten is read from its file while its module's other parts still
/// come from the archive.
/// spec 017 FR2: archived regions read like the files.
#[test]
fn archived_regions_read_like_files() {
    init();
    let lib = lib_lean();
    let dir = temp_dir("archive");
    let out = temp_dir("archive-out");
    let rel = "Init/Data/Array/Basic.olean";
    let originals = parts(&lib.join(rel));
    let copies: Vec<PathBuf> = originals
        .iter()
        .map(|f| dir.join(f.strip_prefix(&lib).unwrap()))
        .collect();
    std::fs::create_dir_all(copies[0].parent().unwrap()).unwrap();
    for (o, c) in originals.iter().zip(&copies) {
        std::fs::copy(o, c).unwrap();
    }
    let stats = slean_olean_abi::archive::build(&dir).unwrap();
    assert_eq!(stats.regions, copies.len());
    let module = module_name(&lib, &lib.join(rel));
    // SAFETY: reads and saves Lean objects through the externs.
    unsafe {
        let before = slean_olean_abi::archive::hits();
        let chain = read_chain(&copies);
        assert_eq!(
            slean_olean_abi::archive::hits() - before,
            copies.len() as u64
        );
        let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
        let saved = save_chain(&module, &roots, &out);
        for (f, s) in originals.iter().zip(&saved) {
            assert!(std::fs::read(f).unwrap() == *s, "{} differs", f.display());
        }
        for (_, region) in chain.into_iter().rev() {
            io_value(lean_compacted_region_free(region)).unwrap();
        }

        // the main part rewritten in place: read from its file, the other parts still archived
        std::fs::write(&copies[0], std::fs::read(&originals[0]).unwrap()).unwrap();
        let before = slean_olean_abi::archive::hits();
        let chain = read_chain(&copies);
        assert_eq!(
            slean_olean_abi::archive::hits() - before,
            copies.len() as u64 - 1
        );
        let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
        let saved = save_chain(&module, &roots, &out);
        for (f, s) in originals.iter().zip(&saved) {
            assert!(std::fs::read(f).unwrap() == *s, "{} differs", f.display());
        }
        for (_, region) in chain.into_iter().rev() {
            io_value(lean_compacted_region_free(region)).unwrap();
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
}

/// spec 011 FR32: a module's parts read again in the same process, unchanged, with the same
/// dependencies, are the first read's regions (the same roots and bytes, nothing read or fixed up
/// again, counted as shared reads), held until every read freed them; a rewritten part, or the
/// same file with other dependencies, is read afresh. From the files and through an archive.
#[test]
fn unchanged_regions_are_shared_by_their_reads() {
    init();
    let lib = lib_lean();
    let rel = "Init/Data/Array/Basic.olean";
    let originals = parts(&lib.join(rel));
    for archived in [false, true] {
        let dir = temp_dir(if archived {
            "shared-archive"
        } else {
            "shared-files"
        });
        let copies: Vec<PathBuf> = originals
            .iter()
            .map(|f| dir.join(f.strip_prefix(&lib).unwrap()))
            .collect();
        std::fs::create_dir_all(copies[0].parent().unwrap()).unwrap();
        for (o, c) in originals.iter().zip(&copies) {
            std::fs::copy(o, c).unwrap();
        }
        if archived {
            slean_olean_abi::archive::build(&dir).unwrap();
        }
        // SAFETY: reads and frees regions through the externs.
        unsafe {
            let shared = || slean_olean_abi::reader::read_counts().3;
            let buffer = |region: *mut lean_object| {
                (lean_ctor_get(region, 1) as usize).wrapping_sub(lean_ctor_get_usize(region, 4))
                    as *mut u8
            };
            let first = read_chain(&copies);
            let before = shared();
            let second = read_chain(&copies);
            assert_eq!(shared() - before, copies.len() as u64, "every part shared");
            for (a, b) in first.iter().zip(&second) {
                assert_eq!(a.0, b.0, "the same root");
                assert_eq!(buffer(a.1), buffer(b.1), "the same bytes");
                assert_eq!(slean_olean_abi::reader::shared_holders(buffer(a.1)), 2);
            }
            // the same file with other dependencies (none): read afresh
            let name = mk_str(copies[1].to_str().unwrap());
            let none = mk_array(&[]);
            let other = io_value(lean_compacted_region_read(name, none));
            lean_dec(name);
            lean_dec(none);
            if let Ok(pair) = other {
                let region = lean_ctor_get(pair, 1);
                assert_ne!(buffer(region), buffer(first[1].1), "other dependencies");
                lean_inc(region);
                lean_dec(pair);
                io_value(lean_compacted_region_free(region)).unwrap();
            }
            // the first reads freed: the regions stay (the second reads hold them)
            let main = buffer(first[0].1);
            for (_, region) in first.into_iter().rev() {
                io_value(lean_compacted_region_free(region)).unwrap();
            }
            assert_eq!(slean_olean_abi::reader::shared_holders(main), 1);
            assert!(
                slean_olean_abi::reader::region_data_section(main as usize).is_some(),
                "still validated and mapped"
            );
            for (_, region) in second.into_iter().rev() {
                io_value(lean_compacted_region_free(region)).unwrap();
            }
            assert_eq!(slean_olean_abi::reader::shared_holders(main), 0);
            assert!(
                slean_olean_abi::reader::region_data_section(main as usize).is_none(),
                "released with its last read"
            );

            // the main part rewritten in place (a new change time): read afresh, from its file
            let third = read_chain(&copies);
            std::thread::sleep(std::time::Duration::from_millis(10));
            std::fs::write(&copies[0], std::fs::read(&originals[0]).unwrap()).unwrap();
            let before = shared();
            let fourth = read_chain(&copies);
            assert_eq!(
                shared() - before,
                0,
                "a rewritten part and its dependents read afresh"
            );
            assert_ne!(buffer(third[0].1), buffer(fourth[0].1));
            for (_, region) in third.into_iter().chain(fourth).rev() {
                io_value(lean_compacted_region_free(region)).unwrap();
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 036 FR3: v4.37's format 4 is format 3's layout under version 4, closures or not, with its
/// trailer (closure offsets and library table) reserved in the compactor at once: each reservation
/// rounds up to 8 bytes, so without closures the reserved size is the file's (format 3 reserved
/// the count and the table apart, 8 bytes more), from which the next part of a chain is placed.
#[test]
fn format_4_lays_out_format_3_with_one_trailer_reservation() {
    use slean_olean_abi::externs::{new_state, save_part_as};
    init();
    // SAFETY: builds objects with slean-rt and compacts them.
    unsafe {
        let data = lean_alloc_ctor(1, 1, 8);
        lean_ctor_set(data, 0, mk_str("format four"));
        lean_ctor_set_uint64(data, 8, 42);
        let key = mk_name("Format.Four");
        let save = |allow: bool, v4: bool| {
            let mut st = new_state(key, Vec::new(), allow);
            let bytes = save_part_as(&mut st, data, allow, v4).unwrap();
            (bytes, st.compactor.data().len())
        };
        let (v4, reserved4) = save(false, true);
        let (v4c, _) = save(true, true);
        let (v3, reserved3) = save(true, false);
        let (v2, _) = save(false, false);
        assert_eq!((v4[5], v3[5], v2[5]), (4, 3, 2), "the header's version");
        let data_size = u64::from_le_bytes(v4[88..96].try_into().unwrap()) as usize;
        // no closures: a count of 0 offsets and a table of 0 libraries
        assert_eq!(v4.len(), 96 + data_size + 8);
        assert_eq!(&v4[96 + data_size..], &[0u8; 8]);
        assert_eq!(v4, v4c, "the same file, closures allowed or not");
        assert_eq!(&v4[6..], &v3[6..], "format 3's bytes past the version");
        assert_eq!(reserved4, v4.len(), "the trailer reserved at once");
        assert_eq!(
            reserved3,
            v3.len() + 8,
            "format 3's count and table reserved apart"
        );
        lean_dec(data);
        lean_dec(key);
    }
}

/// spec 036 FR3: every expression of a toolchain's modules (their constants' types and values), its
/// `Expr.data` recomputed by slean-data's computed-field overrides (`Lean.Expr.<c>._override`)
/// from the children it holds: v4.37's 32-bit hashes (`mixHash32` over the children's,
/// `Literal.natHash`) against v4.37's own oleans, v4.36's against v4.36's.
#[test]
fn expression_data_recomputes_exactly() {
    use lean_obj::Value;
    use lean_types::lean::environment::{ModuleData, ModuleDataApi};
    use lean_types::lean::expr::{Expr, ExprApi, ExprView};
    use lean_types::prelude::*;
    use slean_lean::data::vocab::declaration::{ci_type, value_q};
    use slean_lean::data::vocab::expr as x;
    init();
    let lib = lib_lean();
    let mut seen = std::collections::HashSet::new();
    let mut checked = 0usize;
    for m in [
        "Init/Prelude.olean",
        "Init/Core.olean",
        "Init/Data/Nat/Basic.olean",
        "Lean/Expr.olean",
        "Lean/Meta/Basic.olean",
    ] {
        let files = parts(&lib.join(m));
        // SAFETY: reads regions through the externs; their roots stay alive while viewed.
        unsafe {
            let chain = read_chain(&files);
            let mut todo: Vec<Expr> = Vec::new();
            for (root, _) in &chain {
                let md: &ModuleData = lean_obj::ffi::borrow(root);
                for ci in md.constants().iter() {
                    todo.push(ci_type(ci));
                    if let Some(v) = value_q(ci.clone(), true).get() {
                        todo.push(v.clone());
                    }
                }
            }
            while let Some(e) = todo.pop() {
                // `Obj` is a pointer: the object's address names a shared subterm once
                let addr = *(e.as_obj() as *const lean_obj::Obj as *const usize);
                if !seen.insert(addr) {
                    continue;
                }
                let rebuilt = match e.view() {
                    ExprView::Bvar { de_bruijn_index } => x::bvar_override(de_bruijn_index.clone()),
                    ExprView::Fvar { fvar_id } => x::fvar_override(fvar_id.clone()),
                    ExprView::Mvar { mvar_id } => x::mvar_override(mvar_id.clone()),
                    ExprView::Sort { u } => x::sort_override(u.clone()),
                    ExprView::Const { decl_name, us } => {
                        x::const_override(decl_name.clone(), us.clone())
                    }
                    ExprView::App { r#fn, arg } => {
                        todo.push(r#fn.clone());
                        todo.push(arg.clone());
                        x::app_override(r#fn.clone(), arg.clone())
                    }
                    ExprView::Lam {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        todo.push(binder_type.clone());
                        todo.push(body.clone());
                        x::lam_override(
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            binder_info,
                        )
                    }
                    ExprView::ForallE {
                        binder_name,
                        binder_type,
                        body,
                        binder_info,
                    } => {
                        todo.push(binder_type.clone());
                        todo.push(body.clone());
                        x::forall_e_override(
                            binder_name.clone(),
                            binder_type.clone(),
                            body.clone(),
                            binder_info,
                        )
                    }
                    ExprView::LetE {
                        decl_name,
                        r#type,
                        value,
                        body,
                        nondep,
                    } => {
                        todo.push(r#type.clone());
                        todo.push(value.clone());
                        todo.push(body.clone());
                        x::let_e_override(
                            decl_name.clone(),
                            r#type.clone(),
                            value.clone(),
                            body.clone(),
                            nondep,
                        )
                    }
                    ExprView::Lit { a0 } => x::lit_override(a0.clone()),
                    ExprView::Mdata { data_0, expr } => {
                        todo.push(expr.clone());
                        x::mdata_override(data_0.clone(), expr.clone())
                    }
                    ExprView::Proj {
                        type_name,
                        idx,
                        r#struct,
                    } => {
                        todo.push(r#struct.clone());
                        x::proj_override(type_name.clone(), idx.clone(), r#struct.clone())
                    }
                    _ => unreachable!(),
                };
                assert_eq!(
                    rebuilt.data(),
                    e.data(),
                    "{m}: {} rebuilt with another Expr.data",
                    slean_lean::data::vocab::expr::ctor_name(&e).as_str()
                );
                checked += 1;
            }
        }
    }
    assert!(checked > 100_000, "only {checked} expressions");
}

/// slean-frontend's `lean_expr_mk_app_data` (cpp/expr.rs), which this binary does not link: the
/// Expr data test's `Expr.app` override calls it.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_expr_mk_app_data(f_data: u64, a_data: u64) -> u64 {
    slean_leanobj::expr::mk_app_data(f_data, a_data)
}

/// slean-frontend's `lean_expr_mk_data` (cpp/expr.rs), likewise: a 32-bit hash from v4.37.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_expr_mk_data(
    hash: slean_leanobj::expr::DataHash,
    bvar_range: *mut lean_object,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
) -> u64 {
    use lean_obj::Value;
    // SAFETY: Lean passes the range borrowed.
    let range: &lean_obj::Nat = unsafe { lean_obj::ffi::borrow(&bvar_range) };
    slean_leanobj::expr::mk_data(
        hash,
        range.as_obj(),
        approx_depth,
        has_fvar,
        has_expr_mvar,
        has_level_mvar,
        has_level_param,
    )
    .unwrap()
}

/// slean-frontend's `lean_level_mk_data` (cpp/level.rs), likewise (`Level` constructors).
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_level_mk_data(
    h: u64,
    depth: *mut lean_object,
    has_mvar: u8,
    has_param: u8,
) -> u64 {
    use lean_obj::Value;
    // SAFETY: Lean passes the depth borrowed.
    let depth: &lean_obj::Nat = unsafe { lean_obj::ffi::borrow(&depth) };
    slean_leanobj::level::mk_data(h, depth.as_obj(), has_mvar, has_param).unwrap()
}

/// `Name.hash`'s override (the cached hash of `Name.str`/`Name.num`, 1723 for `anonymous`),
/// compiled Lean code this binary does not link.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn l_Lean_Name_hash___override(n: *mut lean_object) -> u64 {
    // SAFETY: a borrowed `Name`: boxed `anonymous`, or a constructor whose scalar area starts with
    // its hash after its two fields.
    unsafe {
        if lean_is_scalar(n) {
            1723
        } else {
            lean_ctor_get_uint64(n, 2 * 8)
        }
    }
}
