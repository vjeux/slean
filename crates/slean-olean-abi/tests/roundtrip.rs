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
    // SAFETY: initializes slean-rt once for the test process.
    INIT.call_once(|| unsafe { lean_initialize_runtime_module() });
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

/// spec 017 FR1: a region read and saved back gives the same bytes.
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
        let pair = io_value(lean_compacted_region_read(fname3, deps)).unwrap();
        let root = lean_ctor_get(pair, 0);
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
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        io_value(lean_compacted_region_free(region)).unwrap();
        lean_dec(clo);
        lean_dec(ctor);
        lean_dec(fname);
        lean_dec(fname3);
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
