//! finalizeImport's constant maps built in Rust (`import::build_maps`) have Lean's exact
//! `Std.HashMap` layout: folding the private map by consing (`env.constants.toList`) gives the
//! order `slean export` reproduces, which is byte-identical to `leanexport`'s on all of Mathlib.
//! The maps are read from the toolchain's own `.olean` files through the compacted-region
//! externs, on slean-rt's runtime.

use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_olean_abi::import::build_maps;
use slean_rt::lean::*;
use slean_term::{NameView, Terms};
use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::sync::Once;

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
        lean_dec(s);
        lean_io_result_mk_ok(lean_box(0))
    }
}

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

/// The roots of a module's parts, read as `readModuleDataPartsOfMod` (the first is its exported
/// data, the last its private data).
unsafe fn read_parts(files: &[PathBuf]) -> Vec<*mut lean_object> {
    unsafe {
        let mut regions: Vec<*mut lean_object> = Vec::new();
        let mut roots = Vec::new();
        for f in files {
            let deps = lean_alloc_array(regions.len(), regions.len());
            for (i, &r) in regions.iter().enumerate() {
                lean_inc(r);
                *lean_array_cptr(deps).add(i) = r;
            }
            let name = mk_string(f.to_str().unwrap());
            let r = lean_compacted_region_read(name, deps, lean_box(0));
            assert!(lean_io_result_is_ok(r), "reading {}", f.display());
            let pair = lean_io_result_get_value(r);
            roots.push(lean_ctor_get(pair, 0));
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            regions.push(region);
            lean_dec(name);
            lean_dec(deps);
        }
        roots
    }
}

/// The root of a module's last part (its private data).
unsafe fn read_module(files: &[PathBuf]) -> *mut lean_object {
    unsafe { *read_parts(files).last().unwrap() }
}

/// The components of a `Name` object.
unsafe fn components(mut n: *mut lean_object) -> Vec<String> {
    let mut v = Vec::new();
    unsafe {
        while !lean_is_scalar(n) {
            let c = lean_ctor_get(n, 1);
            v.push(if lean_ptr_tag(n) == 1 {
                CStr::from_ptr(lean_string_cstr(c) as *const std::ffi::c_char)
                    .to_string_lossy()
                    .into_owned()
            } else {
                lean_unbox(c).to_string()
            });
            n = lean_ctor_get(n, 0);
        }
    }
    v.reverse();
    v
}

/// spec 018 FR9: with nothing a database recorded (no `SLEAN_DB`), a module is read from its
/// file and the constant maps read its names' own hashes.
#[test]
fn without_a_database_nothing_is_recorded() {
    init();
    let core = lib_lean().join("Init/Core.olean");
    assert!(slean_olean::recorded::get(core.to_str().unwrap()).is_none());
    // SAFETY: reads Lean objects through the externs.
    unsafe {
        let md = read_module(&parts(&core));
        assert!(slean_olean::recorded::root_hashes(md as usize).is_none());
    }
}

/// spec 017 FR2: the constant maps of an import have Lean's layout.
#[test]
fn constant_maps_have_leans_layout() {
    init();
    let search = SearchPath::new(vec![lib_lean()]);
    let roots = [mod_name("Init")];
    let closure = open_closure(&search, &roots).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped.
    let maps = unsafe {
        let data: Vec<*mut lean_object> = closure
            .iter()
            .map(|m| read_module(&parts(&m.path)))
            .collect();
        build_maps(&data, &[], None).unwrap()
    };
    let got: Vec<Vec<String>> = maps
        .constants_to_list()
        .iter()
        .map(|&(k, _)| unsafe { components(k) })
        .collect();
    // The order `slean export` reproduces.
    let env = slean_olean::export::load(&search, &roots).unwrap();
    let t = &env.store;
    let expected: Vec<Vec<String>> = env
        .order
        .iter()
        .map(|&n| {
            let mut v = Vec::new();
            let mut n = n;
            loop {
                match t.name_view(n) {
                    NameView::Anonymous => break,
                    NameView::Str(p, s) => {
                        v.push(t.str(s).to_string());
                        n = p;
                    }
                    NameView::Num(p, k) => {
                        v.push(k.to_string());
                        n = p;
                    }
                }
            }
            v.reverse();
            v
        })
        .collect();
    assert!(expected.len() > 50_000);
    assert_eq!(got.len(), expected.len());
    let first = got.iter().zip(&expected).position(|(a, b)| a != b);
    assert_eq!(first, None, "orders differ at {first:?}");
    // As Lean objects: `Raw` (size, buckets), buckets of `AssocList`s whose fold gives the same
    // order.
    unsafe {
        let m = maps.to_lean(false);
        let raw = m.private;
        assert_eq!(lean_unbox(lean_ctor_get(raw, 0)), expected.len());
        let buckets = lean_ctor_get(raw, 1);
        let mut fold = Vec::new();
        for i in 0..lean_array_size(buckets) {
            let mut l = lean_array_get_core(buckets, i);
            while !lean_is_scalar(l) {
                assert_eq!(lean_ptr_tag(l), 1);
                fold.push(components(lean_ctor_get(l, 0)));
                l = lean_ctor_get(l, 2);
            }
        }
        fold.reverse();
        assert_eq!(fold, expected);
        assert!(lean_array_size(buckets).is_power_of_two());
        lean_dec(m.private);
        lean_dec(m.const2mod);
        lean_dec(m.public);
    }
}

/// spec 017 FR8: the maps never read the constants of persistent module data. Constants that
/// point into unreadable memory (`PROT_NONE`) build the maps without a fault, each name mapped
/// to its pointer.
#[test]
fn constant_maps_never_read_persistent_constants() {
    init();
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Init.Prelude")]).unwrap();
    // SAFETY: the names come from a region just read, which stays mapped; nothing reads the
    // unreadable pages, which is what the test checks (a read faults).
    unsafe {
        let prelude = read_module(&parts(&closure.last().unwrap().path));
        let names = lean_ctor_get(prelude, 1);
        let n = lean_array_size(names);
        let guard = libc::mmap(
            std::ptr::null_mut(),
            (8 * n).next_multiple_of(4096),
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
        assert_ne!(guard, libc::MAP_FAILED);
        let consts = lean_alloc_array(n, n);
        for i in 0..n {
            *lean_array_cptr(consts).add(i) = (guard as *mut u8).add(8 * i) as *mut lean_object;
        }
        let empty = || lean_alloc_array(0, 0);
        // A persistent `ModuleData` (reference count 0, as `Runtime.markPersistent` leaves an
        // in-memory one, and as every object of a compacted region is).
        let md = lean_alloc_ctor(0, 5, 1);
        lean_ctor_set(md, 0, empty());
        lean_ctor_set(md, 1, names);
        lean_ctor_set(md, 2, consts);
        lean_ctor_set(md, 3, empty());
        lean_ctor_set(md, 4, empty());
        lean_ctor_set_uint8(md, 8 * 5, 0);
        (*md).m_rc = 0;
        let maps = build_maps(&[md], &[], None).unwrap();
        // As a leaked environment's maps: persistent, so nothing ever releases them.
        let m = maps.to_lean(true);
        assert_eq!(lean_unbox(lean_ctor_get(m.private, 0)), n);
        let buckets = lean_ctor_get(m.private, 1);
        let mut seen = 0usize;
        for b in 0..lean_array_size(buckets) {
            let mut l = lean_array_get_core(buckets, b);
            while !lean_is_scalar(l) {
                let v = lean_ctor_get(l, 1) as usize;
                assert!(v >= guard as usize && v < guard as usize + 8 * n);
                seen += 1;
                l = lean_ctor_get(l, 2);
            }
        }
        assert_eq!(seen, n);
    }
}

/// spec 017 FR8: module data that is not persistent (a module built in memory) keeps its
/// constants counted: the private map takes one reference on each and drops it with the map.
#[test]
fn constant_maps_count_the_constants_of_counted_module_data() {
    init();
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Init.Prelude")]).unwrap();
    // SAFETY: the names come from a region just read, which stays mapped; the rest is built here.
    unsafe {
        let prelude = read_module(&parts(&closure.last().unwrap().path));
        let names = lean_ctor_get(prelude, 1);
        let n = lean_array_size(names);
        assert!(n > 1000);
        let consts = lean_alloc_array(n, n);
        for i in 0..n {
            let c = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(c, 0, lean_box(i));
            *lean_array_cptr(consts).add(i) = c;
        }
        let empty = || lean_alloc_array(0, 0);
        lean_inc(names);
        // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule.
        let md = lean_alloc_ctor(0, 5, 1);
        lean_ctor_set(md, 0, empty());
        lean_ctor_set(md, 1, names);
        lean_ctor_set(md, 2, consts);
        lean_ctor_set(md, 3, empty());
        lean_ctor_set(md, 4, empty());
        lean_ctor_set_uint8(md, 8 * 5, 0);
        assert!(!lean_is_persistent(md));
        let rc = |i: usize| (*lean_array_get_core(consts, i)).m_rc;
        let maps = build_maps(&[md], &[], None).unwrap();
        let m = maps.to_lean(false);
        assert!(
            (0..n).all(|i| rc(i) == 2),
            "the map holds a reference on each constant"
        );
        lean_dec(m.private);
        lean_dec(m.const2mod);
        lean_dec(m.public);
        assert!((0..n).all(|i| rc(i) == 1), "and drops it with the map");
        lean_dec(md);
    }
}

/// An importing `module` also builds the public map from the exported parts, where theorems
/// are axioms: duplicates there go through `subsumesInfo`'s axiom case and `isPropCheap`,
/// whose `Prop` is `Sort zero` with `Level.zero` a boxed scalar (this crashed before).
/// spec 017 FR2: an importing module's public map is Lean's.
#[test]
fn public_map_of_an_importing_module() {
    init();
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Init")]).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped.
    unsafe {
        let parts: Vec<Vec<*mut lean_object>> = closure
            .iter()
            .map(|m| read_parts(&parts(&m.path)))
            .collect();
        let private: Vec<*mut lean_object> = parts.iter().map(|p| *p.last().unwrap()).collect();
        let public: Vec<*mut lean_object> = parts.iter().map(|p| p[0]).collect();
        let maps = build_maps(&private, &[], Some(&public)).unwrap();
        let m = maps.to_lean(false);
        let (npriv, npub) = (
            lean_unbox(lean_ctor_get(m.private, 0)),
            lean_unbox(lean_ctor_get(m.public, 0)),
        );
        assert!(
            npub > 10_000 && npub <= npriv,
            "public {npub}, private {npriv}"
        );
        lean_dec(m.private);
        lean_dec(m.const2mod);
        lean_dec(m.public);
    }
}

/// spec 017 FR2: a constant two modules define differently fails the import with that constant
/// and the index of the module importing it second, the arguments of Lean's
/// `throwAlreadyImported` (`finalizeImport`, Lean/Environment.lean), both from `build_maps` and
/// from the checked extern Rust callers use (`Except.error (modIdx, constName)`); a clean import
/// is `Except.ok` with the maps.
#[test]
fn a_constant_defined_twice_names_the_module_importing_it_second() {
    use slean_olean_abi::import::slean_import_const_maps_checked;
    init();
    let prelude = lib_lean().join("Init/Prelude.olean");
    // SAFETY: the module's objects come from the region just read, which stays mapped; the
    // arrays and the second module are new objects of the layouts `build_maps` reads.
    unsafe {
        let md = read_module(&parts(&prelude));
        let one = |o: *mut lean_object| {
            lean_inc(o);
            let a = lean_alloc_array(1, 1);
            *lean_array_cptr(a) = o;
            a
        };
        // `ModuleData`: imports, constNames, constants, extraConstNames, entries; isModule. A
        // second module defining Prelude's first constant as its second one.
        let names = lean_ctor_get(md, 1);
        let consts = lean_ctor_get(md, 2);
        let dup = lean_array_get_core(names, 0);
        let other = lean_alloc_ctor(0, 5, 1);
        for i in [0, 3, 4] {
            let f = lean_ctor_get(md, i);
            lean_inc(f);
            lean_ctor_set(other, i, f);
        }
        lean_ctor_set(other, 1, one(dup));
        lean_ctor_set(other, 2, one(lean_array_get_core(consts, 1)));
        let off = (5 * std::mem::size_of::<*mut lean_object>()) as u32;
        lean_ctor_set_uint8(other, off, lean_ctor_get_uint8(md, off));
        match build_maps(&[md, other], &[], None) {
            Err(e) => {
                assert_eq!(e.module_index, 1);
                assert_eq!(components(e.constant), components(dup));
            }
            Ok(_) => panic!("the duplicate was imported"),
        }
        let data = lean_alloc_array(2, 2);
        lean_inc(md);
        *lean_array_cptr(data) = md;
        *lean_array_cptr(data).add(1) = other;
        let empty = lean_alloc_array(0, 0);
        let r = slean_import_const_maps_checked(data, empty, empty, 0);
        assert_eq!(lean_ptr_tag(r), 0, "Except.error");
        let pair = lean_ctor_get(r, 0);
        assert_eq!(lean_unbox(lean_ctor_get(pair, 0)), 1);
        assert_eq!(components(lean_ctor_get(pair, 1)), components(dup));
        lean_dec(r);
        let clean = one(md);
        let r = slean_import_const_maps_checked(clean, empty, empty, 0);
        assert_eq!(lean_ptr_tag(r), 1, "Except.ok");
        lean_dec(r);
        lean_dec(clean);
        lean_dec(data);
        lean_dec(empty);
    }
}
