//! Heap images on slean-rt's own runtime, against the reference toolchain's .olean files: an
//! object graph referencing an imported region round-trips through an image (mapped at its base
//! address, and relocated when that address is taken), fingerprints are checked, and the import
//! cache externs hit only on an identical key.

use slean_image::verify;
use slean_image::{
    load_image, note_native_library, save_image, slean_import_image_load,
    slean_import_image_native_inits, slean_import_image_save,
};
use slean_olean_abi::externs::{dep_regions, lean_compacted_region_read};
use slean_rt::lean::*;
use slean_term::hash::{ANONYMOUS_NAME_HASH, lean_string_hash, name_str_hash};
use std::ffi::{CStr, c_void};
use std::path::{Path, PathBuf};
use std::sync::Once;

// Lean's `Init` exports that slean-rt's runtime refers to (the tests link no compiled Lean code).

/// `IO.userError s`.
///
/// # Safety
/// `s` must be an owned Lean string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let e = lean_alloc_ctor(18, 1, 0);
        lean_ctor_set(e, 0, s);
        e
    }
}

/// `IO.eprintln s`.
///
/// # Safety
/// `s` must be an owned Lean string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_io_eprintln(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        eprintln!("{}", str_of(s));
        lean_dec(s);
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// `IO.FS.Stream.ofHandle h` (the handle itself here).
///
/// # Safety
/// `h` must be an owned Lean object.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_stream_of_handle(h: *mut lean_object) -> *mut lean_object {
    h
}

fn init() {
    static INIT: Once = Once::new();
    // SAFETY: initializes slean-rt once for the test process; the configuration home (so slean's
    // key) is set before any test thread reads the environment (every test calls `init` first).
    INIT.call_once(|| unsafe {
        let config =
            std::env::temp_dir().join(format!("slean-image-config-{}", std::process::id()));
        std::env::set_var("XDG_CONFIG_HOME", &config);
        lean_initialize_runtime_module()
    });
}

/// A Lean toolchain's `lib/lean`: `LEAN_SYSROOT`, else `lean --print-prefix`, else the Lean build
/// of this workspace (`target/lean4`, a Lean checkout and build).
fn lib_lean() -> PathBuf {
    if let Some(p) = std::env::var_os("LEAN_SYSROOT") {
        return PathBuf::from(p).join("lib").join("lean");
    }
    if let Ok(out) = std::process::Command::new("lean")
        .arg("--print-prefix")
        .output()
        && out.status.success()
    {
        return PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
            .join("lib")
            .join("lean");
    }
    let built = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/lean4/build/release/stage1/lib/lean");
    assert!(
        built.join("Init").join("Prelude.olean").exists(),
        "Lean toolchain not found: set LEAN_SYSROOT, or put `lean` on PATH (`elan toolchain install leanprover/lean4:v4.36.0`)"
    );
    built
}

unsafe fn str_of(s: *mut lean_object) -> String {
    unsafe {
        CStr::from_ptr(lean_string_cstr(s) as *const std::ffi::c_char)
            .to_string_lossy()
            .into_owned()
    }
}

unsafe fn mk_name(dotted: &str) -> *mut lean_object {
    unsafe {
        let mut n = lean_box(0);
        let mut h = ANONYMOUS_NAME_HASH;
        for part in dotted.split('.') {
            h = name_str_hash(h, lean_string_hash(part));
            let o = lean_alloc_ctor(1, 2, 8);
            lean_ctor_set(o, 0, n);
            lean_ctor_set(o, 1, mk_string(part));
            lean_ctor_set_uint64(o, 16, h);
            n = o;
        }
        n
    }
}

/// An array of owned items.
unsafe fn mk_array(items: Vec<*mut lean_object>) -> *mut lean_object {
    unsafe {
        let a = lean_alloc_array(items.len(), items.len());
        for (i, x) in items.into_iter().enumerate() {
            *lean_array_cptr(a).add(i) = x;
        }
        a
    }
}

unsafe fn io_value(r: *mut lean_object) -> *mut lean_object {
    unsafe {
        if !lean_io_result_is_ok(r) {
            let e = lean_ctor_get(r, 0);
            panic!("IO error: {}", str_of(lean_ctor_get(e, 0)));
        }
        let v = lean_io_result_get_value(r);
        lean_inc(v);
        lean_dec(r);
        v
    }
}

/// `Init.Prelude`'s region (a single part), read as `importModules` does.
unsafe fn read_prelude() -> *mut lean_object {
    unsafe {
        let f = lib_lean().join("Init").join("Prelude.olean");
        let name = mk_string(f.to_str().unwrap());
        let deps = mk_array(vec![]);
        let pair = io_value(lean_compacted_region_read(name, deps));
        lean_dec(name);
        lean_dec(deps);
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        region
    }
}

/// A closure's code: exported under a Lean C name, as spec 003 FR14 requires of an image's closures.
///
/// # Safety
/// `x` and `y` are owned `Nat`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_slean_image_test_add(
    x: *mut lean_object,
    y: *mut lean_object,
) -> *mut lean_object {
    unsafe { lean_nat_add(x, y) }
}

/// A graph with one object of every kind an environment holds, and a pointer into `region`.
unsafe fn sample_graph(region: *mut lean_object) -> *mut lean_object {
    unsafe {
        let module_root = lean_ctor_get(region, 1);
        let big = lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        let nats = mk_array(vec![lean_box(7), big]);
        let rf = lean_st_mk_ref(mk_string("in a ref"));
        let clo = lean_alloc_closure(l_slean_image_test_add as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, lean_box(40));
        let th = lean_thunk_pure(mk_string("thunk value"));
        let o = lean_alloc_ctor(3, 6, 8);
        lean_ctor_set(o, 0, module_root);
        lean_ctor_set(o, 1, mk_string("fresh string"));
        lean_ctor_set(o, 2, nats);
        lean_ctor_set(o, 3, rf);
        lean_ctor_set(o, 4, clo);
        lean_ctor_set(o, 5, th);
        lean_ctor_set_uint64(o, 6 * 8, 0xfeed_beef);
        o
    }
}

/// Checks that `img` (from an image) has the contents of `orig`'s sample graph.
unsafe fn check_graph(img: *mut lean_object, orig: *mut lean_object) {
    unsafe {
        assert_ne!(img, orig);
        assert_eq!(lean_ptr_tag(img), 3);
        assert!(!lean_has_rc(img), "image objects are persistent");
        // the dependency region's object is referenced, not copied
        assert_eq!(lean_ctor_get(img, 0), lean_ctor_get(orig, 0));
        assert_eq!(str_of(lean_ctor_get(img, 1)), "fresh string");
        let nats = lean_ctor_get(img, 2);
        assert_eq!(lean_array_get_core(nats, 0), lean_box(7));
        let big = lean_array_get_core(nats, 1);
        assert!(lean_nat_eq(
            big,
            lean_array_get_core(lean_ctor_get(orig, 2), 1)
        ));
        let rf = lean_ctor_get(img, 3);
        assert_eq!(lean_ptr_tag(rf), LeanRef);
        assert_eq!(str_of((*lean_to_ref(rf)).m_value), "in a ref");
        let clo = lean_ctor_get(img, 4);
        assert_eq!(lean_closure_fun(clo), l_slean_image_test_add as *mut c_void);
        assert_eq!(lean_closure_get(clo, 0), lean_box(40));
        lean_inc(clo);
        let r = lean_apply_1(clo, lean_box(2));
        assert_eq!(r, lean_box(42));
        assert_eq!(str_of(lean_thunk_get(lean_ctor_get(img, 5))), "thunk value");
        assert_eq!(lean_ctor_get_uint64(img, 6 * 8), 0xfeed_beef);
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-image-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// spec 011 FR6: images map back the saved graph exactly, or refuse to save.
#[test]
fn graph_round_trips_mapped_and_relocated() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let orig = sample_graph(lean_array_get_core(regions, 0));
        let dir = temp_dir("roundtrip");
        let path = dir.join("g.img");
        save_image(&path, "fp-1", orig, None, dep_regions(regions)).unwrap();

        let img = load_image(&path, "fp-1", dep_regions(regions)).expect("image loads");
        check_graph(img, orig);

        // the base address is now taken by the first load: the second one relocates
        let img2 = slean_image::load_image_why(&path, "fp-1", dep_regions(regions))
            .map(|(root, _)| root)
            .expect("relocated image loads");
        assert_ne!(img2, img);
        check_graph(img2, orig);

        assert!(load_image(&path, "fp-2", dep_regions(regions)).is_none());
        assert!(load_image(&dir.join("missing.img"), "fp-1", dep_regions(regions)).is_none());
        std::fs::write(dir.join("torn.img"), b"olean").unwrap();
        assert!(load_image(&dir.join("torn.img"), "fp-1", dep_regions(regions)).is_none());

        // A dependency region away from its base address (a second copy of Init.Prelude: the
        // first holds the base): the image's pointers into it follow it, through the image's
        // relocation table, both when the image maps at its base and when it is relocated too.
        let moved = read_prelude();
        let mregions = mk_array(vec![moved]);
        let deps = dep_regions(mregions);
        assert_ne!(
            deps[0].begin, deps[0].base_addr,
            "the second copy is relocated"
        );
        let morig = sample_graph(lean_array_get_core(mregions, 0));
        let mpath = dir.join("moved.img");
        save_image(&mpath, "fp-m", morig, None, dep_regions(mregions)).unwrap();
        for _ in 0..2 {
            let mimg = load_image(&mpath, "fp-m", dep_regions(mregions)).expect("image loads");
            check_graph(mimg, morig);
        }
        lean_dec(morig);
        lean_dec(orig);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 011 FR6: images map back the saved graph exactly, or refuse to save.
#[test]
fn external_objects_cannot_be_saved() {
    init();
    unsafe {
        unsafe extern "C-unwind" fn fin(_: *mut c_void) {}
        unsafe extern "C-unwind" fn each(_: *mut c_void, _: b_lean_obj_arg) {}
        let cls = lean_register_external_class(Some(fin), Some(each));
        let ext = lean_alloc_external(cls, std::ptr::null_mut());
        let dir = temp_dir("external");
        let path = dir.join("e.img");
        assert!(save_image(&path, "fp", ext, None, vec![]).is_err());
        assert!(!path.exists());
        lean_dec(ext);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 011 FR1, FR5: hits only for identical keys (a rewritten region file misses), and a damaged image's reject line names its reason.
#[test]
fn import_cache_hits_only_identical_keys() {
    init();
    unsafe {
        // A cache home of the test's own; `dir` is its image cache.
        let home = temp_dir("cache");
        let dir = slean_config::cache_dir_in(&home, "images");
        std::fs::create_dir_all(&dir).unwrap();
        // SAFETY: the only test of this binary that reads these variables.
        std::env::set_var("XDG_CACHE_HOME", &home);
        // spec 011 FR15: saved by this process, so that the image is there once the save returns
        std::env::set_var("SLEAN_DEBUG", "image-sync");
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let imports = mk_array(vec![mk_name("Init.Prelude")]);
        let names = mk_array(vec![mk_name("Init.Prelude")]);
        let opts = lean_box(0);
        let env = sample_graph(lean_array_get_core(regions, 0));
        // the module's flags (spec 011 FR31): a plain import of a non-`module`, its data imported
        let mflags = lean_alloc_sarray(1, 1, 1);
        *lean_sarray_cptr(mflags) = 0b1000;

        let miss = io_value(slean_import_image_load(
            imports, opts, 0, 3, names, mflags, regions,
        ));
        assert!(lean_is_scalar(miss), "nothing cached yet");
        // the first miss only leaves a marker, the second one saves
        // each save stands for a fresh process (spec 011 FR9 saves only a first import)
        slean_image::forget_imports();
        let saved = io_value(slean_import_image_save(
            imports, opts, 0, 3, names, mflags, regions, env,
        ));
        assert_eq!(saved, lean_box(0));
        let miss = io_value(slean_import_image_load(
            imports, opts, 0, 3, names, mflags, regions,
        ));
        assert!(lean_is_scalar(miss));
        // each save stands for a fresh process (spec 011 FR9 saves only a first import)
        slean_image::forget_imports();
        let saved = io_value(slean_import_image_save(
            imports, opts, 0, 3, names, mflags, regions, env,
        ));
        assert_eq!(saved, lean_box(1));
        let mut files: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap())
            .filter(|e| e.file_type().unwrap().is_file())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        files.sort();
        // the image, its verification marker (spec 011 FR11) and the record of the files its key
        // covers (spec 011 FR18)
        assert_eq!(files.len(), 3, "{files:?}");
        assert!(files[1].ends_with(".img"), "{files:?}");
        assert_eq!(files[0], files[1].replace(".img", ".files"));
        assert_eq!(files[2], files[1].replace(".img", ".ok"));
        // spec 011 FR29: and its base record: one module, its name's and its region's elements
        let key = files[1].trim_end_matches(".img");
        let base = slean_image::bases::read(&slean_image::bases::path(&dir, key))
            .expect("the image's base record");
        assert_eq!((base.modules, base.elems.len()), (1, 2), "{base:?}");
        let same = slean_image::bases::find_best_subset_base(&dir, &base).expect("its own base");
        assert_eq!((same.key.as_str(), same.modules), (key, 1));

        let hit = io_value(slean_import_image_load(
            imports, opts, 0, 3, names, mflags, regions,
        ));
        assert_eq!(lean_obj_tag(hit), 1);
        check_graph(lean_ctor_get(hit, 0), env);

        // any part of the key differing misses
        let other = io_value(slean_import_image_load(
            imports, opts, 1, 3, names, mflags, regions,
        ));
        assert!(lean_is_scalar(other));
        let other = io_value(slean_import_image_load(
            imports, opts, 0, 2, names, mflags, regions,
        ));
        assert!(lean_is_scalar(other));
        let names2 = mk_array(vec![mk_name("Init.Core")]);
        let other = io_value(slean_import_image_load(
            imports, opts, 0, 3, names2, mflags, regions,
        ));
        assert!(lean_is_scalar(other));

        // `always` saves on the first miss
        std::env::set_var("SLEAN_IMAGES", "always");
        // even into an image directory that does not exist yet
        let fresh = home.join("fresh");
        std::env::set_var("XDG_CACHE_HOME", &fresh);
        slean_image::forget_imports();
        let saved = io_value(slean_import_image_save(
            imports, opts, 4, 3, names, mflags, regions, env,
        ));
        assert_eq!(saved, lean_box(1), "saved into a new directory");
        std::env::set_var("XDG_CACHE_HOME", &home);
        // each save stands for a fresh process (spec 011 FR9 saves only a first import)
        slean_image::forget_imports();
        let saved = io_value(slean_import_image_save(
            imports, opts, 5, 3, names, mflags, regions, env,
        ));
        assert_eq!(saved, lean_box(1));
        let hit = io_value(slean_import_image_load(
            imports, opts, 5, 3, names, mflags, regions,
        ));
        assert_eq!(lean_obj_tag(hit), 1);

        // spec 011 FR13: an environment that cannot be an image (here an external object) leaves
        // its key unsaveable, and the next save of that key does not compact it again
        let log = dir.join("unsaveable.log");
        std::env::set_var("SLEAN_LOG", format!("image={}", log.display()));
        unsafe extern "C-unwind" fn fin(_: *mut c_void) {}
        unsafe extern "C-unwind" fn each(_: *mut c_void, _: b_lean_obj_arg) {}
        let cls = lean_register_external_class(Some(fin), Some(each));
        let bad = mk_array(vec![lean_alloc_external(cls, std::ptr::null_mut())]);
        for _ in 0..2 {
            slean_image::forget_imports();
            let saved = io_value(slean_import_image_save(
                imports, opts, 6, 3, names, mflags, regions, bad,
            ));
            assert_eq!(saved, lean_box(0));
        }
        let events = std::fs::read_to_string(&log).unwrap();
        let kinds: Vec<&str> = events.lines().filter_map(|l| l.split(' ').next()).collect();
        assert_eq!(kinds, ["save-failed", "unsaveable"], "{events}");
        // the failed save says why (spec 011 FR18: `save-failed <key> <pid> <why>`)
        let failed = events.lines().next().unwrap();
        assert!(
            failed.split(' ').count() > 3 && failed.contains("external"),
            "{failed}"
        );
        assert!(std::fs::read_dir(&dir).unwrap().any(|e| {
            e.unwrap()
                .path()
                .extension()
                .is_some_and(|x| x == "unsaveable")
        }));
        lean_dec(bad);
        std::env::remove_var("SLEAN_LOG");

        std::env::set_var("SLEAN_IMAGES", "0");
        let off = io_value(slean_import_image_load(
            imports, opts, 0, 3, names, mflags, regions,
        ));
        assert!(lean_is_scalar(off));

        // spec 011 FR18: a region file whose change time moved with its bytes unchanged (a hard
        // link made to it) still matches, and spec 011 FR1: one rewritten in place with other bytes
        // and its size and modification time restored (what an archive extractor does) does not.
        std::env::set_var("SLEAN_IMAGES", "always");
        let copy = dir.join("Prelude.olean");
        let src = lib_lean().join("Init").join("Prelude.olean");
        std::fs::copy(&src, &copy).unwrap();
        let cname = mk_string(copy.to_str().unwrap());
        let cdeps = mk_array(vec![]);
        let pair = io_value(lean_compacted_region_read(cname, cdeps));
        let cregion = lean_ctor_get(pair, 1);
        lean_inc(cregion);
        let cregions = mk_array(vec![cregion]);
        let cenv = sample_graph(cregion);
        // each save stands for a fresh process (spec 011 FR9 saves only a first import)
        slean_image::forget_imports();
        let saved = io_value(slean_import_image_save(
            imports, opts, 7, 3, names, mflags, cregions, cenv,
        ));
        assert_eq!(saved, lean_box(1));
        let hit = io_value(slean_import_image_load(
            imports, opts, 7, 3, names, mflags, cregions,
        ));
        assert_eq!(lean_obj_tag(hit), 1);
        use std::os::unix::fs::MetadataExt;
        let ctime = |m: &std::fs::Metadata| (m.ctime(), m.ctime_nsec());
        // the record of the image just saved: the newest one
        let record = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "files"))
            .max_by_key(|p| std::fs::metadata(p).unwrap().modified().unwrap())
            .unwrap();
        // A process reading the region again after a hard link was made to its file (on a
        // machine whose toolchains are hard-linked copies) maps it with another change time, and
        // still hits: its bytes are hashed once, and the record takes the new change time.
        let before = std::fs::metadata(&copy).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::hard_link(&copy, dir.join("Prelude-link.olean")).unwrap();
        let linked = std::fs::metadata(&copy).unwrap();
        assert_ne!(
            ctime(&linked),
            ctime(&before),
            "a hard link moves the change time"
        );
        let read_again = || {
            let pair = io_value(lean_compacted_region_read(cname, cdeps));
            let r = lean_ctor_get(pair, 1);
            lean_inc(r);
            mk_array(vec![r])
        };
        let record_before = std::fs::read(&record).unwrap();
        let hit = io_value(slean_import_image_load(
            imports,
            opts,
            7,
            3,
            names,
            mflags,
            read_again(),
        ));
        assert_eq!(lean_obj_tag(hit), 1, "a hard-linked region file still hits");
        assert_ne!(
            std::fs::read(&record).unwrap(),
            record_before,
            "the record took the new change time"
        );
        // rewritten in place with other bytes: same inode, size and (restored) modification time
        let before = std::fs::metadata(&copy).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        let mut bytes = std::fs::read(&src).unwrap();
        // one character of a name's string: another region of the same size, which still reads
        let at = bytes
            .windows(15)
            .position(|w| w == b"noConfusionType")
            .unwrap();
        bytes[at] = b'm';
        std::fs::write(&copy, &bytes).unwrap();
        let f = std::fs::File::options().append(true).open(&copy).unwrap();
        f.set_modified(before.modified().unwrap()).unwrap();
        let after = std::fs::metadata(&copy).unwrap();
        assert_eq!(
            (after.ino(), after.len(), after.modified().unwrap()),
            (before.ino(), before.len(), before.modified().unwrap())
        );
        assert_ne!(ctime(&after), ctime(&before));
        // the region as mapped before still has its recorded identity (its bytes are unchanged
        // in memory), so the image still matches it in this process
        let still = io_value(slean_import_image_load(
            imports, opts, 7, 3, names, mflags, cregions,
        ));
        assert_eq!(lean_obj_tag(still), 1);
        // a process reading the rewritten file maps other bytes, and misses
        let pair2 = io_value(lean_compacted_region_read(cname, cdeps));
        let cregion2 = lean_ctor_get(pair2, 1);
        lean_inc(cregion2);
        let _cregions2 = mk_array(vec![cregion2]);
        let miss = io_value(slean_import_image_load(
            imports,
            opts,
            7,
            3,
            names,
            mflags,
            read_again(),
        ));
        assert!(
            lean_is_scalar(miss),
            "a region file rewritten in place must miss"
        );
        // spec 011 FR27: the rewritten file's bytes name another key, which misses; the image of the
        // old bytes stays under its own key (it is never looked up for these bytes), and the new
        // key saves and hits
        assert!(record.exists(), "the old bytes' image keeps its own key");
        let fresh = read_again();
        let fresh_env = sample_graph(lean_array_get_core(fresh, 0));
        slean_image::forget_imports();
        let saved = io_value(slean_import_image_save(
            imports, opts, 7, 3, names, mflags, fresh, fresh_env,
        ));
        assert_eq!(saved, lean_box(1), "the new bytes' key saves");
        let hit = io_value(slean_import_image_load(
            imports, opts, 7, 3, names, mflags, fresh,
        ));
        assert_eq!(lean_obj_tag(hit), 1);
        check_graph(lean_ctor_get(hit, 0), fresh_env);

        // a damaged image is rejected, and the log line says why
        let log = dir.join("events.log");
        std::env::set_var("SLEAN_LOG", format!("image={}", log.display()));
        for e in std::fs::read_dir(&dir).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|x| x == "img") {
                std::fs::write(&p, b"not an image").unwrap();
            }
        }
        let miss = io_value(slean_import_image_load(
            imports, opts, 0, 3, names, mflags, regions,
        ));
        assert!(lean_is_scalar(miss), "a damaged image must not load");
        let events = std::fs::read_to_string(&log).unwrap();
        let reject = events
            .lines()
            .find(|l| l.starts_with("reject "))
            .expect("a reject line");
        assert!(
            reject
                .splitn(4, ' ')
                .nth(3)
                .is_some_and(|why| !why.is_empty()),
            "the reject line names its reason: {reject}"
        );
        std::env::remove_var("SLEAN_LOG");

        std::env::remove_var("SLEAN_IMAGES");
        std::env::remove_var("XDG_CACHE_HOME");
        std::fs::remove_dir_all(&home).unwrap();
    }
}

static EVALS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A thunk's code: counts its evaluations and returns its fixed argument plus 1.
/// A thunk's code (exported, as [`l_slean_image_test_add`]).
///
/// # Safety
/// `x` is an owned object.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_slean_image_test_counted(
    x: *mut lean_object,
    _unit: *mut lean_object,
) -> *mut lean_object {
    EVALS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    unsafe { lean_nat_add(x, lean_box(1)) }
}

/// spec 011 FR6: images map back the saved graph exactly, or refuse to save.
#[test]
fn unevaluated_thunks_stay_unevaluated() {
    init();
    unsafe {
        let clo = lean_alloc_closure(l_slean_image_test_counted as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, lean_box(41));
        let th = lean_mk_thunk(clo);
        // two references to the same thunk, and a second, equal thunk: one evaluation each
        let clo2 = lean_alloc_closure(l_slean_image_test_counted as *mut c_void, 2, 1);
        lean_closure_set(clo2, 0, lean_box(41));
        let th2 = lean_mk_thunk(clo2);
        lean_inc(th);
        let root = mk_array(vec![th, th, th2]);
        let dir = temp_dir("lazy");
        let path = dir.join("t.img");
        save_image(&path, "fp", root, None, vec![]).unwrap();
        assert_eq!(
            EVALS.load(std::sync::atomic::Ordering::SeqCst),
            0,
            "saving forced a thunk"
        );
        let img = load_image(&path, "fp", vec![]).expect("image loads");
        let (a, b, c) = (
            lean_array_get_core(img, 0),
            lean_array_get_core(img, 1),
            lean_array_get_core(img, 2),
        );
        assert_eq!(a, b, "sharing is kept");
        assert_ne!(a, c, "distinct thunks are not merged");
        assert!(
            (*lean_to_thunk(a))
                .m_value
                .load(std::sync::atomic::Ordering::Acquire)
                .is_null()
        );
        assert_eq!(lean_thunk_get(a), lean_box(42));
        assert_eq!(lean_thunk_get(b), lean_box(42));
        assert_eq!(EVALS.load(std::sync::atomic::Ordering::SeqCst), 1);
        assert_eq!(lean_thunk_get(c), lean_box(42));
        assert_eq!(EVALS.load(std::sync::atomic::Ordering::SeqCst), 2);
        // the original graph was not touched
        assert!(
            (*lean_to_thunk(th))
                .m_value
                .load(std::sync::atomic::Ordering::Acquire)
                .is_null()
        );
        lean_dec(root);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 011 FR6: images map back the saved graph exactly, or refuse to save.
#[test]
fn census_counts_without_forcing() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let g = sample_graph(lean_array_get_core(regions, 0));
        let c = slean_image::census(g, &dep_regions(regions));
        assert_eq!(
            (
                c.dep_refs,
                c.refs,
                c.closures,
                c.thunks,
                c.unevaluated_thunks
            ),
            (1, 1, 1, 1, 0)
        );
        // an unevaluated thunk stays unevaluated
        let clo = lean_alloc_closure(l_slean_image_test_add as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, lean_box(1));
        let pap = lean_alloc_closure(l_slean_image_test_add as *mut c_void, 2, 2);
        lean_closure_set(pap, 0, lean_box(1));
        lean_closure_set(pap, 1, lean_box(2));
        lean_dec(clo);
        let th = lean_mk_thunk(pap);
        let c = slean_image::census(th, &[]);
        assert_eq!((c.thunks, c.unevaluated_thunks, c.closures), (1, 1, 1));
        assert!(
            (*lean_to_thunk(th))
                .m_value
                .load(std::sync::atomic::Ordering::Acquire)
                .is_null()
        );
        lean_dec(th);
        lean_dec(g);
    }
}

/// spec 011 FR7: the least recently used images are evicted first.
#[test]
fn eviction_removes_least_recently_used_images() {
    let dir = temp_dir("evict");
    let t0 = std::time::SystemTime::now();
    for (i, name) in ["a.img", "b.img", "c.img", "d.seen"].iter().enumerate() {
        let p = dir.join(name);
        std::fs::write(&p, vec![0u8; 100]).unwrap();
        let f = std::fs::File::options().append(true).open(&p).unwrap();
        f.set_modified(t0 - std::time::Duration::from_secs(100 - i as u64))
            .unwrap();
    }
    // `a` is the oldest but kept; `b` goes, then the total fits (`b`, never loaded, marks its key:
    // spec 011 FR20)
    slean_image::evict(&dir, 200, &dir.join("a.img"));
    let mut left: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    left.sort();
    assert_eq!(left, ["a.img", "b.evicted", "c.img", "d.seen"]);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 011 FR2: keys ignore the dynamic loader's library order.
#[test]
fn import_keys_ignore_library_order() {
    // the dynamic loader's order varies between runs (libm and libgcc_s swap): two processes
    // with the same libraries must compute the same key
    let ids = |v: &[&str]| slean_image::sorted_lib_ids(v.iter().map(|s| s.to_string()));
    let a = ids(&[
        "",
        "/lib64/libstdc++.so.6",
        "/lib64/libc.so.6",
        "/tc/lib/libgcc_s.so.1",
        "/lib64/libm.so.6",
    ]);
    let b = ids(&[
        "",
        "/lib64/libstdc++.so.6",
        "/lib64/libc.so.6",
        "/lib64/libm.so.6",
        "/tc/lib/libgcc_s.so.1",
    ]);
    assert_eq!(a, b);
    let (mut da, mut db) = (slean_image::Digest::new(), slean_image::Digest::new());
    da.binary(&a);
    db.binary(&b);
    assert_eq!(da.finish(), db.finish());
}

/// spec 011 FR3: a save is filed under its lookup's key.
#[test]
fn import_save_reuses_the_libraries_of_its_load() {
    use slean_image::{Stage, key_libs, sorted_lib_ids};
    let current = || {
        sorted_lib_ids(
            slean_olean_abi::libs::loaded_libs()
                .into_iter()
                .map(|l| l.id),
        )
    };
    // the save of an import files the image under the libraries its load saw, whatever the
    // process loaded in between (the load recorded them)
    let load = key_libs("import key test: inputs A", Stage::Load);
    assert_eq!(load, current());
    assert_eq!(key_libs("import key test: inputs A", Stage::Save), load);
    // a save without a load (no image lookup happened) names the current libraries
    assert_eq!(
        key_libs("import key test: inputs B", Stage::Save),
        current()
    );
}

/// spec 011 FR4: a loaded native library makes a hit run every module's native initializer.
#[test]
fn native_libraries_make_hits_run_every_module_initializer() {
    init();
    unsafe {
        // what `Lean.loadDynlib` and plugins record (and loading an ahead-of-time library)
        note_native_library();
        assert_eq!(io_value(slean_import_image_native_inits()), lean_box(1));
    }
}

/// spec 011 FR1: an import key is BLAKE3 (its first 16 bytes) over everything written to it, in
/// order, however the pieces are buffered: the same key as one hasher write per field.
#[test]
fn digests_are_blake3_over_what_was_written() {
    let mut d = slean_image::Digest::new();
    let mut expected = Vec::new();
    for i in 0..200_000u64 {
        d.u64(i);
        expected.extend_from_slice(&i.to_le_bytes());
        if i % 7 == 0 {
            let s = format!("region/{i}.olean");
            d.bytes(s.as_bytes());
            expected.extend_from_slice(&(s.len() as u64).to_le_bytes());
            expected.extend_from_slice(s.as_bytes());
        }
    }
    let big = vec![42u8; 10_000];
    d.bytes(&big);
    expected.extend_from_slice(&(big.len() as u64).to_le_bytes());
    expected.extend_from_slice(&big);
    let hex = |b: &[u8]| -> String { b[..16].iter().map(|x| format!("{x:02x}")).collect() };
    let first = d.finish();
    assert_eq!(first, hex(blake3::hash(&expected).as_bytes()));
    // `finish` leaves the digest as it was: more writes extend it.
    d.u64(7);
    expected.extend_from_slice(&7u64.to_le_bytes());
    assert_eq!(d.finish(), hex(blake3::hash(&expected).as_bytes()));
}

/// spec 011 FR8: `SLEAN_IMAGES=load` reads images but writes neither images nor markers; `0`
/// disables both; otherwise imports write them.
#[test]
fn load_only_processes_write_no_images() {
    use std::ffi::OsStr;
    assert!(slean_image::saving(None));
    assert!(slean_image::saving(Some(OsStr::new("always"))));
    assert!(slean_image::saving(Some(OsStr::new("1"))));
    assert!(!slean_image::saving(Some(OsStr::new("load"))));
    assert!(!slean_image::saving(Some(OsStr::new("0"))));
}

/// File offset of an image's data section (its v3 header, then its size).
const DATA_OFFSET: usize = slean_olean_abi::reader::HEADER_SIZE + 8;

/// Rewrites the authenticated contents of the image at `path` with `f` and seals them again with
/// this user's key: what someone who can write images and read the key could do, which leaves the
/// image's structure and code to refuse it.
fn reseal(path: &Path, f: impl FnOnce(&mut Vec<u8>)) {
    let key = verify::load_key().expect("the key the save created");
    let bytes = std::fs::read(path).unwrap();
    let mut body = verify::unseal(&bytes, &key).unwrap().to_vec();
    f(&mut body);
    verify::seal(&mut body, &key);
    std::fs::write(path, body).unwrap();
}

/// spec 003 FR14: an image changed after its save is refused (the import falls back to Lean's):
/// a changed or missing MAC; and, even resealed with the key, a closure pointed at other code or a
/// code table that names another function or no Lean function at all; an image others may write
/// (mapped copy-on-write, a later write would show in the mapping) or owned by another user.
#[test]
fn tampered_images_are_refused() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let orig = sample_graph(lean_array_get_core(regions, 0));
        let dir = temp_dir("tamper");
        let path = dir.join("t.img");
        save_image(&path, "fp-t", orig, None, dep_regions(regions)).unwrap();
        let fresh = |name: &str| {
            let p = dir.join(name);
            std::fs::copy(&path, &p).unwrap();
            p
        };
        let loads = |p: &Path| load_image(p, "fp-t", dep_regions(regions)).is_some();
        assert!(loads(&path), "positive control: the image as saved loads");

        let p = fresh("flip.img");
        let mut b = std::fs::read(&p).unwrap();
        b[DATA_OFFSET + 40] ^= 0x10;
        std::fs::write(&p, &b).unwrap();
        assert!(!loads(&p), "one byte flipped, the MAC as saved");

        let p = fresh("cut.img");
        let b = std::fs::read(&p).unwrap();
        std::fs::write(&p, &b[..b.len() - 40]).unwrap();
        assert!(!loads(&p), "the MAC cut off");

        let p = fresh("code.img");
        reseal(&p, |b| {
            let f = (l_slean_image_test_add as *const () as usize as u64).to_le_bytes();
            let at = b
                .windows(8)
                .position(|w| w == f)
                .expect("the closure's code word");
            b[at..at + 8]
                .copy_from_slice(&(libc::abort as *const () as usize as u64).to_le_bytes());
        });
        assert!(!loads(&p), "a closure pointed at other code");

        let rename = |p: &Path, name: &str| {
            reseal(p, |b| {
                let (rest, names) = verify::split_code_names(b).unwrap();
                assert_eq!(names, ["l_slean_image_test_add"]);
                let mut nb = rest.to_vec();
                verify::append_code_names(&mut nb, &[name.to_string()]);
                *b = nb;
            })
        };
        let p = fresh("name.img");
        rename(&p, "l_slean_image_test_counted");
        assert!(!loads(&p), "the code table names another Lean function");
        let p = fresh("system.img");
        rename(&p, "system");
        assert!(
            !loads(&p),
            "the code table names a function that is not Lean's"
        );

        let p = fresh("tag.img");
        let mut b = std::fs::read(&p).unwrap();
        b[DATA_OFFSET + 8 + 7] = 254;
        std::fs::write(&p, &b).unwrap();
        assert!(!loads(&p), "an object of an unknown kind, the MAC as saved");

        let p = fresh("mode.img");
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                std::fs::metadata(&path).unwrap().permissions().mode() & 0o777,
                0o600
            );
            std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o620)).unwrap();
            assert!(!loads(&p), "an image its group may write");
            std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o600)).unwrap();
            assert!(loads(&p), "the same image, only its owner may write");
        }
        let meta = std::fs::metadata(&path).unwrap();
        let me = std::os::unix::fs::MetadataExt::uid(&meta);
        assert!(verify::writable_only_by_owner(&meta, me).is_ok());
        assert!(
            verify::writable_only_by_owner(&meta, me + 1).is_err(),
            "another user's image"
        );
        assert!(loads(&path), "the untouched image still loads");
        lean_dec(orig);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// A closure's code that the test binary does not export: no image may hold it.
unsafe extern "C" fn local_fn(x: *mut lean_object, _y: *mut lean_object) -> *mut lean_object {
    x
}

/// spec 003 FR14 (spec 011 FR11): an image is validated before it is sealed, and an image whose
/// closures point at code that is not an exported Lean function is not saved.
#[test]
fn images_of_unlisted_code_are_not_saved() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let clo = lean_alloc_closure(local_fn as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, lean_box(1));
        let dir = temp_dir("unlisted");
        let path = dir.join("u.img");
        let r = save_image(&path, "fp-u", clo, None, dep_regions(regions));
        assert!(r.is_err() && !path.exists(), "{r:?}");
        lean_dec(clo);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 003 FR14, spec 011 FR11: an image's verification marker stands for its MAC only at the
/// file identity it names: the saver writes it; a load with it does not hash the contents again; a
/// write to the image changes the identity, so the marker no longer applies and the MAC is checked
/// (and the marker rewritten when it passes); another image's marker does not apply.
#[test]
fn markers_certify_only_the_identity_they_name() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let orig = sample_graph(lean_array_get_core(regions, 0));
        let dir = temp_dir("marker");
        let path = dir.join("m.img");
        save_image(&path, "fp-mk", orig, None, dep_regions(regions)).unwrap();
        let marker = slean_image::marker_path(&path);
        let key = verify::load_key().unwrap();
        let meta = |p: &Path| std::fs::metadata(p).unwrap();
        let marked = |p: &Path| {
            std::fs::read(slean_image::marker_path(p))
                .is_ok_and(|m| verify::marker_matches(&key, &meta(p), &m))
        };
        let loads = |p: &Path| load_image(p, "fp-mk", dep_regions(regions)).is_some();
        assert!(marked(&path), "the saver writes the image's marker");
        assert!(loads(&path));
        // without its marker, the MAC is checked and the marker written again
        std::fs::remove_file(&marker).unwrap();
        assert!(loads(&path) && marked(&path));
        // a changed stored MAC: the write gives the image another identity, so the MAC is checked
        let good = std::fs::read(&path).unwrap();
        let mut bad = good.clone();
        let n = bad.len();
        bad[n - 9] ^= 1;
        std::fs::write(&path, &bad).unwrap();
        assert!(!marked(&path));
        assert!(
            !loads(&path),
            "the marker names the old identity; the MAC refuses"
        );
        // the same bytes, with the marker of their current identity, load without the contents
        // being hashed: the marker stands for a MAC already checked at that identity
        std::fs::write(&marker, verify::marker(&key, &meta(&path))).unwrap();
        assert!(
            loads(&path),
            "the marker of the current identity skips the content hash"
        );
        // another image's marker does not apply to this one
        let other = dir.join("o.img");
        std::fs::write(&other, &good).unwrap();
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&other, std::fs::Permissions::from_mode(0o600)).unwrap();
        }
        std::fs::copy(&marker, slean_image::marker_path(&other)).unwrap();
        assert!(!marked(&other));
        assert!(load_image(&other, "fp-mk", dep_regions(regions)).is_some());
        assert!(
            marked(&other),
            "its own marker, written after its MAC passed"
        );
        lean_dec(orig);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 011 FR7, FR11: an image's last use is its marker's time (loads touch the marker, not the
/// image, whose identity the marker names), and an evicted image's marker goes with it.
#[test]
fn eviction_reads_last_use_from_markers() {
    let dir = temp_dir("evict-marker");
    let t0 = std::time::SystemTime::now();
    let at = |name: &str, age: u64| {
        let p = dir.join(name);
        std::fs::write(&p, vec![0u8; 100]).unwrap();
        let f = std::fs::File::options().append(true).open(&p).unwrap();
        f.set_modified(t0 - std::time::Duration::from_secs(age))
            .unwrap();
    };
    at("x.img", 300);
    at("x.ok", 1);
    at("y.img", 200);
    at("z.img", 100);
    at("z.ok", 50);
    slean_image::evict(&dir, 200, &dir.join("none.img"));
    let mut left: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    left.sort();
    // `y`, never loaded (no marker), marks its key (spec 011 FR20)
    assert_eq!(left, ["x.img", "x.ok", "y.evicted", "z.img", "z.ok"]);
    slean_image::evict(&dir, 100, &dir.join("none.img"));
    let mut left: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    left.sort();
    assert_eq!(
        left,
        ["x.img", "x.ok", "y.evicted"],
        "z goes with its marker; loaded after its save, it leaves no mark"
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 017 FR23, spec 011 FR6: an unevaluated thunk of Rust code (a lazy imported extension
/// state), which an image cannot name, is forced when the image is saved and maps back computed;
/// a thunk of an exported Lean function beside it stays unevaluated.
#[test]
fn thunks_of_rust_code_are_forced_when_saved() {
    use lean_obj::Value;
    init();
    unsafe {
        let rust = lean_obj::closure::Closure::from_fn(1, |_| {
            lean_obj::LString::new("computed when saved").into_obj()
        });
        let rust = rust.into_obj();
        // the closure's reference moves to the thunk
        let raw = rust.addr() as *mut lean_object;
        std::mem::forget(rust);
        let th = lean_mk_thunk(raw);
        // `1 + ()`: not the counted function, whose count another test checks
        let clo = lean_alloc_closure(l_slean_image_test_add as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, lean_box(1));
        let lazy = lean_mk_thunk(clo);
        let root = mk_array(vec![th, lazy]);
        let dir = temp_dir("rust-thunk");
        let path = dir.join("t.img");
        save_image(&path, "fp-rt", root, None, vec![]).unwrap();
        let evaluated = |t: *mut lean_object| {
            !(*lean_to_thunk(t))
                .m_value
                .load(std::sync::atomic::Ordering::Acquire)
                .is_null()
        };
        assert!(evaluated(th), "saving forced the Rust thunk");
        assert!(!evaluated(lazy), "saving left the Lean thunk unevaluated");
        let img = load_image(&path, "fp-rt", vec![]).expect("image loads");
        let (a, b) = (lean_array_get_core(img, 0), lean_array_get_core(img, 1));
        assert!(evaluated(a), "the Rust thunk maps back computed");
        assert_eq!(str_of(lean_thunk_get(a)), "computed when saved");
        assert!(!evaluated(b), "the Lean thunk stays unevaluated");
        assert_eq!(lean_thunk_get(b), lean_box(1));
        lean_dec(root);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

/// spec 011 FR16: an image is compacted where it overlaps no dependency region. The address its
/// fingerprint picked first lies in one here, so it is saved at another and maps back whole.
#[test]
fn an_image_never_overlaps_its_dependency_regions() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let orig = sample_graph(lean_array_get_core(regions, 0));
        let dir = temp_dir("overlap");
        let path = dir.join("o.img");
        let first = slean_image::image_base("fp-o", &[], 1 << 30).unwrap();
        // a region where the first address is (mapped nowhere: no object of the graph is in it)
        let taken = slean_olean_abi::RegionView {
            begin: first + (1 << 16),
            size: 1 << 20,
            base_addr: first + (1 << 16),
        };
        let mut deps = dep_regions(regions);
        deps.push(taken);
        save_image(&path, "fp-o", orig, None, deps.clone()).unwrap();
        let bytes = std::fs::read(&path).unwrap();
        let base = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) as usize;
        assert_ne!(base, first);
        assert!(base + bytes.len() <= taken.base_addr || base >= taken.base_addr + taken.size);
        let img = load_image(&path, "fp-o", deps).expect("image loads");
        check_graph(img, orig);
        // without the region, the first address is the one taken
        let path2 = dir.join("o2.img");
        save_image(&path2, "fp-o", orig, None, dep_regions(regions)).unwrap();
        let bytes = std::fs::read(&path2).unwrap();
        assert_eq!(
            u64::from_le_bytes(bytes[80..88].try_into().unwrap()) as usize,
            first
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// spec 011 FR19: an image saved with the initializers' state keeps it as its root's third field,
/// shared with the root (a cell's new value that the environment also holds is one object), and an
/// image saved without one loads with none.
#[test]
fn an_image_keeps_the_initializers_state_beside_its_root() {
    // SAFETY: objects built and owned here; the images are loaded from files written here.
    unsafe {
        let shared = mk_array(vec![lean_box(1), lean_box(2)]);
        lean_inc(shared);
        let root = mk_array(vec![shared, lean_box(3)]);
        let cell = lean_st_mk_ref(shared);
        let state = mk_array(vec![cell]);
        let dir = temp_dir("init-state");
        let path = dir.join("s.img");
        save_image(&path, "fp-s", root, Some(state), vec![]).unwrap();
        let (img, extra) = slean_image::load_image_why(&path, "fp-s", vec![]).expect("image loads");
        let extra = extra.expect("the state is kept");
        let cell2 = lean_array_get_core(extra, 0);
        assert_eq!(lean_ptr_tag(cell2), LeanRef as u8, "a reference cell");
        assert_eq!(
            (*lean_to_ref(cell2)).m_value,
            lean_array_get_core(img, 0),
            "the state shares the root's objects"
        );
        let plain = dir.join("p.img");
        save_image(&plain, "fp-p", root, None, vec![]).unwrap();
        let (_, none) = slean_image::load_image_why(&plain, "fp-p", vec![]).expect("image loads");
        assert!(none.is_none());
        lean_dec(root);
        lean_dec(state);
    }
}

/// spec 003 FR14 (gap 3), spec 011 FR11: an image cut short anywhere, or with any one byte changed
/// anywhere (header, data, closure table, relocation table, code names, MAC), is refused cleanly;
/// the untouched copy loads (positive control). Loads go through the MAC check (a copy has no
/// marker), before anything in the file is mapped or followed.
#[test]
fn every_cut_and_flip_of_an_image_is_refused() {
    init();
    unsafe {
        let region = read_prelude();
        let regions = mk_array(vec![region]);
        let orig = sample_graph(lean_array_get_core(regions, 0));
        let dir = temp_dir("sweep");
        let path = dir.join("s.img");
        save_image(&path, "fp-s", orig, None, dep_regions(regions)).unwrap();
        let bytes = std::fs::read(&path).unwrap();
        let loads = |b: &[u8], name: &str| {
            let p = dir.join(name);
            std::fs::write(&p, b).unwrap();
            {
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o600)).unwrap();
            }
            let ok = load_image(&p, "fp-s", dep_regions(regions)).is_some();
            let _ = std::fs::remove_file(&p);
            let _ = std::fs::remove_file(slean_image::marker_path(&p));
            ok
        };
        assert!(loads(&bytes, "copy.img"), "positive control: a copy loads");
        // every length short of the whole (stepping through the file, plus the last bytes)
        let n = bytes.len();
        let mut cuts: Vec<usize> = (0..n).step_by((n / 300).max(1)).collect();
        cuts.extend(n.saturating_sub(64)..n);
        for cut in cuts {
            assert!(
                !loads(&bytes[..cut], "cut.img"),
                "cut to {cut} of {n} bytes"
            );
        }
        // one byte changed, at positions across every section
        let mut at: Vec<usize> = (0..n).step_by((n / 400).max(1)).collect();
        at.extend(n.saturating_sub(64)..n);
        for i in at {
            for mask in [0x01u8, 0x80] {
                let mut b = bytes.clone();
                b[i] ^= mask;
                assert!(!loads(&b, "flip.img"), "byte {i} of {n} xor {mask:#x}");
            }
        }
        lean_dec(orig);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
