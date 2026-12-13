//! A `SLEAN_DB` database's records of region files (spec 018 FR9) against the reference
//! toolchain's .olean files, on slean-rt's own runtime: a recorded part maps from its archive with
//! no `stat` and no byte read, with the objects its file holds, and the constant maps take the
//! recorded hashes of its names.

use slean_db::imports::{Importer, PartRec};
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean_abi::externs::{
    lean_compacted_region_free, lean_compacted_region_read, lean_compacted_region_save,
};
use slean_olean_abi::import::build_maps;
use slean_rt::lean::*;
use slean_term::hash::{ANONYMOUS_NAME_HASH, lean_string_hash, name_str_hash};
use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;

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

/// `IO.FS.Stream.ofHandle`: unused by these tests; the handle stands in for its stream.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_stream_of_handle(h: *mut lean_object) -> *mut lean_object {
    h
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

/// A `Name` object with its cached hash.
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

/// Save the roots as one chain (as `saveModuleDataParts`), returning the written files' bytes.
unsafe fn save_chain(module: &str, roots: &[*mut lean_object], dir: &Path) -> Vec<Vec<u8>> {
    unsafe {
        let key = mk_name(module);
        let deps = lean_alloc_array(0, 0);
        let mut prev = lean_box(0);
        let mut out = Vec::new();
        for (i, &root) in roots.iter().enumerate() {
            let f = dir.join(format!("part{i}.olean"));
            let name = mk_string(f.to_str().unwrap());
            let handle = io_value(lean_compacted_region_save(
                name,
                key,
                root,
                deps,
                prev,
                0,
                lean_box(0),
            ))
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
    let d = std::env::temp_dir().join(format!("slean-db-import-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Read the planned parts as `readModuleDataPartsOfMod` reads a chain, each noted as the database
/// recorded it first: (root, region) per part.
unsafe fn read_planned(plan: &[(String, PartRec)]) -> Vec<(*mut lean_object, *mut lean_object)> {
    unsafe {
        let mut out: Vec<(*mut lean_object, *mut lean_object)> = Vec::new();
        for (path, rec) in plan {
            slean_olean::recorded::note(path, rec.recorded());
            let deps = lean_alloc_array(out.len(), out.len());
            for (i, &(_, r)) in out.iter().enumerate() {
                lean_inc(r);
                *lean_array_cptr(deps).add(i) = r;
            }
            let name = mk_string(path);
            let pair = io_value(lean_compacted_region_read(name, deps, lean_box(0)))
                .unwrap_or_else(|e| panic!("{e}"));
            lean_dec(name);
            lean_dec(deps);
            let (root, region) = (lean_ctor_get(pair, 0), lean_ctor_get(pair, 1));
            lean_inc(region);
            lean_dec(pair);
            out.push((root, region));
        }
        out
    }
}

/// Whether `name` is a key of the `Std.HashMap` `m` (`Raw`: size, buckets) where `hash` sends it.
unsafe fn map_has(m: *mut lean_object, name: *mut lean_object, hash: u64) -> bool {
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        let fold = hash ^ (hash >> 32);
        let i = (fold ^ (fold >> 16)) as usize & (lean_array_size(buckets) - 1);
        let mut l = lean_array_get_core(buckets, i);
        while !lean_is_scalar(l) {
            if lean_ctor_get(l, 0) == name {
                return true;
            }
            l = lean_ctor_get(l, 2);
        }
        false
    }
}

/// spec 018 FR9: a database plans a module's parts from the `.olean` Lean resolved when that is
/// the file it was built from (data parts, or IR parts); each part it recorded is then read from
/// its region archive without a `stat` or a byte read (counted as archive hits, mapped at its
/// base address with the recorded root) and holds its file's objects (they save back to the
/// file's bytes); the constant maps place each name by the hash the database recorded (a wrong
/// one misplaces it); and a module whose `.olean` was rewritten, or one the database lacks, gets
/// no plan. spec 017 FR22 (spec 003 FR14): a recorded part is taken from its archive only when
/// that version of its file was validated before (the first read goes through the file, which
/// validates it) and the recorded root is the file's own root word: a wrong root is not taken.
#[test]
fn database_records_read_like_files() {
    let rec_dir = temp_dir("record");
    // SAFETY: initializes slean-rt for the test process, with a validation record of its own.
    unsafe {
        std::env::set_var("SLEAN_OLEAN_VALIDATED", rec_dir.join("record"));
        std::env::set_var("XDG_CONFIG_HOME", rec_dir.join("config"));
        lean_initialize_runtime_module()
    };
    let lib = lib_lean();
    let dir = temp_dir("lib");
    let out = temp_dir("out");
    // A copy of Init.Core's closure with its region archive, so that a module can be rewritten.
    let closure = open_closure(
        &SearchPath::new(vec![lib.clone()]),
        &[mod_name("Init.Core")],
    )
    .unwrap();
    for m in &closure {
        let rel = m.path.strip_prefix(&lib).unwrap().to_path_buf();
        for ext in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            let f = m.path.with_extension(ext);
            if f.exists() {
                let c = dir.join(rel.with_extension(ext));
                std::fs::create_dir_all(c.parent().unwrap()).unwrap();
                std::fs::copy(&f, &c).unwrap();
            }
        }
    }
    drop(closure);
    slean_olean_abi::archive::build(&dir).unwrap();
    let search = SearchPath::new(vec![dir.clone()]);
    let (bytes, _) = slean_db::build(&search, &[mod_name("Init.Core")]).unwrap();
    let imp: &'static Importer = Box::leak(Box::new(Importer::new(
        slean_db::Db::from_vec(bytes).unwrap(),
    )));
    let core = dir.join("Init/Core.olean");
    let core_s = core.to_str().unwrap();
    let plan = imp.plan("Init.Core", core_s, false).expect("served");
    assert_eq!(plan.len(), 3);
    let ir_plan = imp.plan("Init.Core", core_s, true).expect("served");
    assert_eq!(ir_plan.len(), 2);
    // SAFETY: reads, saves and frees Lean objects through the externs.
    unsafe {
        for (p, exts) in [
            (&plan, &["olean", "olean.server", "olean.private"][..]),
            (&ir_plan, &["ir.sig", "ir"][..]),
        ] {
            // Never validated: read through the files (validating them), roots computed, not taken.
            let id = p[0].1.recorded().id;
            let data = slean_olean_abi::validate::Policy::DATA;
            assert!(!slean_olean_abi::valid_cache::known(&id, data));
            let hits = slean_olean_abi::archive::recorded_hits();
            let first = read_planned(p);
            assert_eq!(
                slean_olean_abi::archive::recorded_hits(),
                hits,
                "a file never validated"
            );
            assert!(slean_olean_abi::valid_cache::known(&id, data));
            for ((root, _), (_, rec)) in first.iter().zip(p.iter()) {
                assert_eq!(*root as u64, rec.root);
            }
            for (_, region) in first.into_iter().rev() {
                io_value(lean_compacted_region_free(region, lean_box(0))).unwrap();
            }
            // A wrong root (here, one word on) is not taken: the file is read and gives its own.
            let mut wrong = p.clone();
            wrong[0].1.root += 8;
            let hits = slean_olean_abi::archive::recorded_hits();
            let w = read_planned(&wrong[..1]);
            assert_eq!(
                slean_olean_abi::archive::recorded_hits(),
                hits,
                "a wrong root"
            );
            assert_eq!(w[0].0 as u64, p[0].1.root);
            io_value(lean_compacted_region_free(w[0].1, lean_box(0))).unwrap();
            let hits = slean_olean_abi::archive::recorded_hits();
            let chain = read_planned(p);
            assert_eq!(
                slean_olean_abi::archive::recorded_hits() - hits,
                p.len() as u64
            );
            for ((root, region), ((_, rec), ext)) in chain.iter().zip(p.iter().zip(exts)) {
                assert_eq!(*root as u64, rec.root, "{ext}: the recorded root");
                let buffer = *root as usize - lean_ctor_get_usize(*region, 4);
                assert_eq!(
                    buffer as u64, rec.base_addr,
                    "{ext}: mapped at its base address"
                );
            }
            let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
            if p.len() == 3 {
                let saved = save_chain("Init.Core", &roots, &out);
                for (ext, s) in exts.iter().zip(&saved) {
                    let f = core.with_extension(ext);
                    assert!(std::fs::read(&f).unwrap() == *s, "{} differs", f.display());
                }
                // The maps use the recorded hashes: the private part's, with its first name's
                // hash replaced, misplace that name.
                let private = roots[2];
                let names = lean_ctor_get(private, 1);
                let hashes = imp.db.part_hashes(&p[2].1);
                assert_eq!(hashes.len(), lean_array_size(names));
                let n0 = lean_array_get_core(names, 0);
                let h0 = lean_ctor_get_uint64(n0, 16);
                assert_eq!(hashes[0], h0);
                let maps = build_maps(&[private], &[], None).unwrap().to_lean(false);
                assert!(map_has(maps.const2mod, n0, h0));
                let mut wrong = hashes.to_vec();
                wrong[0] ^= 0x5555_5555_5555_5555;
                let wrong: &'static [u64] = Box::leak(wrong.into_boxed_slice());
                slean_olean::recorded::note_root_hashes(private as usize, wrong);
                let maps = build_maps(&[private], &[], None).unwrap().to_lean(false);
                assert!(
                    map_has(maps.const2mod, n0, wrong[0]),
                    "placed by the recorded hash"
                );
                slean_olean::recorded::note_root_hashes(private as usize, hashes);
            }
            for (_, region) in chain.into_iter().rev() {
                io_value(lean_compacted_region_free(region, lean_box(0))).unwrap();
            }
        }
    }
    // Rewritten since the build (a new file): no plan.
    let prelude = dir.join("Init/Prelude.olean");
    let b = std::fs::read(&prelude).unwrap();
    std::fs::remove_file(&prelude).unwrap();
    std::fs::write(&prelude, b).unwrap();
    let declined = imp.declined.load(Ordering::Relaxed);
    assert!(
        imp.plan("Init.Prelude", prelude.to_str().unwrap(), false)
            .is_none()
    );
    assert_eq!(imp.declined.load(Ordering::Relaxed), declined + 1);
    // Not in the database, or another file than the one it was built from.
    assert!(
        imp.plan(
            "Init.Data.List.Basic",
            lib.join("Init/Data/List/Basic.olean").to_str().unwrap(),
            false
        )
        .is_none()
    );
    // (in a later import: the module was found fresh in this one)
    imp.next_import();
    assert!(
        imp.plan(
            "Init.Core",
            lib.join("Init/Core.olean").to_str().unwrap(),
            false
        )
        .is_none()
    );
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    std::fs::remove_dir_all(&rec_dir).unwrap();
}
