//! spec 044 FR28, spec 010 FR58: an import builds the same maps on the helpers the process's thread
//! budget lends as on its own thread, and an import in a process whose sessions take its whole
//! budget starts or ends no thread: the process's threads are the same before and after.

use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_olean_abi::import::build_maps;
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::lean::*;
use std::path::{Path, PathBuf};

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

/// The root of a module's last part (its private data), its parts read as
/// `readModuleDataPartsOfMod` reads them.
unsafe fn read_module(files: &[PathBuf]) -> *mut lean_object {
    unsafe {
        let mut regions: Vec<*mut lean_object> = Vec::new();
        let mut root = lean_box(0);
        for f in files {
            let deps = lean_alloc_array(regions.len(), regions.len());
            for (i, &r) in regions.iter().enumerate() {
                lean_inc(r);
                *lean_array_cptr(deps).add(i) = r;
            }
            let name = mk_string(f.to_str().unwrap());
            let r = lean_compacted_region_read(name, deps);
            assert!(lean_io_result_is_ok(r), "reading {}", f.display());
            let pair = lean_io_result_get_value(r);
            root = lean_ctor_get(pair, 0);
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            regions.push(region);
            lean_dec(name);
            lean_dec(deps);
        }
        root
    }
}

/// This process's threads: their ids and names.
fn threads() -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = std::fs::read_dir("/proc/self/task")
        .unwrap()
        .map(|e| {
            let e = e.unwrap();
            let comm = std::fs::read_to_string(e.path().join("comm")).unwrap_or_default();
            (
                e.file_name().to_string_lossy().into_owned(),
                comm.trim().to_string(),
            )
        })
        .collect();
    v.sort();
    v
}

/// `f` with the process's whole thread budget held, as sessions hold it (`occupying`).
fn budget_taken<R>(n: usize, f: impl FnOnce() -> R) -> R {
    if n == 0 {
        f()
    } else {
        slean_base::concurrency::occupying(|| budget_taken(n - 1, f))
    }
}

/// spec 044 FR28: the maps of `Lean`'s import closure (enough constants for several threads),
/// built on the helpers the budget lends, are the maps built on the import's thread alone: the
/// same keys in the same order, the same sizes; and building them while sessions take the whole
/// budget leaves the process's threads as they were.
#[test]
fn imports_build_the_same_maps_and_start_no_thread_in_a_taken_budget() {
    // SAFETY: initializes the runtime once for this test process.
    unsafe { lean_initialize_runtime_module() };
    let search = SearchPath::new(vec![lib_lean()]);
    let closure = open_closure(&search, &[mod_name("Lean")]).unwrap();
    // SAFETY: the objects come from the regions just read, which stay mapped.
    let data: Vec<*mut lean_object> = closure
        .iter()
        .map(|m| unsafe { read_module(&parts(&m.path)) })
        .collect();
    let keys = |maps: &slean_olean_abi::import::ConstMaps| -> Vec<usize> {
        maps.constants_to_list()
            .iter()
            .map(|&(k, _)| k as usize)
            .collect()
    };
    // SAFETY: as above. On the helpers the budget lends.
    let own = unsafe { build_maps(&data, &[], None, false) }.unwrap();
    // SAFETY: as above.
    let warm = unsafe { build_maps(&data, &[], None, false) }.unwrap();
    let (kept, before, after) = budget_taken(slean_base::concurrency::budget(), || {
        let before = threads();
        // SAFETY: as above. No place left: on this thread alone.
        let kept = unsafe { build_maps(&data, &[], None, false) }.unwrap();
        (kept, before, threads())
    });
    assert_eq!(
        after, before,
        "an import in a taken budget starts or ends no thread"
    );
    let (a, b) = (keys(&own), keys(&kept));
    assert!(a.len() > 100_000, "{} constants", a.len());
    assert_eq!(a, b);
    assert_eq!(keys(&warm), a);
    // SAFETY: `Raw` maps: their sizes.
    unsafe {
        for (x, y) in [
            (own.private, kept.private),
            (own.const2mod, kept.const2mod),
            (own.public, kept.public),
        ] {
            assert_eq!(
                lean_unbox(lean_ctor_get(x, 0)),
                lean_unbox(lean_ctor_get(y, 0))
            );
        }
    }
}
