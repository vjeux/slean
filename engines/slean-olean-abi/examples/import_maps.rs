//! Time `import::build_maps` (finalizeImport's constant maps) on a real closure:
//! `import_maps <root module> <library directory>`. Every module chain is read through
//! `lean_compacted_region_read`, then the maps are built (Lean objects), with the minor page faults
//! and system time that took.

use slean_base::names;
use slean_olean::closure::{in_library, open_closure};
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_olean_abi::import::{Life, build_maps};
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::lean::*;
use std::path::{Path, PathBuf};
use std::time::Instant;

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

/// This process's minor page faults and system CPU time (`getrusage`; none elsewhere).
#[cfg(not(unix))]
fn usage() -> (i64, std::time::Duration) {
    (0, std::time::Duration::ZERO)
}

/// This process's minor page faults and system CPU time (`getrusage`).
#[cfg(unix)]
fn usage() -> (i64, std::time::Duration) {
    // SAFETY: `getrusage` fills the struct.
    let mut r: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut r) };
    let sys = std::time::Duration::from_micros(
        r.ru_stime.tv_sec as u64 * 1_000_000 + r.ru_stime.tv_usec as u64,
    );
    (r.ru_minflt as i64, sys)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = &args[0];
    let search = in_library(Path::new(&args[1]));
    // SAFETY: initializes slean-rt for this process.
    unsafe { lean_initialize_runtime_module() };
    let closure = open_closure(&search, &[names::printed(root).collect()]).unwrap();
    let t = Instant::now();
    // SAFETY: the regions read stay mapped for the process.
    let data: Vec<*mut lean_object> = closure
        .iter()
        .map(|m| unsafe { read_module(&parts(&m.path)) })
        .collect();
    let read = t.elapsed();
    let (f0, s0) = usage();
    let t = Instant::now();
    let maps = unsafe { build_maps(&data, &[], None, &[], Life::Own) }.unwrap();
    let built = t.elapsed();
    let (f1, s1) = usage();
    let n = maps.constants_to_list().len();
    std::hint::black_box(maps.private);
    println!(
        "{} modules, {n} constants: read {read:.2?}, maps {built:.2?} ({} minor faults, {:.2?} system)",
        closure.len(),
        f1 - f0,
        s1 - s0
    );
}
