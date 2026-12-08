//! Time `import::build_maps` (finalizeImport's constant maps) on a real closure:
//! `import_maps <root module> <search dir>...`. Every module chain is read through
//! `lean_compacted_region_read`, then the maps are built and turned into Lean objects.

use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean_abi::externs::lean_compacted_region_read;
use slean_olean_abi::import::build_maps;
use slean_rt::lean::*;
use std::path::{Path, PathBuf};
use std::time::Instant;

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
            let r = lean_compacted_region_read(name, deps, lean_box(0));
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

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = &args[0];
    let search = SearchPath::new(args[1..].iter().map(PathBuf::from).collect());
    // SAFETY: initializes slean-rt for this process.
    unsafe { lean_initialize_runtime_module() };
    let closure = open_closure(&search, &[mod_name(root)]).unwrap();
    let t = Instant::now();
    // SAFETY: the regions read stay mapped for the process.
    let data: Vec<*mut lean_object> = closure
        .iter()
        .map(|m| unsafe { read_module(&parts(&m.path)) })
        .collect();
    let read = t.elapsed();
    let t = Instant::now();
    let maps = unsafe { build_maps(&data, &[], None) }.unwrap();
    let built = t.elapsed();
    let t = Instant::now();
    let objs = unsafe { maps.to_lean(false) };
    let lean = t.elapsed();
    let n = maps.constants_to_list().len();
    std::hint::black_box(objs.private);
    println!(
        "{} modules, {n} constants: read {read:.2?}, maps {built:.2?}, Lean objects {lean:.2?}",
        closure.len()
    );
}
