//! Read every .olean chain under the given directories through `lean_compacted_region_read`
//! (each part with the earlier parts as dependency regions), save it back through
//! `lean_compacted_region_save`, and compare the bytes: `sweep [--relocate] <lib dir>...`. With
//! `--relocate`, each module's base address is taken first, so every chain is read into heap
//! buffers and relocated.

use slean_olean_abi::externs::{
    lean_compacted_region_free, lean_compacted_region_read, lean_compacted_region_save,
};
use slean_rt::lean::*;
use slean_term::hash::{ANONYMOUS_NAME_HASH, lean_string_hash, name_str_hash};
use std::ffi::CStr;
use std::path::{Path, PathBuf};
use std::time::Instant;

/// `MAP_FIXED_NOREPLACE` where the kernel has it (Linux); elsewhere (macOS) none, as the reader does.
#[cfg(target_os = "linux")]
const MAP_NOREPLACE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(not(target_os = "linux"))]
const MAP_NOREPLACE: libc::c_int = 0;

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

/// `IO.FS.Stream.ofHandle`: unused here, the handle stands in for its stream.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_stream_of_handle(h: *mut lean_object) -> *mut lean_object {
    h
}

fn find(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap() {
        let e = e.unwrap();
        let p = e.path();
        if e.file_type().unwrap().is_dir() {
            find(&p, out);
        } else if p.extension().is_some_and(|x| x == "olean") {
            out.push(p);
        }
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

unsafe fn value(r: *mut lean_object) -> Result<*mut lean_object, String> {
    unsafe {
        if lean_io_result_is_ok(r) {
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            Ok(v)
        } else {
            let m = lean_ctor_get(lean_ctor_get(r, 0), 0);
            let s = CStr::from_ptr(lean_string_cstr(m) as *const std::ffi::c_char)
                .to_string_lossy()
                .into_owned();
            lean_dec(r);
            Err(s)
        }
    }
}

fn main() {
    // SAFETY: the whole program drives the externs on slean-rt's runtime.
    unsafe {
        lean_initialize_runtime_module();
        let args: Vec<String> = std::env::args().skip(1).collect();
        let relocate = args.iter().any(|a| a == "--relocate");
        let dirs: Vec<PathBuf> = args
            .iter()
            .filter(|a| !a.starts_with("--"))
            .map(PathBuf::from)
            .collect();
        let tmp = std::env::temp_dir().join(format!("slean-sweep-{}", std::process::id()));
        std::fs::create_dir_all(&tmp).unwrap();
        let t = Instant::now();
        let (mut modules, mut parts, mut bytes, mut mapped, mut relocated, mut diffs) =
            (0, 0, 0usize, 0, 0, 0);
        for dir in &dirs {
            let mut files = Vec::new();
            find(dir, &mut files);
            files.sort();
            for base in files {
                let mut chain = vec![base.clone()];
                for ext in ["olean.server", "olean.private"] {
                    let p = base.with_extension(ext);
                    if p.exists() {
                        chain.push(p);
                    }
                }
                let module = base
                    .strip_prefix(dir)
                    .unwrap()
                    .with_extension("")
                    .to_str()
                    .unwrap()
                    .replace('/', ".");
                let mut block = std::ptr::null_mut();
                if relocate {
                    let h = std::fs::read(&base).unwrap();
                    let addr = u64::from_le_bytes(h[80..88].try_into().unwrap()) as usize;
                    block = libc::mmap(
                        addr as *mut libc::c_void,
                        4096,
                        libc::PROT_NONE,
                        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | MAP_NOREPLACE,
                        -1,
                        0,
                    );
                    // Without MAP_FIXED_NOREPLACE (macOS) the address is a hint the kernel may move.
                    assert!(
                        block != libc::MAP_FAILED && block as usize == addr,
                        "cannot reserve {addr:#x}"
                    );
                }
                let mut regions = Vec::new();
                let mut roots = Vec::new();
                for f in &chain {
                    let deps = lean_alloc_array(regions.len(), regions.len());
                    for (i, &r) in regions.iter().enumerate() {
                        lean_inc(r);
                        *lean_array_cptr(deps).add(i) = r;
                    }
                    let name = mk_string(f.to_str().unwrap());
                    let pair = value(lean_compacted_region_read(name, deps))
                        .unwrap_or_else(|e| panic!("{e}"));
                    lean_dec(name);
                    lean_dec(deps);
                    let region = lean_ctor_get(pair, 1);
                    if lean_ctor_get_uint8(region, 40) != 0 {
                        mapped += 1
                    } else {
                        relocated += 1
                    }
                    lean_inc(region);
                    roots.push(lean_ctor_get(pair, 0));
                    lean_dec(pair);
                    regions.push(region);
                }
                let key = mk_name(&module);
                let deps = lean_alloc_array(0, 0);
                let mut prev = lean_box(0);
                for (f, &root) in chain.iter().zip(&roots) {
                    let out = tmp.join("part.olean");
                    let name = mk_string(out.to_str().unwrap());
                    let h = value(lean_compacted_region_save(name, key, root, deps, prev, 0))
                        .unwrap_or_else(|e| panic!("{e}"));
                    lean_dec(name);
                    let a = std::fs::read(f).unwrap();
                    let b = std::fs::read(&out).unwrap();
                    bytes += a.len();
                    parts += 1;
                    if a != b {
                        diffs += 1;
                        eprintln!("differs: {}", f.display());
                    }
                    let some = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(some, 0, h);
                    prev = some;
                }
                lean_dec(prev);
                lean_dec(deps);
                lean_dec(key);
                for r in regions.into_iter().rev() {
                    value(lean_compacted_region_free(r)).unwrap();
                }
                if relocate {
                    libc::munmap(block, 4096);
                }
                modules += 1;
            }
        }
        std::fs::remove_dir_all(&tmp).unwrap();
        println!(
            "{modules} modules, {parts} parts ({} MB; {mapped} mapped at their base address, {relocated} relocated): {diffs} differ, {:.2?}",
            bytes / 1_000_000,
            t.elapsed()
        );
        if diffs > 0 {
            std::process::exit(1);
        }
    }
}
