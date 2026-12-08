//! Per-call comparison of a Rust replacement with the C++ function it replaces.
//!
//! `cargo xtask slean` keeps each replaced C++ definition in the binary as
//! `slean_cpp_<symbol>`. With `SLEAN_CROSSCHECK` set, every call of a replacement first runs
//! the C++ original, then the Rust port, and aborts on the first difference in
//! - the result: same objects, same scalar bytes (cached data included), and the same sharing
//!   (the result graph is serialized with node ids by first visit), and
//! - the number of Lean objects allocated (heartbeats), since `maxHeartbeats` counts them.
//!
//! The C++ original runs twice (a warm-up, then the compared run); its result is serialized and
//! released before the Rust port runs, so both start from the same reference counts (which
//! decide what they cache). Afterwards the heartbeat counter is set as if only the Rust port had
//! run, so limits behave as without cross-checking.

use crate::abi::{heartbeats, set_heartbeats};
use slean_rt::lean::*;
use std::collections::HashMap;
use std::ffi::{CString, c_char, c_void};
use std::sync::OnceLock;

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// Whether `SLEAN_CROSSCHECK` is set (read once).
#[inline]
pub fn enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("SLEAN_CROSSCHECK").is_some())
}

/// The C++ original of `symbol`, if this binary still contains it.
///
/// # Safety
/// `F` must be the `extern "C"` function pointer type of the original's signature.
pub unsafe fn original<F: Copy>(symbol: &str) -> Option<F> {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let name = CString::new(format!("slean_cpp_{symbol}")).unwrap();
    // SAFETY: RTLD_DEFAULT (null) searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
    if p.is_null() {
        None
    } else {
        // SAFETY: the caller guarantees `F` is the function pointer type of `symbol`.
        Some(unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) })
    }
}

/// Aborts with a report when the Rust and C++ results differ (for scalar results).
pub fn check<T: PartialEq + std::fmt::Debug>(
    symbol: &str,
    args: std::fmt::Arguments,
    rust: T,
    cpp: T,
) {
    if rust != cpp {
        eprintln!("slean: crosscheck failed for {symbol}({args}): Rust {rust:?}, C++ {cpp:?}");
        std::process::abort();
    }
}

/// Runs a replacement returning a scalar. When cross-checking, the C++ original runs first
/// (twice, see [`object_call`]); the results and the heartbeats each one added must be equal.
pub fn scalar_call<T: PartialEq + std::fmt::Debug>(
    symbol: &str,
    rust: impl FnOnce() -> T,
    cpp: impl Fn() -> Option<T>,
) -> T {
    if !enabled() {
        return rust();
    }
    let start = heartbeats();
    if cpp().is_none() {
        return rust();
    }
    let h0 = heartbeats();
    let c = cpp().unwrap();
    let h1 = heartbeats();
    let r = rust();
    let h2 = heartbeats();
    if c != r {
        eprintln!("slean: crosscheck failed for {symbol}: Rust {r:?}, C++ {c:?}");
        std::process::abort();
    }
    if h1 - h0 != h2 - h1 {
        eprintln!(
            "slean: crosscheck failed for {symbol}: the Rust port added {} heartbeats, the C++ original {}",
            h2 - h1,
            h1 - h0
        );
        std::process::abort();
    }
    set_heartbeats(start + (h2 - h1));
    r
}

/// Runs a replacement returning an object (owned). When cross-checking, `cpp` (the C++
/// original, returning an owned result, or `None` when it is gone) runs twice before the Rust
/// port: the first run is a warm-up whose result is discarded, because a first call can
/// allocate state that later calls reuse (the IR interpreter's caches when the function calls an
/// interpreted closure, lazily initialized values); the second run is the one compared.
pub fn object_call(
    symbol: &str,
    rust: impl FnOnce() -> *mut lean_object,
    cpp: impl Fn() -> Option<*mut lean_object>,
) -> *mut lean_object {
    if !enabled() {
        return rust();
    }
    let start = heartbeats();
    let Some(warm) = cpp() else { return rust() };
    // SAFETY: an owned result.
    unsafe { lean_dec(warm) };
    let h0 = heartbeats();
    let c = cpp().unwrap();
    let h1 = heartbeats();
    // SAFETY: `c` is a valid owned result.
    let shape_c = unsafe { serialize(c) };
    unsafe { lean_dec(c) };
    let h2 = heartbeats();
    let r = rust();
    let h3 = heartbeats();
    // SAFETY: `r` is a valid owned result.
    let shape_r = unsafe { serialize(r) };
    if shape_c != shape_r {
        eprintln!(
            "slean: crosscheck failed for {symbol}: the Rust result differs from the C++ one ({} vs {} serialized words)",
            shape_r.len(),
            shape_c.len()
        );
        std::process::abort();
    }
    if h1 - h0 != h3 - h2 {
        eprintln!(
            "slean: crosscheck failed for {symbol}: the Rust port allocated {} objects, the C++ original {}",
            h3 - h2,
            h1 - h0
        );
        std::process::abort();
    }
    set_heartbeats(start + (h3 - h2));
    r
}

/// A canonical serialization of the object graph at `o`: each node is written on first visit
/// (tag, field count, scalar bytes, then its children); later visits write a back reference.
/// Equal serializations mean equal structure, scalars and sharing. Strings are written by
/// value; other objects that are not constructors or arrays (big numbers, closures, thunks,
/// ...) by address, which is exact for the ports' results: those objects come from the input.
///
/// # Safety
/// `o` must be a valid Lean object or boxed scalar.
pub unsafe fn serialize(o: *mut lean_object) -> Vec<u64> {
    let mut out = Vec::new();
    let mut ids = HashMap::new();
    unsafe { serialize_rec(o, &mut out, &mut ids) };
    out
}

unsafe fn serialize_rec(o: *mut lean_object, out: &mut Vec<u64>, ids: &mut HashMap<usize, u64>) {
    if lean_is_scalar(o) {
        out.extend([0, o as u64]);
        return;
    }
    if let Some(id) = ids.get(&(o as usize)) {
        out.extend([1, *id]);
        return;
    }
    let id = ids.len() as u64;
    ids.insert(o as usize, id);
    unsafe {
        let tag = lean_ptr_tag(o);
        out.push(2 + tag as u64);
        if tag <= LeanMaxCtorTag {
            let n = lean_ctor_num_objs(o);
            let size = lean_object_byte_size(o);
            let fields = size_of::<lean_object>() + n as usize * size_of::<*mut lean_object>();
            let scalars = std::slice::from_raw_parts((o as *const u8).add(fields), size - fields);
            out.extend([n as u64, scalars.len() as u64]);
            out.extend(scalars.chunks(8).map(|c| {
                let mut w = [0u8; 8];
                w[..c.len()].copy_from_slice(c);
                u64::from_le_bytes(w)
            }));
            for i in 0..n {
                serialize_rec(lean_ctor_get(o, i), out, ids);
            }
        } else if tag == LeanString {
            let bytes = std::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o));
            out.push(bytes.len() as u64);
            out.extend(bytes.iter().map(|&b| b as u64));
        } else if tag == LeanArray {
            let n = lean_array_size(o);
            out.push(n as u64);
            for i in 0..n {
                serialize_rec(lean_array_get_core(o, i), out, ids);
            }
        } else {
            out.push(o as u64);
        }
    }
}
