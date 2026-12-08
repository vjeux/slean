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
use crate::fx::FxHashMap;
use slean_rt::lean::*;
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

/// The C++ original of `symbol`. Aborts when this binary lacks it: a cross-check never skips
/// a function silently.
///
/// # Safety
/// `F` must be the `extern "C"` function pointer type of the original's signature.
pub unsafe fn original<F: Copy>(symbol: &str) -> Option<F> {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let name = CString::new(format!("slean_cpp_{symbol}")).unwrap();
    // SAFETY: RTLD_DEFAULT (null) searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
    if p.is_null() {
        eprintln!(
            "slean: SLEAN_CROSSCHECK: this binary has no C++ original of {symbol} (slean_cpp_{symbol})"
        );
        std::process::abort();
    }
    // SAFETY: the caller guarantees `F` is the function pointer type of `symbol`.
    Some(unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) })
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
/// interpreted closure, lazily initialized values); the second run is the one compared, by
/// `shape` of its result (see [`Shape`]).
pub fn object_call_with(
    symbol: &str,
    shape: Shape,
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
    let shape_c = unsafe { shape.of(c) };
    unsafe { lean_dec(c) };
    let h2 = heartbeats();
    let r = rust();
    let h3 = heartbeats();
    // SAFETY: `r` is a valid owned result.
    let shape_r = unsafe { shape.of(r) };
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

/// How [`object_call_with`] compares results.
pub enum Shape<'a> {
    /// The whole object graph ([`serialize`]).
    Full,
    /// The differences from an old version that the result mostly shares, which must stay alive
    /// and unchanged ([`serialize_diff`]): the cost is that of the changed parts.
    DiffFrom(*mut lean_object),
    /// A constructor (a pair `(mctx, e)`, say) whose field `i` is compared by its differences
    /// from `olds[i]`.
    FieldsDiffFrom(&'a [*mut lean_object]),
    /// An `Option` whose value is an existing object, compared by address (`Expr.find?`).
    OptionByAddress,
}

impl Shape<'_> {
    /// The serialization of `r` under this shape.
    ///
    /// # Safety
    /// `r` must be a valid result of the shape's kind (a constructor for `FieldsDiffFrom`).
    pub unsafe fn of(&self, r: *mut lean_object) -> Vec<u64> {
        let mut out = Vec::new();
        let mut ids = FxHashMap::default();
        unsafe {
            match self {
                Shape::Full => serialize_diff(r, std::ptr::null_mut(), &mut out, &mut ids),
                Shape::DiffFrom(old) => serialize_diff(r, *old, &mut out, &mut ids),
                Shape::FieldsDiffFrom(olds) => {
                    for (i, old) in olds.iter().enumerate() {
                        serialize_diff(lean_ctor_get(r, i as u32), *old, &mut out, &mut ids);
                    }
                }
                Shape::OptionByAddress => {
                    if lean_is_scalar(r) {
                        out.extend([0, r as u64]);
                    } else {
                        out.extend([1, lean_ctor_get(r, 0) as u64]);
                    }
                }
            }
        }
        out
    }
}

/// [`object_call_with`] comparing whole results.
pub fn object_call(
    symbol: &str,
    rust: impl FnOnce() -> *mut lean_object,
    cpp: impl Fn() -> Option<*mut lean_object>,
) -> *mut lean_object {
    object_call_with(symbol, Shape::Full, rust, cpp)
}

/// [`object_call_with`] comparing a result constructor field by field against `olds`.
pub fn object_call_diff(
    symbol: &str,
    olds: &[*mut lean_object],
    rust: impl FnOnce() -> *mut lean_object,
    cpp: impl Fn() -> Option<*mut lean_object>,
) -> *mut lean_object {
    object_call_with(symbol, Shape::FieldsDiffFrom(olds), rust, cpp)
}

/// [`serialize`] of `new` relative to `old`, walking both in parallel: a node that is `old`'s
/// node at the same position is written as a marker without descending, so only the parts of
/// `new` that differ from `old` are written. Equal results mean equal objects, given the same
/// `old`.
///
/// # Safety
/// `new` and `old` must be valid Lean objects or boxed scalars (`old` may be null: nothing to
/// share).
pub unsafe fn serialize_diff(
    new: *mut lean_object,
    old: *mut lean_object,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
) {
    if new == old {
        out.push(u64::MAX);
        return;
    }
    if lean_is_scalar(new) {
        out.extend([0, new as u64]);
        return;
    }
    // An object with a single reference is reached once: no id needed. (Its reference count is
    // the same in both results when they are equal, so both skip the same nodes.)
    let rc = unsafe { (*new).m_rc };
    if rc != 1 && rc != -1 {
        if let Some(id) = ids.get(&(new as usize)) {
            out.extend([1, *id]);
            return;
        }
        let id = ids.len() as u64;
        ids.insert(new as usize, id);
    }
    unsafe {
        let tag = lean_ptr_tag(new);
        out.push(2 + tag as u64);
        let old_same_kind = !old.is_null() && !lean_is_scalar(old) && lean_ptr_tag(old) == tag;
        if tag <= LeanMaxCtorTag {
            let n = lean_ctor_num_objs(new);
            write_scalars(new, n, out);
            let old_n = if old_same_kind {
                lean_ctor_num_objs(old)
            } else {
                0
            };
            for i in 0..n {
                let o = if i < old_n {
                    lean_ctor_get(old, i)
                } else {
                    std::ptr::null_mut()
                };
                serialize_diff(lean_ctor_get(new, i), o, out, ids);
            }
        } else if tag == LeanString {
            write_string(new, out);
        } else if tag == LeanArray {
            let n = lean_array_size(new);
            out.push(n as u64);
            let old_n = if old_same_kind {
                lean_array_size(old)
            } else {
                0
            };
            for i in 0..n {
                let o = if i < old_n {
                    lean_array_get_core(old, i)
                } else {
                    std::ptr::null_mut()
                };
                serialize_diff(lean_array_get_core(new, i), o, out, ids);
            }
        } else {
            out.push(new as u64);
        }
    }
}

unsafe fn write_scalars(o: *mut lean_object, n: u32, out: &mut Vec<u64>) {
    unsafe {
        let size = lean_object_byte_size(o);
        let fields = size_of::<lean_object>() + n as usize * size_of::<*mut lean_object>();
        // Object sizes are multiples of 8, and Lean zeroes the padding of the last word.
        let words = std::slice::from_raw_parts(
            (o as *const u8).add(fields) as *const u64,
            (size - fields) / 8,
        );
        out.extend([n as u64, words.len() as u64]);
        out.extend_from_slice(words);
    }
}

unsafe fn write_string(o: *mut lean_object, out: &mut Vec<u64>) {
    unsafe {
        let bytes = std::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o));
        out.push(bytes.len() as u64);
        out.extend(bytes.iter().map(|&b| b as u64));
    }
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
    let mut ids = FxHashMap::default();
    unsafe { serialize_rec(o, &mut out, &mut ids) };
    out
}

unsafe fn serialize_rec(o: *mut lean_object, out: &mut Vec<u64>, ids: &mut FxHashMap<usize, u64>) {
    unsafe { serialize_diff(o, std::ptr::null_mut(), out, ids) }
}
