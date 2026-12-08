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
    begin_pair();
    let shape_c = unsafe { shape.of(c) };
    unsafe { lean_dec(c) };
    let h2 = heartbeats();
    let r = rust();
    let h3 = heartbeats();
    // SAFETY: `r` is a valid owned result.
    second_of_pair();
    let shape_r = unsafe { shape.of(r) };
    end_pair();
    if !same_result(&shape_c, &shape_r) {
        eprintln!(
            "slean: crosscheck failed for {symbol}: the Rust result differs from the C++ one ({} vs {} serialized words)",
            shape_r.len(),
            shape_c.len()
        );
        std::process::abort();
    }
    if compares_heartbeats() && h1 - h0 != h3 - h2 {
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
    /// A serialization the caller writes with [`serialize_diff`], for results whose parts share
    /// different old objects (a kernel exception holds the input environment, say).
    Custom(&'a dyn Fn(*mut lean_object, &mut Vec<u64>, &mut FxHashMap<usize, u64>)),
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
            // By default results compare structurally: one digest, whatever their sharing
            // ([`same_result`]); the serialization (sharing included) follows it when
            // `SLEAN_RUST_CHECK_SHARING` compares it or `SLEAN_RUST_CHECK_VERBOSE` logs it.
            let full = compares_sharing() || std::env::var_os("SLEAN_RUST_CHECK_VERBOSE").is_some();
            let mut memo = FxHashMap::default();
            match self {
                Shape::Full => {
                    out.push(structural(r, std::ptr::null_mut(), &mut memo));
                    if full {
                        serialize_diff(r, std::ptr::null_mut(), &mut out, &mut ids);
                    }
                }
                Shape::DiffFrom(old) => {
                    out.push(structural(r, *old, &mut memo));
                    if full {
                        serialize_diff(r, *old, &mut out, &mut ids);
                    }
                }
                Shape::FieldsDiffFrom(olds) => {
                    let mut h = 0x5f1e_1d5u64;
                    for (i, old) in olds.iter().enumerate() {
                        h = mix(h, structural(lean_ctor_get(r, i as u32), *old, &mut memo));
                    }
                    out.push(h);
                    if full {
                        for (i, old) in olds.iter().enumerate() {
                            serialize_diff(lean_ctor_get(r, i as u32), *old, &mut out, &mut ids);
                        }
                    }
                }
                Shape::Custom(f) => {
                    // A caller-written serialization: its digest leads, like the others.
                    let mut words = Vec::new();
                    f(r, &mut words, &mut ids);
                    out.push(words.iter().fold(0x0c57_0e11u64, |h, w| mix(h, *w)));
                    if full {
                        out.extend(words);
                    }
                }
                Shape::OptionByAddress => {
                    let words = if lean_is_scalar(r) {
                        [0, r as u64]
                    } else {
                        [1, lean_ctor_get(r, 0) as u64]
                    };
                    out.push(mix(words[0], words[1]));
                    out.extend(words);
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
    let mut budget = usize::MAX;
    unsafe { walk(new, old, out, ids, &mut budget) };
}

/// Whether checks also compare sharing (`SLEAN_RUST_CHECK_SHARING=1`): by default results are
/// compared structurally, whatever their sharing.
pub fn compares_sharing() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| std::env::var_os("SLEAN_RUST_CHECK_SHARING").is_some())
}

/// Whether checks also compare heartbeats (`SLEAN_CHECK_HEARTBEATS=1`): by default only results.
pub fn compares_heartbeats() -> bool {
    static H: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *H.get_or_init(|| std::env::var_os("SLEAN_CHECK_HEARTBEATS").is_some())
}

/// Whether two [`Shape::of`] results are the same result: their structural digests, and their
/// serializations too when [`compares_sharing`].
pub fn same_result(a: &[u64], b: &[u64]) -> bool {
    if compares_sharing() {
        a == b
    } else {
        a.first() == b.first()
    }
}

/// Mixes word `w` into digest `h`.
pub fn mix(h: u64, w: u64) -> u64 {
    let x = (h.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
    x ^ (x >> 29)
}

/// What a position holding the old version's own object digests to.
const SAME_AS_OLD: u64 = 0x5a3e_0000_0000_0001;

/// A structural digest of `new`: by value, whatever its sharing (a DAG costs its size: `memo`
/// caches digests by address), with the positions where `new` holds `old`'s object (at the same
/// place) digested as such. Kinds are treated as in [`serialize_diff`]: strings, big numbers and
/// scalar arrays by value, finished tasks by their value and running ones by kind, closures by
/// arity and fixed arguments, and the contents of closures, refs and thunks by value when small.
///
/// # Safety
/// `new` and `old` (or null) must be valid Lean objects or boxed scalars.
pub unsafe fn structural(
    new: *mut lean_object,
    old: *mut lean_object,
    memo: &mut FxHashMap<(usize, usize), u64>,
) -> u64 {
    let mut budget = usize::MAX;
    unsafe { digest(new, old, memo, &mut budget) }.unwrap_or(0)
}

/// [`structural`] within a budget of nodes; `None` when it ran out.
unsafe fn digest(
    new: *mut lean_object,
    old: *mut lean_object,
    memo: &mut FxHashMap<(usize, usize), u64>,
    budget: &mut usize,
) -> Option<u64> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    if new == old {
        return Some(SAME_AS_OLD);
    }
    if lean_is_scalar(new) {
        return Some(mix(1, new as u64));
    }
    // Digests are cached per (new, old) pair, so a DAG costs its size whether or not it is
    // compared with an old version (unfolding shared subterms made checks of calls that add
    // declarations take minutes).
    if let Some(h) = memo.get(&(new as usize, old as usize)) {
        return Some(*h);
    }
    let h = unsafe {
        let tag = lean_ptr_tag(new);
        let mut h = mix(2, tag as u64);
        let old_same_kind = !old.is_null() && !lean_is_scalar(old) && lean_ptr_tag(old) == tag;
        if tag <= LeanMaxCtorTag {
            let n = lean_ctor_num_objs(new);
            let mut scalars = Vec::new();
            write_scalars(new, n, &mut scalars);
            h = scalars.iter().fold(h, |h, w| mix(h, *w));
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
                h = mix(h, digest(lean_ctor_get(new, i), o, memo, budget)?);
            }
        } else if tag == LeanString {
            let mut words = Vec::new();
            write_string(new, &mut words);
            h = words.iter().fold(h, |h, w| mix(h, *w));
        } else if tag == LeanArray {
            let n = lean_array_size(new);
            h = mix(h, n as u64);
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
                h = mix(h, digest(lean_array_get_core(new, i), o, memo, budget)?);
            }
        } else if tag == LeanMPZ {
            let mut words = Vec::new();
            write_nat(new, &mut words);
            h = words.iter().fold(h, |h, w| mix(h, *w));
        } else if tag == LeanTask && task_finished_for_pair(new) {
            let v = finished_task_value(new).unwrap();
            let o = if old_same_kind {
                finished_task_value(old).unwrap_or(std::ptr::null_mut())
            } else {
                std::ptr::null_mut()
            };
            h = digest(v, o, memo, budget)?;
        } else if tag == LeanTask {
            h = mix(h, PENDING_TASK);
        } else if tag == LeanScalarArray {
            let elem = lean_sarray_elem_size(new) as usize;
            let n = lean_sarray_size(new);
            h = mix(mix(h, elem as u64), n as u64);
            let bytes = std::slice::from_raw_parts(lean_sarray_cptr(new), elem * n);
            for c in bytes.chunks(8) {
                let mut w = [0u8; 8];
                w[..c.len()].copy_from_slice(c);
                h = mix(h, u64::from_le_bytes(w));
            }
        } else if tag == LeanThunk {
            let v = (*(new as *mut lean_thunk_object))
                .m_value
                .load(std::sync::atomic::Ordering::Acquire);
            h = if v.is_null() {
                mix(h, PENDING_TASK)
            } else {
                mix(h, contents_digest(v, memo, budget)?)
            };
        } else if tag == LeanRef {
            h = mix(
                h,
                contents_digest((*(new as *mut lean_ref_object)).m_value, memo, budget)?,
            );
        } else if tag == LeanClosure {
            let c = new as *mut lean_closure_object;
            let fixed = (*c).m_num_fixed as usize;
            h = mix(mix(h, (*c).m_arity as u64), fixed as u64);
            let args = (*c).m_objs.as_ptr();
            for i in 0..fixed {
                h = mix(h, contents_digest(*args.add(i), memo, budget)?);
            }
        } else {
            h = mix(h, new as u64);
        }
        h
    };
    memo.insert((new as usize, old as usize), h);
    Some(h)
}

/// The digest of a value inside a closure, ref or thunk: by value within [`CONTENTS_BUDGET`]
/// nodes, otherwise by address (see [`contents`]).
unsafe fn contents_digest(
    v: *mut lean_object,
    memo: &mut FxHashMap<(usize, usize), u64>,
    budget: &mut usize,
) -> Option<u64> {
    if lean_is_scalar(v) {
        return Some(mix(1, v as u64));
    }
    let allowed = CONTENTS_BUDGET.min(*budget);
    let mut b = allowed;
    match unsafe { digest(v, std::ptr::null_mut(), memo, &mut b) } {
        Some(h) => {
            *budget -= allowed - b;
            Some(mix(SMALL_CONTENTS, h))
        }
        None if allowed < CONTENTS_BUDGET => None,
        None => {
            *budget -= allowed.min(*budget);
            Some(mix(LARGE_CONTENTS, v as u64))
        }
    }
}

/// [`serialize_diff`] with a budget of nodes; `false` when it ran out (the output is then
/// incomplete).
unsafe fn walk(
    new: *mut lean_object,
    old: *mut lean_object,
    out: &mut Vec<u64>,
    ids: &mut FxHashMap<usize, u64>,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    if new == old {
        out.push(u64::MAX);
        return true;
    }
    if lean_is_scalar(new) {
        out.extend([0, new as u64]);
        return true;
    }
    // A single-threaded object with a single reference is reached once: no id needed. (Its
    // reference count is the same in both results when they are equal, so both skip the same
    // nodes.) A multi-threaded object always gets one: other threads change its count meanwhile.
    let rc = unsafe { (*new).m_rc };
    if rc != 1 {
        if let Some(id) = ids.get(&(new as usize)) {
            out.extend([1, *id]);
            return true;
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
                if !walk(lean_ctor_get(new, i), o, out, ids, budget) {
                    return false;
                }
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
                if !walk(lean_array_get_core(new, i), o, out, ids, budget) {
                    return false;
                }
            }
        } else if tag == LeanMPZ {
            // A big number (each run computes its own) by value.
            write_nat(new, out);
        } else if tag == LeanTask && task_finished_for_pair(new) {
            // A finished task (`Task.pure v`: each run creates its own) by its value.
            let v = finished_task_value(new).unwrap();
            let o = if old_same_kind {
                finished_task_value(old).unwrap_or(std::ptr::null_mut())
            } else {
                std::ptr::null_mut()
            };
            return walk(v, o, out, ids, budget);
        } else if tag == LeanTask {
            // A task still running (each run starts its own, e.g. the `checked` branch an
            // environment update maps over): its value is not there yet, and waiting could block
            // on a promise this thread resolves later. Compared by kind only.
            out.push(PENDING_TASK);
        } else if tag == LeanScalarArray {
            // `ByteArray`, `FloatArray`, ... (each run may create its own) by value.
            let elem = lean_sarray_elem_size(new) as usize;
            let n = lean_sarray_size(new);
            out.extend([elem as u64, n as u64]);
            let bytes = std::slice::from_raw_parts(lean_sarray_cptr(new), elem * n);
            out.extend(bytes.chunks(8).map(|c| {
                let mut w = [0u8; 8];
                w[..c.len()].copy_from_slice(c);
                u64::from_le_bytes(w)
            }));
        } else if tag == LeanThunk {
            let v = (*(new as *mut lean_thunk_object))
                .m_value
                .load(std::sync::atomic::Ordering::Acquire);
            if v.is_null() {
                out.push(PENDING_TASK);
            } else {
                return contents(v, out, budget);
            }
        } else if tag == LeanRef {
            return contents((*(new as *mut lean_ref_object)).m_value, out, budget);
        } else if tag == LeanClosure {
            // By arity and fixed arguments, not by function: a port's lambdas are its own
            // functions, not the compiled module's.
            let c = new as *mut lean_closure_object;
            let fixed = (*c).m_num_fixed as usize;
            out.extend([(*c).m_arity as u64, fixed as u64]);
            let args = (*c).m_objs.as_ptr();
            for i in 0..fixed {
                if !contents(*args.add(i), out, budget) {
                    return false;
                }
            }
        } else {
            out.push(new as u64);
        }
    }
    true
}

/// Nodes a value inside a closure, ref or thunk may have to be written by value. Large enough for
/// the parser values a port builds afresh (256 compared their captured parsers by address: 19,546
/// false mismatches in Lean.Parser.Basic), small enough that a captured environment stays by
/// address; digests are memoized per (new, old) pair, so a DAG costs its size.
const CONTENTS_BUDGET: usize = 1 << 16;

/// A value inside a closure, a ref or an evaluated thunk (each run may create its own holder):
/// by value when small (each run builds its own small values), otherwise by address (a large one,
/// such as an environment a closure captures, is the same object in both runs, and walking it
/// per call would cost the whole environment). Small values get their own ids. Charges the nodes
/// visited to `budget`.
unsafe fn contents(v: *mut lean_object, out: &mut Vec<u64>, budget: &mut usize) -> bool {
    if lean_is_scalar(v) {
        out.extend([0, v as u64]);
        return true;
    }
    let mut tmp = Vec::new();
    let mut ids = FxHashMap::default();
    let allowed = CONTENTS_BUDGET.min(*budget);
    let mut b = allowed;
    if unsafe { walk(v, std::ptr::null_mut(), &mut tmp, &mut ids, &mut b) } {
        *budget -= allowed - b;
        out.push(SMALL_CONTENTS);
        out.push(tmp.len() as u64);
        out.extend(tmp);
        true
    } else if allowed < CONTENTS_BUDGET {
        // The enclosing small value is over its own budget.
        false
    } else {
        *budget -= allowed.min(*budget);
        out.extend([LARGE_CONTENTS, v as u64]);
        true
    }
}

const SMALL_CONTENTS: u64 = 0x7a5c_0000_0000_0002;
const LARGE_CONTENTS: u64 = 0x7a5c_0000_0000_0003;

/// What [`serialize_diff`] writes for a task that has not finished.
const PENDING_TASK: u64 = 0x7a5c_0000_0000_0001;

/// The value of a finished task.
unsafe fn finished_task_value(t: *mut lean_object) -> Option<*mut lean_object> {
    let v = unsafe {
        (*lean_to_task(t))
            .m_value
            .load(std::sync::atomic::Ordering::Acquire)
    };
    (!v.is_null()).then_some(v)
}

/// A natural number by value: its 64-bit limbs, least significant first.
unsafe fn write_nat(o: *mut lean_object, out: &mut Vec<u64>) {
    unsafe {
        let mask = lean_uint64_to_nat(u64::MAX);
        let shift = lean_box(64);
        lean_inc(o);
        let mut n = o;
        let mut limbs = Vec::new();
        while !(lean_is_scalar(n) && lean_unbox(n) == 0) {
            let l = lean_nat_land(n, mask);
            limbs.push(lean_uint64_of_nat(l));
            lean_dec(l);
            let next = lean_nat_shiftr(n, shift);
            lean_dec(n);
            n = next;
        }
        lean_dec(n);
        lean_dec(mask);
        out.push(limbs.len() as u64);
        out.extend(limbs);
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
/// value, big numbers and finished tasks by their value; other objects that are not constructors
/// or arrays (closures, thunks,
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

/// How the two serializations of a compared pair see tasks: a task the first one saw still
/// running is written as running by the second too, even if it finished in between (the same
/// task object reached from both results, such as a declaration's `constInfo` in an
/// environment both runs read, must serialize the same way).
enum TaskPass {
    Off,
    Record(FxHashMap<usize, bool>),
    Replay(FxHashMap<usize, bool>),
    /// Every task as running, whatever its state: the digests of a monadic call's states
    /// (see [`with_opaque_tasks`]).
    Opaque,
}

thread_local! {
    static TASK_PASS: std::cell::RefCell<TaskPass> = const { std::cell::RefCell::new(TaskPass::Off) };
}

/// Starts the first serialization of a compared pair (see [`TaskPass`]).
pub fn begin_pair() {
    TASK_PASS.with(|t| *t.borrow_mut() = TaskPass::Record(FxHashMap::default()));
}

/// Switches to the second serialization of the pair.
pub fn second_of_pair() {
    TASK_PASS.with(|t| {
        let mut t = t.borrow_mut();
        if let TaskPass::Record(m) = std::mem::replace(&mut *t, TaskPass::Off) {
            *t = TaskPass::Replay(m);
        }
    });
}

/// Ends the pair.
pub fn end_pair() {
    TASK_PASS.with(|t| *t.borrow_mut() = TaskPass::Off);
}

/// Runs `f` with every task digested as running (never by its value). A monadic call's states
/// hold the tasks it started (a realization's kernel-checking task in the environment): each
/// run starts its own, finishing at a different time, so digesting their values when finished
/// made equal states differ; what the tasks compute shows in the rest of the state.
pub fn with_opaque_tasks<R>(f: impl FnOnce() -> R) -> R {
    let saved = TASK_PASS.with(|t| std::mem::replace(&mut *t.borrow_mut(), TaskPass::Opaque));
    let r = f();
    TASK_PASS.with(|t| *t.borrow_mut() = saved);
    r
}

/// Whether to write task `t` by its value, given the pair's first serialization.
unsafe fn task_finished_for_pair(t: *mut lean_object) -> bool {
    if TASK_PASS.with(|p| matches!(*p.borrow(), TaskPass::Opaque)) {
        return false;
    }
    let now = unsafe { finished_task_value(t) }.is_some();
    TASK_PASS.with(|p| match &mut *p.borrow_mut() {
        TaskPass::Off | TaskPass::Opaque => now,
        TaskPass::Record(m) => {
            m.insert(t as usize, now);
            now
        }
        TaskPass::Replay(m) => match m.get(&(t as usize)) {
            Some(&first) => first && now,
            None => now,
        },
    })
}

#[cfg(test)]
mod structural_tests {
    use super::*;

    /// spec 004 FR2: a monadic call's state digests see every task as running, so two runs
    /// whose tasks finished at different times (or computed through different objects) compare
    /// equal; elsewhere a finished task is digested by its value.
    #[test]
    fn state_digests_see_tasks_as_running() {
        unsafe {
            let t1 = slean_rt::task::lean_task_pure(lean_box(1));
            let t2 = slean_rt::task::lean_task_pure(lean_box(2));
            let s1 = ctor(0, &[t1]);
            let s2 = ctor(0, &[t2]);
            let d = |s| structural(s, std::ptr::null_mut(), &mut FxHashMap::default());
            assert_ne!(d(s1), d(s2), "finished tasks are digested by value");
            assert_eq!(with_opaque_tasks(|| d(s1)), with_opaque_tasks(|| d(s2)));
            lean_dec(s1);
            lean_dec(s2);
        }
    }

    unsafe fn ctor(tag: u32, fields: &[*mut lean_object]) -> *mut lean_object {
        unsafe {
            let c = lean_alloc_ctor(tag, fields.len() as u32, 0);
            for (i, f) in fields.iter().enumerate() {
                lean_ctor_set(c, i as u32, *f);
            }
            c
        }
    }

    unsafe fn digest_of(o: *mut lean_object) -> u64 {
        unsafe { structural(o, std::ptr::null_mut(), &mut FxHashMap::default()) }
    }

    #[test]
    fn sharing_does_not_change_the_digest() {
        unsafe {
            let a = ctor(1, &[lean_box(5)]);
            lean_inc(a);
            let shared = ctor(0, &[a, a]);
            let unshared = ctor(0, &[ctor(1, &[lean_box(5)]), ctor(1, &[lean_box(5)])]);
            let other = ctor(0, &[ctor(1, &[lean_box(5)]), ctor(1, &[lean_box(6)])]);
            let other_tag = ctor(0, &[ctor(1, &[lean_box(5)]), ctor(2, &[lean_box(5)])]);
            assert_eq!(digest_of(shared), digest_of(unshared));
            assert_ne!(digest_of(shared), digest_of(other));
            assert_ne!(digest_of(shared), digest_of(other_tag));
            // Positions holding the old version's own objects digest as such.
            let new = ctor(0, &[a, lean_box(7)]);
            lean_inc(a);
            let old = ctor(0, &[a, lean_box(8)]);
            lean_inc(a);
            let mut memo = FxHashMap::default();
            let d_new = structural(new, old, &mut memo);
            let d_same = structural(new, new, &mut memo);
            assert_ne!(d_new, d_same);
            for o in [shared, unshared, other, other_tag, new, old] {
                lean_dec(o);
            }
        }
    }
}
