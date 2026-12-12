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
    // SAFETY: RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(lean_obj::dynsym::RTLD_DEFAULT, name.as_ptr()) };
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
    /// An `EStateM.Result` (`ok a s` / `error e s`) whose state holds address-keyed containers
    /// each run lays out by its own allocations (spec 025 FR4): only the constructor and its value
    /// or error (field 0) are compared, and Lean's result is kept, its state included.
    EStateValue,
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
                Shape::EStateValue => {
                    let v = lean_ctor_get(r, 0);
                    out.push(mix(
                        lean_ptr_tag(r) as u64,
                        structural(v, std::ptr::null_mut(), &mut memo),
                    ));
                    if full {
                        serialize_diff(v, std::ptr::null_mut(), &mut out, &mut ids);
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

// Typed doors for the C exports of the expression utilities (slean-frontend's `cpp`, on
// export!'s native form), which hold no raw pointer: the arguments are borrowed or owned
// values, and these run the C++ original of the same signature when cross-checking.

/// The shapes of [`object_call_with`] the C exports compare their results by.
pub enum ExportShape<'a> {
    /// The whole result ([`Shape::Full`]).
    Full,
    /// The differences from a borrowed argument the result mostly shares ([`Shape::DiffFrom`]).
    DiffFrom(&'a lean_obj::Obj),
    /// An `Option` of an existing object, by address ([`Shape::OptionByAddress`]).
    OptionByAddress,
}

fn raw_args(args: &[&lean_obj::Obj]) -> Vec<*mut lean_object> {
    args.iter().map(|a| lean_obj::ffi::as_raw(*a)).collect()
}

/// Calls the C++ original of `symbol` on borrowed object arguments, for an object result.
///
/// # Safety
/// The original takes exactly `args.len()` borrowed objects and returns an owned object; the
/// arguments stay alive for the call.
unsafe fn call_borrowed(symbol: &str, args: &[*mut lean_object]) -> Option<*mut lean_object> {
    type O = *mut lean_object;
    // SAFETY: the caller's contract gives each function pointer type.
    unsafe {
        match *args {
            [a] => original::<unsafe extern "C" fn(O) -> O>(symbol).map(|f| f(a)),
            [a, b] => original::<unsafe extern "C" fn(O, O) -> O>(symbol).map(|f| f(a, b)),
            [a, b, c] => original::<unsafe extern "C" fn(O, O, O) -> O>(symbol).map(|f| f(a, b, c)),
            [a, b, c, d] => {
                original::<unsafe extern "C" fn(O, O, O, O) -> O>(symbol).map(|f| f(a, b, c, d))
            }
            _ => unreachable!("the C exports take one to four objects"),
        }
    }
}

/// [`object_call_with`] for a C export whose arguments `args` are all borrowed objects, like its
/// C++ original's, and whose result is an owned object: `rust` alone unless cross-checking.
pub fn borrowed_object_call<R: lean_obj::Value>(
    symbol: &str,
    shape: ExportShape,
    args: &[&lean_obj::Obj],
    rust: impl FnOnce() -> R,
) -> R {
    if !enabled() {
        return rust();
    }
    let raw = raw_args(args);
    let shape = match shape {
        ExportShape::Full => Shape::Full,
        ExportShape::DiffFrom(o) => Shape::DiffFrom(lean_obj::ffi::as_raw(o)),
        ExportShape::OptionByAddress => Shape::OptionByAddress,
    };
    let r = object_call_with(
        symbol,
        shape,
        || lean_obj::ffi::into_raw(rust()),
        // SAFETY: the export's original has its signature; `args` outlive the call.
        || unsafe { call_borrowed(symbol, &raw) },
    );
    // SAFETY: `object_call_with` returns the owned result of `rust`.
    unsafe { lean_obj::ffi::from_raw(r) }
}

/// [`scalar_call`] for a C export of two borrowed objects returning a `Bool`, like its C++
/// original: `rust` alone unless cross-checking.
pub fn borrowed_bool_call(
    symbol: &str,
    a: &lean_obj::Obj,
    b: &lean_obj::Obj,
    rust: impl FnOnce() -> bool,
) -> bool {
    if !enabled() {
        return rust();
    }
    let (a, b) = (lean_obj::ffi::as_raw(a), lean_obj::ffi::as_raw(b));
    type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;
    scalar_call(
        symbol,
        || rust() as u8,
        // SAFETY: the original takes two borrowed objects and returns a `Bool`.
        || unsafe { original::<F>(symbol).map(|f| f(a, b)) },
    ) != 0
}

/// [`object_call_diff`] for a C export of two owned arguments returning a pair `(a', b')` that
/// mostly shares them (`instantiateMVars`): every run gets its own references, so none of them
/// may update an argument in place; `rust` alone, consuming them, unless cross-checking.
pub fn owned_pair_call<A: lean_obj::Value, B: lean_obj::Value>(
    symbol: &str,
    a: A,
    b: B,
    rust: impl Fn(A, B) -> lean_obj::Obj,
) -> lean_obj::Obj {
    if !enabled() {
        return rust(a, b);
    }
    let olds = [lean_obj::ffi::as_raw(&a), lean_obj::ffi::as_raw(&b)];
    type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
    let r = object_call_diff(
        symbol,
        &olds,
        || lean_obj::ffi::into_raw(rust(a.clone(), b.clone())),
        // SAFETY: the original consumes two objects and returns an owned pair.
        || unsafe {
            original::<F>(symbol).map(|f| {
                f(
                    lean_obj::ffi::into_raw(a.clone()),
                    lean_obj::ffi::into_raw(b.clone()),
                )
            })
        },
    );
    drop((a, b));
    // SAFETY: `object_call_diff` returns the owned result of `rust`.
    unsafe { lean_obj::ffi::from_raw(r) }
}

/// Checks `Level.mkData`'s export (`lean_level_mk_data`, `depth` borrowed) against its original.
pub fn check_level_mk_data(h: u64, depth: &lean_obj::Obj, has_mvar: u8, has_param: u8, r: u64) {
    if !enabled() {
        return;
    }
    type F = unsafe extern "C" fn(u64, *mut lean_object, u8, u8) -> u64;
    let d = lean_obj::ffi::as_raw(depth);
    // SAFETY: the original's signature; `depth` borrowed.
    if let Some(c) =
        unsafe { original::<F>("lean_level_mk_data").map(|f| f(h, d, has_mvar, has_param)) }
    {
        check(
            "lean_level_mk_data",
            format_args!("{h:#x}, {d:p}, {has_mvar}, {has_param}"),
            r,
            c,
        );
    }
}

/// Checks `Expr.mkData`'s export (`lean_expr_mk_data`, `bvar_range` borrowed) against its
/// original.
#[allow(clippy::too_many_arguments)]
pub fn check_expr_mk_data(
    hash: u64,
    bvar_range: &lean_obj::Obj,
    approx_depth: u32,
    has_fvar: u8,
    has_expr_mvar: u8,
    has_level_mvar: u8,
    has_level_param: u8,
    r: u64,
) {
    if !enabled() {
        return;
    }
    type F = unsafe extern "C" fn(u64, *mut lean_object, u32, u8, u8, u8, u8) -> u64;
    let b = lean_obj::ffi::as_raw(bvar_range);
    // SAFETY: the original's signature; `bvar_range` borrowed.
    let c = unsafe {
        original::<F>("lean_expr_mk_data").map(|f| {
            f(
                hash,
                b,
                approx_depth,
                has_fvar,
                has_expr_mvar,
                has_level_mvar,
                has_level_param,
            )
        })
    };
    if let Some(c) = c {
        check(
            "lean_expr_mk_data",
            format_args!(
                "{hash:#x}, {b:p}, {approx_depth}, {has_fvar}, {has_expr_mvar}, {has_level_mvar}, {has_level_param}"
            ),
            r,
            c,
        );
    }
}

/// Checks `Expr.mkAppData`'s export (`lean_expr_mk_app_data`) against its original.
pub fn check_expr_mk_app_data(f_data: u64, a_data: u64, r: u64) {
    if !enabled() {
        return;
    }
    type F = unsafe extern "C" fn(u64, u64) -> u64;
    // SAFETY: the original's signature (two scalars).
    if let Some(c) = unsafe { original::<F>("lean_expr_mk_app_data").map(|f| f(f_data, a_data)) } {
        check(
            "lean_expr_mk_app_data",
            format_args!("{f_data:#x}, {a_data:#x}"),
            r,
            c,
        );
    }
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

/// Objects of at most this many nodes are digested by content even where they are the old
/// version's own (see [`digest`]).
const SMALL_SHARED_NODES: usize = 16;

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
    if memo.is_empty() {
        IMPURE.with(|s| s.borrow_mut().clear());
    }
    unsafe { digest(new, old, memo, &mut budget) }.unwrap_or(0)
}

thread_local! {
    /// Content digests of persistent data (reference count 0: compacted-region objects and
    /// objects marked persistent, such as an imported environment), by address. Such objects are
    /// never mutated or freed, so their digests hold for the whole process: a check whose values
    /// reach an environment digests its imported part once, not at every call (spec 002 FR10).
    /// Cached: subgraphs of at least [`CACHED_MIN_NODES`] nodes rooted at pure data
    /// (constructors, arrays, strings, numbers, scalar arrays) that reaches no thunk, task or
    /// ref, whose contents change as they run, and closures (a persistent closure never
    /// changes). Per thread: a lookup happens at every persistent node a walk visits, and a lock
    /// there cost more than the walk itself.
    static PERSISTENT_DIGESTS: std::cell::RefCell<FxHashMap<usize, u64>> =
        std::cell::RefCell::new(FxHashMap::default());
    /// Content digests of heap data, cached the same way: each object is held by a reference of
    /// ours while its entry lives, so its address is not reused and Lean code, seeing it shared,
    /// never updates it in place. A check whose values reach the current environment or
    /// context (`Info.updateContext?`, an error message's context) digests their unchanged parts
    /// once, not at every call.
    static HEAP_DIGESTS: std::cell::RefCell<FxHashMap<usize, u64>> =
        std::cell::RefCell::new(FxHashMap::default());
}

/// At most this many retained heap digests per thread; then all are released.
const HEAP_DIGESTS_MAX: usize = 1 << 14;

/// The cache key of `o`: its address, whether tasks digest as running (bit 0; objects are
/// aligned) and whether closures digest by arity (bit 1), since a subgraph holding a task or a
/// closure digests differently in those modes.
fn cache_key(o: *mut lean_object) -> usize {
    o as usize | opaque_tasks() as usize | (closures_by_arity() as usize) << 1
}

thread_local! {
    /// Whether every closure digests by its remaining arity only (see [`pair_closure_mode`]).
    static CLOSURES_BY_ARITY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether a digest since the last [`pair_closure_mode`] reset reached a Rust closure.
    static SAW_RUST_CLOSURE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn closures_by_arity() -> bool {
    CLOSURES_BY_ARITY.with(|c| c.get())
}

/// Closures in a compared pair (spec 002 FR14): a Rust closure (`Closure::from_fn`, a port's
/// `MessageData.ofLazyM`) where the original has a compiled Lean lambda digests by arity only,
/// and then so does every closure of the pair. `PairClosures::Start` before the port's digests
/// resets; `Check` after them says whether they reached a Rust closure (then the caller redoes
/// them, and does Lean's, in that mode); `End` after Lean's resets.
pub fn pair_closure_mode(step: PairClosures) -> bool {
    match step {
        PairClosures::Start => {
            SAW_RUST_CLOSURE.with(|s| s.set(false));
            CLOSURES_BY_ARITY.with(|c| c.set(false));
            false
        }
        PairClosures::Check => {
            let saw = SAW_RUST_CLOSURE.with(|s| s.get());
            if saw {
                CLOSURES_BY_ARITY.with(|c| c.set(true));
            }
            saw
        }
        PairClosures::End => {
            CLOSURES_BY_ARITY.with(|c| c.set(false));
            false
        }
    }
}

/// The steps of [`pair_closure_mode`].
pub enum PairClosures {
    Start,
    Check,
    End,
}

/// Whether tasks digest as running here (see [`with_opaque_tasks`]).
fn opaque_tasks() -> bool {
    TASK_PASS.with(|p| matches!(*p.borrow(), TaskPass::Opaque))
}

/// Caches the digest of heap object `o`, holding a reference to it (see [`HEAP_DIGESTS`]).
fn cache_heap_digest(o: *mut lean_object, h: u64) {
    HEAP_DIGESTS.with(|c| {
        let mut c = c.borrow_mut();
        let release: Vec<usize> = if c.len() >= HEAP_DIGESTS_MAX {
            c.drain().map(|(k, _)| k & !3).collect()
        } else {
            Vec::new()
        };
        let new = c.insert(cache_key(o), h).is_none();
        // SAFETY: each released key is an object we held a reference to (taken here when its
        // entry was inserted); `o` is a live object (the walk visits it), whose new reference is
        // released when the cache is cleared.
        unsafe {
            for k in release {
                lean_dec(k as *mut lean_object);
            }
            if new {
                lean_inc(o);
            }
        }
    });
}

/// At most this many cached persistent digests per thread (about 160 MB).
const PERSISTENT_DIGESTS_MAX: usize = 1 << 23;

/// The smallest subgraph whose digest is cached. An imported environment is some 50M nodes: caching
/// every subgraph of 16 filled the cache a tenth of the way through, and every later digest walked
/// the rest (128M visits per SynthInstance error, whose message holds the environment).
const CACHED_MIN_NODES: u64 = 256;

thread_local! {
    /// Nodes [`digest`] visited on this thread (for the cost tests).
    static VISITS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Whether the subgraph being digested reaches a thunk, task or ref (see [`Taint`]).
    static TAINT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The nodes of the current walk found to reach a thunk, task or ref, for memo hits.
    static IMPURE: std::cell::RefCell<crate::fx::FxHashSet<usize>> = std::cell::RefCell::new(Default::default());
}

/// Restores the enclosing node's taint when a node's digest ends (returned or abandoned):
/// the enclosing node reaches what this one reaches.
struct Taint {
    outer: bool,
}

impl Drop for Taint {
    fn drop(&mut self) {
        TAINT.with(|t| t.set(t.get() || self.outer));
    }
}

/// Nodes digested on this thread so far.
pub fn digest_visits() -> u64 {
    VISITS.with(|v| v.get())
}

/// Whether an object of kind `tag` is data whose content digest can be cached: a constructor,
/// an array, a string, a big number or a scalar array.
fn is_data(tag: u8) -> bool {
    tag <= LeanMaxCtorTag
        || tag == LeanArray
        || tag == LeanString
        || tag == LeanMPZ
        || tag == LeanScalarArray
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
    VISITS.with(|v| v.set(v.get() + 1));
    if new == old {
        // A small object is digested by its content even when it is the old version's own, as a
        // fresh equal one is (a port building `#[]` where Lean reuses a closed term): sharing
        // never changes a digest. Larger shared parts stay one marker, so the cost is the change.
        if lean_is_scalar(new) {
            return Some(mix(1, new as u64));
        }
        {
            let mut b = SMALL_SHARED_NODES;
            let small =
                unsafe { digest(new, std::ptr::null_mut(), &mut FxHashMap::default(), &mut b) };
            if let Some(h) = small {
                return Some(h);
            }
        }
        return Some(SAME_AS_OLD);
    }
    if lean_is_scalar(new) {
        return Some(mix(1, new as u64));
    }
    // Digests are cached per (new, old) pair, so a DAG costs its size whether or not it is
    // compared with an old version (unfolding shared subterms made checks of calls that add
    // declarations take minutes).
    if let Some(h) = memo.get(&(new as usize, old as usize)) {
        if IMPURE.with(|s| s.borrow().contains(&(new as usize))) {
            TAINT.with(|t| t.set(true));
        }
        return Some(*h);
    }
    // Persistent data is digested once per process (see [`PERSISTENT_DIGESTS`]): only for
    // content digests (no old version) of unbounded walks, so budgeted walks (the contents of
    // closures, refs and thunks) cost what they always did.
    let (cacheable, persistent) = unsafe {
        let c = old.is_null()
            && *budget > usize::MAX / 2
            && (is_data(lean_ptr_tag(new)) || lean_ptr_tag(new) == LeanClosure);
        (c, c && lean_is_persistent(new))
    };
    if cacheable {
        let key = cache_key(new);
        let hit = if persistent {
            PERSISTENT_DIGESTS.with(|c| c.borrow().get(&key).copied())
        } else {
            HEAP_DIGESTS.with(|c| c.borrow().get(&key).copied())
        };
        if let Some(h) = hit {
            memo.insert((new as usize, 0), h);
            return Some(h);
        }
    }
    let visits0 = VISITS.with(|v| v.get());
    let taint = Taint {
        outer: TAINT.with(|t| t.replace(false)),
    };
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
        } else if tag == LeanPromise {
            // A promise (an `IO.CancelToken`'s, a snapshot's) is resolved by timing, like a task
            // that runs: each run makes its own, so its address would differ (spec 002 FR11).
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
            h = mix(
                h,
                shared_digest(new, || {
                    let v = (*(new as *mut lean_thunk_object))
                        .m_value
                        .load(std::sync::atomic::Ordering::Acquire);
                    if v.is_null() {
                        Some(PENDING_TASK)
                    } else {
                        contents_digest(v, memo, budget)
                    }
                })?,
            );
        } else if tag == LeanRef {
            h = mix(
                h,
                shared_digest(new, || {
                    contents_digest((*(new as *mut lean_ref_object)).m_value, memo, budget)
                })?,
            );
        } else if tag == LeanClosure {
            let c = new as *mut lean_closure_object;
            let fixed = (*c).m_num_fixed as usize;
            let rust =
                lean_obj::closure::is_rust_closure(lean_obj::ffi::borrow::<lean_obj::Obj>(&new));
            if rust {
                SAW_RUST_CLOSURE.with(|s| s.set(true));
            }
            if rust || closures_by_arity() {
                // By its remaining arity only (spec 002 FR14).
                h = mix(mix(h, CLOSURE_BY_ARITY), (*c).m_arity as u64 - fixed as u64);
            } else {
                h = mix(mix(h, (*c).m_arity as u64), fixed as u64);
                let args = (*c).m_objs.as_ptr();
                for i in 0..fixed {
                    h = mix(h, contents_digest(*args.add(i), memo, budget)?);
                }
            }
        } else {
            h = mix(h, new as u64);
        }
        // A persistent closure never changes (its function and fixed arguments are fixed): what
        // its arguments reach does not taint it.
        // A task digests as running in opaque mode, whatever it does meanwhile.
        let impure = if tag == LeanThunk || tag == LeanRef || (tag == LeanTask && !opaque_tasks()) {
            true
        } else if tag == LeanClosure {
            false
        } else {
            TAINT.with(|t| t.get())
        };
        TAINT.with(|t| t.set(impure));
        if impure {
            IMPURE.with(|s| s.borrow_mut().insert(new as usize));
        }
        let cost = VISITS.with(|v| v.get()) - visits0;
        if cacheable && !impure && cost >= CACHED_MIN_NODES {
            if persistent {
                PERSISTENT_DIGESTS.with(|c| {
                    let mut c = c.borrow_mut();
                    if c.len() < PERSISTENT_DIGESTS_MAX {
                        c.insert(cache_key(new), h);
                    }
                });
            } else {
                cache_heap_digest(new, h);
            }
        }
        h
    };
    drop(taint);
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
    // SAFETY: `v` is a live object (a closure's fixed argument, a ref's or forced thunk's value).
    // `large` is computed only when the bounded digest ran out at the full budget: a large value
    // by address only when it is persistent (imported data both runs share); otherwise by value,
    // unbounded: each run can build its own (the environment after the call's declaration,
    // captured by an attribute's closure), and the persistent parts inside are digested once per
    // process (spec 002 FR14).
    let (small, large) = unsafe {
        let small = digest(v, std::ptr::null_mut(), memo, &mut b);
        let large = if small.is_none() && allowed >= CONTENTS_BUDGET {
            if lean_is_persistent(v) {
                Some(v as u64)
            } else {
                let mut unbounded = usize::MAX;
                Some(digest(v, std::ptr::null_mut(), memo, &mut unbounded).unwrap_or(v as u64))
            }
        } else {
            None
        };
        (small, large)
    };
    match small {
        Some(h) => {
            *budget -= allowed - b;
            Some(mix(SMALL_CONTENTS, h))
        }
        None if allowed < CONTENTS_BUDGET => None,
        None => {
            *budget -= allowed.min(*budget);
            large.map(|h| mix(LARGE_CONTENTS, h))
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
        } else if tag == LeanPromise {
            // A promise, resolved by timing like a running task (see `digest`).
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

/// What a closure digested by arity writes before its remaining arity (spec 002 FR14).
const CLOSURE_BY_ARITY: u64 = 0x7a5c_0000_0000_0004;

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
    SHARED_PASS.with(|s| *s.borrow_mut() = SharedPass::Record(FxHashMap::default()));
}

/// Switches to the second serialization of the pair.
pub fn second_of_pair() {
    TASK_PASS.with(|t| {
        let mut t = t.borrow_mut();
        if let TaskPass::Record(m) = std::mem::replace(&mut *t, TaskPass::Off) {
            *t = TaskPass::Replay(m);
        }
    });
    SHARED_PASS.with(|s| {
        let mut s = s.borrow_mut();
        if let SharedPass::Record(m) = std::mem::replace(&mut *s, SharedPass::Off) {
            *s = SharedPass::Replay(m);
        }
    });
}

/// Ends the pair.
pub fn end_pair() {
    TASK_PASS.with(|t| *t.borrow_mut() = TaskPass::Off);
    SHARED_PASS.with(|s| *s.borrow_mut() = SharedPass::Off);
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

/// Runs `f` with every finished task digested by its value (running ones as running), outside any
/// pair's record or replay: what [`with_opaque_tasks`] hides.
pub fn with_value_tasks<R>(f: impl FnOnce() -> R) -> R {
    let saved = TASK_PASS.with(|t| std::mem::replace(&mut *t.borrow_mut(), TaskPass::Off));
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

    /// A binary tree of constructors of depth `d` with leaves `box(leaf)`: 2^(d+1) - 1 nodes.
    #[allow(unsafe_op_in_unsafe_fn)]
    unsafe fn tree(d: u32, leaf: usize) -> *mut lean_object {
        if d == 0 {
            return ctor(1, &[lean_box(leaf)]);
        }
        ctor(0, &[tree(d - 1, leaf), tree(d - 1, leaf)])
    }

    /// `t` with its leftmost leaf replaced: new nodes on the path, the rest shared with `t`.
    #[allow(unsafe_op_in_unsafe_fn)]
    unsafe fn replace_leftmost(t: *mut lean_object, d: u32) -> *mut lean_object {
        if d == 0 {
            return ctor(1, &[lean_box(9)]);
        }
        let r = lean_ctor_get(t, 1);
        lean_inc(r);
        ctor(0, &[replace_leftmost(lean_ctor_get(t, 0), d - 1), r])
    }

    /// `t` with its leftmost leaf replaced by `leaf` (owned).
    #[allow(unsafe_op_in_unsafe_fn)]
    unsafe fn with_leftmost(
        t: *mut lean_object,
        d: u32,
        leaf: *mut lean_object,
    ) -> *mut lean_object {
        if d == 0 {
            return leaf;
        }
        let r = lean_ctor_get(t, 1);
        lean_inc(r);
        ctor(0, &[with_leftmost(lean_ctor_get(t, 0), d - 1, leaf), r])
    }

    /// spec 002 FR10: checks cost the change. A content digest of persistent data walks it once
    /// per process (and equals the digest of equal heap data); a state's digest against the
    /// version the call started from visits only the changed path.
    #[test]
    fn digests_cost_the_change() {
        unsafe {
            let fresh = || FxHashMap::default();
            let p = tree(12, 5);
            lean_mark_persistent(p);
            let v0 = digest_visits();
            let d1 = structural(p, std::ptr::null_mut(), &mut fresh());
            let v1 = digest_visits();
            let d2 = structural(p, std::ptr::null_mut(), &mut fresh());
            let v2 = digest_visits();
            assert_eq!(d1, d2);
            assert!(
                v1 - v0 >= 8191,
                "the first walk visits every node ({})",
                v1 - v0
            );
            assert_eq!(v2 - v1, 1, "the second is one lookup");
            let h = tree(12, 5);
            assert_eq!(
                structural(h, std::ptr::null_mut(), &mut fresh()),
                d1,
                "persistence does not change the digest"
            );
            let new = replace_leftmost(h, 12);
            let v3 = digest_visits();
            let changed = structural(new, h, &mut fresh());
            let v4 = digest_visits();
            assert!(
                v4 - v3 <= 13 * (SMALL_SHARED_NODES as u64 + 2) + 2,
                "the changed path only, and a bounded look at each shared sibling ({} nodes)",
                v4 - v3
            );
            assert_ne!(changed, structural(h, h, &mut fresh()));
            // A small object digests by content even where it is the old version's own: a
            // fresh, equal `#[]` digests as the reused one (sharing never changes a digest).
            let empty = lean_mk_empty_array();
            lean_inc(empty);
            lean_inc(h);
            let old2 = ctor(0, &[empty, h]);
            lean_inc(empty);
            lean_inc(h);
            let reused = ctor(0, &[empty, h]);
            lean_inc(h);
            let fresh_empty = ctor(0, &[lean_mk_empty_array(), h]);
            assert_eq!(
                structural(reused, old2, &mut fresh()),
                structural(fresh_empty, old2, &mut fresh())
            );
            lean_dec(empty);
            for o in [old2, reused, fresh_empty] {
                lean_dec(o);
            }
            lean_dec(new);
            lean_dec(h);
            // Persistent data reaching a thunk, task or ref is walked at every digest (its contents
            // can change), while the pure subgraphs beside it stay cached: the second digest visits
            // the path to the task and its siblings (the small ones in full), not the tree.
            let fresh = || FxHashMap::default();
            let t = tree(12, 6);
            let p = with_leftmost(t, 12, lean_task_pure(lean_box(7)));
            lean_dec(t);
            lean_mark_persistent(p);
            let v0 = digest_visits();
            let d1 = structural(p, std::ptr::null_mut(), &mut fresh());
            let v1 = digest_visits();
            let d2 = structural(p, std::ptr::null_mut(), &mut fresh());
            let v2 = digest_visits();
            assert_eq!(d1, d2);
            assert!(
                v1 - v0 >= 8191,
                "the first walk visits every node ({})",
                v1 - v0
            );
            assert!(v2 - v1 > 1, "the path to the task is walked again");
            assert!(
                v2 - v1 < 2 * CACHED_MIN_NODES + 2 * 13,
                "only that path, its cached siblings and the small ones in full ({} nodes)",
                v2 - v1
            );
            // Heap data is cached too, while we hold it: a second content digest of the same tree
            // is one lookup, and the tree is no longer exclusive (Lean code copies it rather
            // than updating it in place).
            let heap = tree(9, 1);
            let v5 = digest_visits();
            let d1 = structural(heap, std::ptr::null_mut(), &mut fresh());
            let v6 = digest_visits();
            let d2 = structural(heap, std::ptr::null_mut(), &mut fresh());
            let v7 = digest_visits();
            assert_eq!(d1, d2);
            assert!(v6 - v5 >= 1023, "the first digest walks the tree");
            assert!(v7 - v6 <= 2, "the second is a lookup ({} nodes)", v7 - v6);
            assert!(!lean_is_exclusive(heap));
            lean_dec(heap);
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

    /// The content digest of `o` (in the callers' unsafe blocks).
    macro_rules! digest_of {
        ($o:expr) => {
            structural($o, std::ptr::null_mut(), &mut FxHashMap::default())
        };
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
            assert_eq!(digest_of!(shared), digest_of!(unshared));
            assert_ne!(digest_of!(shared), digest_of!(other));
            assert_ne!(digest_of!(shared), digest_of!(other_tag));
            // Large positions holding the old version's own objects digest as such (one marker).
            let big = tree(6, 1);
            lean_inc(big);
            let new = ctor(0, &[big, lean_box(7)]);
            let old = ctor(0, &[big, lean_box(8)]);
            let mut memo = FxHashMap::default();
            let d_new = structural(new, old, &mut memo);
            let d_same = structural(new, new, &mut memo);
            assert_ne!(d_new, d_same);
            // A small one digests by content, as a fresh equal one does (a port building `#[]`
            // where Lean reuses a closed term): sharing never changes a digest.
            let small_new = ctor(0, &[a, lean_box(7)]);
            lean_inc(a);
            let small_old = ctor(0, &[a, lean_box(8)]);
            lean_inc(a);
            let small_fresh = ctor(0, &[ctor(1, &[lean_box(5)]), lean_box(7)]);
            assert_eq!(
                structural(small_new, small_old, &mut FxHashMap::default()),
                structural(small_fresh, small_old, &mut FxHashMap::default())
            );
            for o in [
                shared,
                unshared,
                other,
                other_tag,
                new,
                old,
                small_new,
                small_old,
                small_fresh,
            ] {
                lean_dec(o);
            }
            // spec 004 FR2: a monadic call's state digests see every task as running, so two
            // runs whose tasks finished at different times (or computed through different
            // objects) compare equal; elsewhere a finished task is digested by its value.
            let t1 = slean_rt::task::lean_task_pure(lean_box(1));
            let t2 = slean_rt::task::lean_task_pure(lean_box(2));
            let s1 = ctor(0, &[t1]);
            let s2 = ctor(0, &[t2]);
            let d = |s| structural(s, std::ptr::null_mut(), &mut FxHashMap::default());
            assert_ne!(d(s1), d(s2), "finished tasks are digested by value");
            assert_eq!(with_opaque_tasks(|| d(s1)), with_opaque_tasks(|| d(s2)));
            lean_dec(s1);
            lean_dec(s2);
            // spec 002 FR11: a pure call's results are digested the same way, so a task each run
            // made (`env.checked.map`) compares equal whether it finished in time or not.
            slean_rt::task::lean_init_task_manager();
            let pending = slean_rt::task::lean_io_promise_new();
            let pending_task = slean_rt::task::lean_io_promise_result_opt(pending);
            let finished_task = slean_rt::task::lean_task_pure(lean_box(3));
            let p1 = ctor(0, &[pending_task]);
            let p2 = ctor(0, &[finished_task]);
            assert_ne!(d(p1), d(p2), "a finished task is digested by its value");
            assert_eq!(with_opaque_tasks(|| d(p1)), with_opaque_tasks(|| d(p2)));
            lean_dec(p1);
            lean_dec(p2);
            lean_dec(pending);
            // spec 002 FR14: a Rust closure where the original has a compiled lambda: the pair's
            // closures digest by remaining arity; two compiled closures still by contents.
            unsafe extern "C" fn never(
                _: *mut lean_object,
                _: *mut lean_object,
            ) -> *mut lean_object {
                unreachable!()
            }
            let lam = |x: usize| {
                let c = lean_alloc_closure(never as *mut core::ffi::c_void, 2, 1);
                lean_closure_set(c, 0, lean_box(x));
                ctor(0, &[c])
            };
            let f = lean_obj::closure::Closure::from_fn(1, |a| a[0].clone());
            let rust = ctor(0, &[lean_obj::ffi::into_raw(f)]);
            let (lam5, lam6) = (lam(5), lam(6));
            assert_ne!(d(lam5), d(lam6), "compiled closures by contents");
            pair_closure_mode(PairClosures::Start);
            let _ = d(rust);
            assert!(
                pair_closure_mode(PairClosures::Check),
                "the port's value has a Rust closure"
            );
            assert_eq!(d(rust), d(lam5), "both by arity in that pair");
            pair_closure_mode(PairClosures::End);
            assert_ne!(d(lam5), d(lam6), "contents again after the pair");
            for o in [rust, lam5, lam6] {
                lean_dec(o);
            }
            // spec 002 FR14: a large value a closure captures (past the contents budget) digests
            // by value unless it is persistent: each run can build its own, and equal ones,
            // built separately, digest equal.
            let big_lam = |leaf: usize| {
                let c = lean_alloc_closure(never as *mut core::ffi::c_void, 2, 1);
                lean_closure_set(c, 0, tree(17, leaf));
                ctor(0, &[c])
            };
            let (big1, big1_again, big2) = (big_lam(1), big_lam(1), big_lam(2));
            assert_eq!(
                d(big1),
                d(big1_again),
                "equal large captures, built separately"
            );
            assert_ne!(d(big1), d(big2), "different large captures");
            for o in [big1, big1_again, big2] {
                lean_dec(o);
            }
            // spec 002 FR11: promises (an `IO.CancelToken`'s: each run makes its own) digest as
            // running, not by address.
            let pr1 = slean_rt::task::lean_io_promise_new();
            let pr2 = slean_rt::task::lean_io_promise_new();
            assert_eq!(d(pr1), d(pr2));
            assert_eq!(serialize(pr1), serialize(pr2));
            lean_dec(pr1);
            lean_dec(pr2);
        }
    }
}

/// How the two digests of a compared pair see refs and thunks: a ref or thunk the first digest
/// reached is digested the same way by the second when it reaches the same object (both results
/// share it, e.g. an environment's realization map, which other threads fill meanwhile); refs and
/// thunks each run made itself are digested by their contents (spec 002 FR11).
enum SharedPass {
    Off,
    Record(FxHashMap<usize, u64>),
    Replay(FxHashMap<usize, u64>),
}

thread_local! {
    static SHARED_PASS: std::cell::RefCell<SharedPass> =
        const { std::cell::RefCell::new(SharedPass::Off) };
}

/// The digest of ref or thunk `o`'s contents (`compute`), as the pair's first digest saw it.
fn shared_digest(o: *mut lean_object, compute: impl FnOnce() -> Option<u64>) -> Option<u64> {
    let replayed = SHARED_PASS.with(|s| match &*s.borrow() {
        SharedPass::Replay(m) => m.get(&(o as usize)).copied(),
        _ => None,
    });
    if let Some(h) = replayed {
        return Some(h);
    }
    let h = compute()?;
    SHARED_PASS.with(|s| {
        if let SharedPass::Record(m) = &mut *s.borrow_mut() {
            m.insert(o as usize, h);
        }
    });
    Some(h)
}
