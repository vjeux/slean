//! The switches of the Rust port (PORTING.md, "How a port plugs in"): which ported modules are
//! in use, which are cross-checked against the compiled Lean originals, and where mismatches
//! are logged. A ported module defines every global symbol of Lean's compiled module;
//! `cargo xtask slean` keeps the original linked with its symbols renamed `slean_lean_<sym>`.
//!
//! - `SLEAN_RUST=<modules|all|none>` (comma-separated module names; default `all`): the ports
//!   in use. A disabled port forwards every entry point to the original.
//! - `SLEAN_RUST_CHECK=<modules|all>`: run the original and the port at every call of those
//!   modules' entry points, compare results and heartbeats, and keep the original's result, so
//!   the output never changes.
//! - `SLEAN_RUST_CHECK_LOG=<file>`: where mismatches go, one JSON line each (default stderr).

use crate::abi::{heartbeats, set_heartbeats};
use crate::crosscheck::Shape;
use slean_rt::lean::*;
use std::ffi::{CString, c_char, c_void};
use std::io::Write;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// A module set from an environment variable: `None` when unset.
enum Set {
    All,
    Some(Vec<String>),
}

fn parse(var: &str) -> Option<Set> {
    let v = std::env::var(var).ok()?;
    let v = v.trim();
    if v == "all" {
        return Some(Set::All);
    }
    if v == "none" || v.is_empty() {
        return Some(Set::Some(Vec::new()));
    }
    Some(Set::Some(
        v.split(',').map(|s| s.trim().to_string()).collect(),
    ))
}

fn contains(set: &Set, module: &str) -> bool {
    match set {
        Set::All => true,
        Set::Some(v) => v.iter().any(|m| m == module),
    }
}

/// Whether the port of `module` is in use (`SLEAN_RUST`, default: every port).
pub fn enabled(module: &str) -> bool {
    static SET: OnceLock<Option<Set>> = OnceLock::new();
    match SET.get_or_init(|| parse("SLEAN_RUST")) {
        None => true,
        Some(set) => contains(set, module),
    }
}

/// Whether calls of `module`'s entry points are cross-checked (`SLEAN_RUST_CHECK`).
pub fn checked(module: &str) -> bool {
    static SET: OnceLock<Option<Set>> = OnceLock::new();
    match SET.get_or_init(|| parse("SLEAN_RUST_CHECK")) {
        None => false,
        Some(set) => contains(set, module),
    }
}

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// The compiled Lean original of a ported entry point (`slean_lean_<symbol>`). Aborts when the
/// binary lacks it.
///
/// # Safety
/// `F` must be the `extern "C"` function pointer type of the symbol.
pub unsafe fn original<F: Copy>(symbol: &str) -> F {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let name = CString::new(format!("slean_lean_{symbol}")).unwrap();
    // SAFETY: RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
    if p.is_null() {
        eprintln!("slean: the original of {symbol} (slean_lean_{symbol}) is not linked");
        std::process::abort();
    }
    unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) }
}

static CALLS: AtomicU64 = AtomicU64::new(0);

/// Modules whose code never runs under a heartbeat budget (Lake outside `Lake.DSL`, the server's
/// IO-level code): their ports are written from the Lean source and need not allocate like the
/// compiled code, so their cross-checks compare results and sharing, not heartbeats. Each such
/// port registers its module with [`without_heartbeat_budget`], from its initializer.
static UNBUDGETED: std::sync::Mutex<Vec<&'static str>> = std::sync::Mutex::new(Vec::new());

/// Marks `module`'s code as never running under a heartbeat budget (see [`UNBUDGETED`]).
pub fn without_heartbeat_budget(module: &'static str) {
    let mut m = UNBUDGETED.lock().unwrap();
    if !m.contains(&module) {
        m.push(module);
    }
}

/// Whether cross-checks of `module` compare heartbeats (see [`without_heartbeat_budget`]).
pub fn compares_heartbeats(module: &str) -> bool {
    !UNBUDGETED.lock().unwrap().contains(&module)
}

/// Logs a mismatch to `SLEAN_RUST_CHECK_LOG` (or stderr).
pub fn log_mismatch(module: &str, function: &str, call: u64, expected: &str, actual: &str) {
    let esc = |s: &str| {
        s.replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
    };
    let line = format!(
        "{{\"module\": \"{}\", \"function\": \"{}\", \"call\": {call}, \"expected\": \"{}\", \"actual\": \"{}\"}}\n",
        esc(module),
        esc(function),
        esc(expected),
        esc(actual)
    );
    match std::env::var_os("SLEAN_RUST_CHECK_LOG") {
        Some(path) => {
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
            {
                let _ = f.write_all(line.as_bytes());
            }
        }
        None => eprint!("slean: SLEAN_RUST_CHECK mismatch: {line}"),
    }
}

fn digest(words: &[u64]) -> String {
    // FNV-1a over the serialization: mismatches are reported, not reconstructed.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for w in words {
        h = (h ^ w).wrapping_mul(0x0100_0000_01b3);
    }
    format!("{} words, digest {h:016x}", words.len())
}

/// One entry point of a ported module returning an object (owned). When the module is checked,
/// runs `rust` (which must take its own references to owned arguments) and releases its result,
/// then runs `lean` (the original, on the caller's references), so both start from the same
/// reference counts; compares results by `shape` and heartbeats, logs any difference, and returns
/// the original's result with the heartbeat count of the original alone.
pub fn object(
    module: &str,
    function: &str,
    shape: Shape,
    rust: impl FnOnce() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> *mut lean_object {
    if !checked(module) {
        return rust();
    }
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let h0 = heartbeats();
    let r = rust();
    let h1 = heartbeats();
    // SAFETY: owned results.
    let shape_r = unsafe { shape.of(r) };
    unsafe { lean_dec(r) };
    let h2 = heartbeats();
    let l = lean();
    let h3 = heartbeats();
    let shape_l = unsafe { shape.of(l) };
    if shape_l != shape_r {
        log_mismatch(module, function, call, &digest(&shape_l), &digest(&shape_r));
    }
    if h3 - h2 != h1 - h0 && compares_heartbeats(module) {
        log_mismatch(
            module,
            function,
            call,
            &format!("{} heartbeats", h3 - h2),
            &format!("{} heartbeats", h1 - h0),
        );
    }
    set_heartbeats(h0 + (h3 - h2));
    l
}

/// [`object`] for entry points returning a scalar: the port runs first, then the original.
pub fn scalar<T: PartialEq + std::fmt::Debug>(
    module: &str,
    function: &str,
    rust: impl FnOnce() -> T,
    lean: impl FnOnce() -> T,
) -> T {
    if !checked(module) {
        return rust();
    }
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let h0 = heartbeats();
    let r = rust();
    let h1 = heartbeats();
    let l = lean();
    let h2 = heartbeats();
    if l != r {
        log_mismatch(module, function, call, &format!("{l:?}"), &format!("{r:?}"));
    }
    if h2 - h1 != h1 - h0 && compares_heartbeats(module) {
        log_mismatch(
            module,
            function,
            call,
            &format!("{} heartbeats", h2 - h1),
            &format!("{} heartbeats", h1 - h0),
        );
    }
    set_heartbeats(h0 + (h2 - h1));
    l
}
