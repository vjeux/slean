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

/// The address of the compiled Lean original `slean_lean_<symbol>` (a function or a global).
/// Aborts when the binary lacks it.
///
/// # Safety
/// Only resolves a symbol; using the address is the caller's business.
pub unsafe fn original_addr(symbol: &str) -> usize {
    let name = CString::new(format!("slean_lean_{symbol}")).unwrap();
    // SAFETY: RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
    if p.is_null() {
        eprintln!("slean: the original of {symbol} (slean_lean_{symbol}) is not linked");
        std::process::abort();
    }
    p as usize
}

/// The value of an exported global of the original module (`slean_lean_<symbol>`), for ports
/// that copy the original's globals after its initializers ran. Aborts when it is missing.
///
/// # Safety
/// `T` must be the global's type.
pub unsafe fn original_global_value<T: Copy>(symbol: &str) -> T {
    unsafe { *(original_addr(symbol) as *const T) }
}

/// [`original`], resolved once per call site: `original!(F, "l_sym")` is the compiled Lean
/// original of `l_sym` as a function pointer of type `F`.
#[macro_export]
macro_rules! original {
    ($ty:ty, $sym:expr) => {{
        static P: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        // SAFETY: resolving only.
        let p = *P.get_or_init(|| unsafe { $crate::port::original_addr($sym) });
        // SAFETY: `$ty` is the symbol's `extern "C"` function pointer type.
        unsafe { std::mem::transmute::<usize, $ty>(p) }
    }};
}

/// Entry points of a port that still forward to the compiled original, one per line:
/// `forward! { fn l_sym(a0: *mut lean_object, a1: u8) -> *mut lean_object; ... }`. Defines
/// each as a `#[no_mangle]` C function calling the original (resolved once), and `FORWARDED`,
/// their number, for the port's status (`real = required - FORWARDED`).
#[macro_export]
macro_rules! forward {
    ($( fn $name:ident ( $($a:ident : $t:ty),* ) -> $r:ty ; )*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $name($($a: $t),*) -> $r {
                type F = unsafe extern "C" fn($($t),*) -> $r;
                // SAFETY: same signature as the original.
                unsafe { $crate::original!(F, stringify!($name))($($a),*) }
            }
        )*
        /// The entry points that still forward to the original.
        pub const FORWARDED: usize = 0 $(+ { let _ = stringify!($name); 1 })*;
        /// The forwarders, referenced from the binary so the linker keeps them.
        pub fn forwarders() -> Vec<*const ()> {
            vec![$($name as *const ()),*]
        }
    };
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
    // `SLEAN_RUST_CHECK_VERBOSE=1`: the whole serialization, for debugging a port.
    if std::env::var_os("SLEAN_RUST_CHECK_VERBOSE").is_some() {
        return words
            .iter()
            .map(|w| format!("{w:x}"))
            .collect::<Vec<_>>()
            .join(" ");
    }
    // FNV-1a over the serialization: mismatches are reported, not reconstructed.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for w in words {
        h = (h ^ w).wrapping_mul(0x0100_0000_01b3);
    }
    format!("{} words, digest {h:016x}", words.len())
}

/// One entry point of a ported module returning an object (owned); `owned` lists the arguments
/// the entry point consumes. Unchecked, this is `rust()` on the caller's references. When the
/// module is checked, runs `rust` and releases its result, then runs `lean` (the original). Each
/// run gets its own new reference to every owned argument, taken just before it, so both see the
/// same reference counts; the caller's references are released after both. Compares results by
/// `shape` and heartbeats, logs any difference, and returns the original's result with the
/// heartbeat count of the original alone.
pub fn object(
    module: &str,
    function: &str,
    shape: Shape,
    owned: &[*mut lean_object],
    rust: impl FnOnce() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> *mut lean_object {
    if !checked(module) {
        return rust();
    }
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let h0 = heartbeats();
    take_refs(owned);
    let r = rust();
    let h1 = heartbeats();
    // SAFETY: owned results.
    let shape_r = unsafe { shape.of(r) };
    unsafe { lean_dec(r) };
    let h2 = heartbeats();
    take_refs(owned);
    let l = lean();
    let h3 = heartbeats();
    let shape_l = unsafe { shape.of(l) };
    release_refs(owned);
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

/// [`object`] for entry points returning a scalar: the port runs first, then the original, each
/// on its own new references to the `owned` arguments.
pub fn scalar<T: PartialEq + std::fmt::Debug>(
    module: &str,
    function: &str,
    owned: &[*mut lean_object],
    rust: impl FnOnce() -> T,
    lean: impl FnOnce() -> T,
) -> T {
    if !checked(module) {
        return rust();
    }
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let h0 = heartbeats();
    take_refs(owned);
    let r = rust();
    let h1 = heartbeats();
    take_refs(owned);
    let l = lean();
    let h2 = heartbeats();
    release_refs(owned);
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

/// A new reference to each argument (for one run of a checked entry point).
fn take_refs(owned: &[*mut lean_object]) {
    for &a in owned {
        // SAFETY: the caller holds a reference to each owned argument.
        unsafe { lean_inc(a) };
    }
}

/// Releases the caller's references once both runs consumed their own.
fn release_refs(owned: &[*mut lean_object]) {
    for &a in owned {
        // SAFETY: the caller's reference, which the entry point consumes.
        unsafe { lean_dec(a) };
    }
}

/// The value of a ported module's global in the compiled Lean original (`slean_lean_<symbol>`,
/// a `lean_object*` variable), for a disabled port, whose original initializer sets the
/// original's globals rather than the port's. Aborts when the binary lacks it.
pub fn original_global(symbol: &str) -> *mut lean_object {
    let name = CString::new(format!("slean_lean_{symbol}")).unwrap();
    // SAFETY: RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
    if p.is_null() {
        eprintln!("slean: the original of {symbol} (slean_lean_{symbol}) is not linked");
        std::process::abort();
    }
    // SAFETY: the symbol is a `lean_object*` variable.
    unsafe { *(p as *const *mut lean_object) }
}

/// The three initializers of a ported module, as Lean's compiler emits them:
/// `runtime_initialize_<M>` (once: the runtime module, the imports' runtime initializers, then
/// `runtime`), `meta_initialize_<M>` (once: `meta`), and `initialize_<M>` (once: the imports'
/// initializers, then the module's runtime and meta initializers). Each step stops at the first
/// error, whose IO result it returns. When the port is disabled, each initializer runs the
/// original's and then copies the original's values of the listed `globals` (the original
/// initializer sets its own copies) into the port's. The runtime initializer first points each
/// of the `aliases` (`SyncPtr` globals of static objects) at the original's object, so that
/// objects built by the port and by the original share one identity, as in Lean, where there is
/// one copy (sharing is visible in .olean files and in the cross-check).
///
/// ```ignore
/// slean_leanobj::module_init! {
///     module: MODULE,
///     names: runtime_initialize_Lean_Runtime, meta_initialize_Lean_Runtime, initialize_Lean_Runtime;
///     imports: [Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude];
///     globals: [l_Lean_maxSmallNat];
///     runtime: |builtin| { unsafe { l_Lean_maxSmallNat = ...; lean_mark_persistent(...) }; None };
///     meta: |builtin| None;
/// }
/// ```
/// `runtime` and `meta` return `None` on success or `Some(error IO result)`.
#[macro_export]
macro_rules! module_init {
    (
        module: $module:expr,
        names: $rt:ident, $meta:ident, $init:ident;
        imports: [$($imp:ident: $imp_rt:ident, $imp_init:ident),* $(,)?];
        globals: [$($g:ident),* $(,)?];
        aliases: [$($alias:ident),* $(,)?];
        runtime: $runtime:expr;
        meta: $meta_body:expr;
    ) => {
        mod __module_init {
            unsafe extern "C" {
                $(
                    pub fn $imp_rt(builtin: u8) -> *mut $crate::__lean::lean_object;
                    pub fn $imp_init(builtin: u8) -> *mut $crate::__lean::lean_object;
                )*
                pub fn lean_initialize_runtime_module();
            }
            pub static mut RUNTIME: bool = false;
            pub static mut META: bool = false;
            pub static mut INIT: bool = false;
        }

        #[allow(unused_variables)]
        unsafe fn __copy_globals() {
            $(
                unsafe { $g = $crate::port::original_global(stringify!($g)) };
            )*
        }

        #[allow(unused_variables)]
        unsafe fn __alias_statics() {
            $(
                unsafe { $alias = $crate::statics::SyncPtr($crate::port::original_global(stringify!($alias))) };
            )*
        }

        #[allow(unused_variables)]
        unsafe fn __share_globals() {
            $(
                $crate::port::set_original_global(stringify!($g), unsafe { $g });
            )*
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $rt(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            type Init = unsafe extern "C" fn(u8) -> *mut lean_object;
            let body: fn(u8) -> Option<*mut lean_object> = $runtime;
            unsafe {
                // Static objects the port shares with the original (one identity for both).
                __alias_statics();
                if !$crate::port::enabled($module) {
                    let res = $crate::port::original::<Init>(stringify!($rt))(builtin);
                    if !lean_io_result_is_error(res) {
                        __copy_globals();
                    }
                    return res;
                }
                if __module_init::RUNTIME {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::RUNTIME = true;
                __module_init::lean_initialize_runtime_module();
                $(
                    let res = __module_init::$imp_rt(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                )*
                if let Some(err) = body(builtin) {
                    return err;
                }
                __share_globals();
                lean_io_result_mk_ok(lean_box(0))
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $meta(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            type Init = unsafe extern "C" fn(u8) -> *mut lean_object;
            let body: fn(u8) -> Option<*mut lean_object> = $meta_body;
            unsafe {
                if !$crate::port::enabled($module) {
                    let res = $crate::port::original::<Init>(stringify!($meta))(builtin);
                    if !lean_io_result_is_error(res) {
                        __copy_globals();
                    }
                    return res;
                }
                if __module_init::META {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::META = true;
                if let Some(err) = body(builtin) {
                    return err;
                }
                __share_globals();
                lean_io_result_mk_ok(lean_box(0))
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $init(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            type Init = unsafe extern "C" fn(u8) -> *mut lean_object;
            unsafe {
                if !$crate::port::enabled($module) {
                    let res = $crate::port::original::<Init>(stringify!($init))(builtin);
                    if !lean_io_result_is_error(res) {
                        __copy_globals();
                    }
                    return res;
                }
                if __module_init::INIT {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::INIT = true;
                $(
                    let res = __module_init::$imp_init(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                )*
                for step in [$rt as Init, $meta] {
                    let res = step(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                }
                lean_io_result_mk_ok(lean_box(0))
            }
        }
    };
}

/// Sets a ported module's global in the compiled Lean original (`slean_lean_<symbol>`) to the
/// port's value, so that the original, which the cross-check and disabled entry points run,
/// sees the state the port's initializer created (the same `IO.Ref`s, ...). Aborts when the
/// binary lacks it.
pub fn set_original_global(symbol: &str, value: *mut lean_object) {
    let name = CString::new(format!("slean_lean_{symbol}")).unwrap();
    // SAFETY: RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) };
    if p.is_null() {
        eprintln!("slean: the original of {symbol} (slean_lean_{symbol}) is not linked");
        std::process::abort();
    }
    // SAFETY: the symbol is a `lean_object*` variable.
    unsafe { *(p as *mut *mut lean_object) = value };
}
