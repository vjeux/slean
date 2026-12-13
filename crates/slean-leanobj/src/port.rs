//! The switches of the Rust port (PORTING.md, "How a port plugs in"): which ported modules are
//! in use, which are cross-checked against the compiled Lean originals, and where mismatches
//! are logged. A ported module defines every global symbol of Lean's compiled module;
//! `cargo xtask slean` keeps the original linked with its symbols renamed `slean_lean_<sym>`.
//!
//! - `SLEAN_RUST=<modules|all|none>` (comma-separated module names; default `all`): the ports
//!   in use. `-M` excludes module `M`, so `all,-M` is every port but `M` (spec 002 FR21). A
//!   disabled port forwards every entry point to the original. A value other than `all` or
//!   `none` costs a set lookup at every entry-point call: compare a list only with a list
//!   (`cargo xtask perf --ports-off`).
//! - `SLEAN_RUST_CHECK=<modules|all>`: run the original and the port at every call of those
//!   modules' entry points, compare their results structurally, and keep the original's result,
//!   so the output never changes.
//! - `SLEAN_RUST_CHECK_SHARING=1`: compare the results' sharing too.
//! - `SLEAN_CHECK_HEARTBEATS=1`: compare heartbeats too (here and in `crosscheck`).
//! - `SLEAN_RUST_CHECK_LOG=<file>`: where mismatches go, one JSON line each with the process id
//!   (default stderr).

use crate::abi::{heartbeats, set_heartbeats};
use crate::crosscheck::Shape;
use slean_rt::lean::*;
use std::ffi::{CString, c_char, c_void};
use std::io::Write;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

/// A module set from an environment variable: `None` when unset. (The release build, which
/// reads no switch, uses none of the switches' parsing.)
#[derive(Debug, PartialEq)]
#[cfg_attr(slean_release, allow(dead_code))]
enum Set {
    All,
    /// `all,-M,…`: every module but these.
    AllExcept(crate::fx::FxHashSet<String>),
    // A hash set: entry points ask on every call, and scanning a list of dozens of modules each
    // time cost 10% of a run's instructions (elaborator core, typeclass-grh with 46 modules).
    Some(crate::fx::FxHashSet<String>),
}

#[cfg_attr(slean_release, allow(dead_code))]
fn parse(var: &str) -> Option<Set> {
    Some(parse_value(&std::env::var(var).ok()?))
}

/// A switch's value (spec 002 FR21): comma-separated items, each `all`, `none` (nothing so
/// far), a module name, or `-M` (not module `M`, whatever else the value says).
#[cfg_attr(slean_release, allow(dead_code))]
fn parse_value(v: &str) -> Set {
    let mut all = false;
    let mut include = crate::fx::FxHashSet::default();
    let mut exclude = crate::fx::FxHashSet::default();
    for item in v.split(',').map(str::trim).filter(|i| !i.is_empty()) {
        match item {
            "all" => all = true,
            "none" => {
                all = false;
                include.clear();
            }
            _ => match item.strip_prefix('-') {
                Some(m) => {
                    exclude.insert(m.trim().to_string());
                }
                None => {
                    include.insert(item.to_string());
                }
            },
        }
    }
    if all {
        if exclude.is_empty() {
            Set::All
        } else {
            Set::AllExcept(exclude)
        }
    } else {
        include.retain(|m| !exclude.contains(m));
        Set::Some(include)
    }
}

#[cfg_attr(slean_release, allow(dead_code))]
fn contains(set: &Set, module: &str) -> bool {
    match set {
        Set::All => true,
        Set::AllExcept(v) => !v.contains(module),
        Set::Some(v) => !v.is_empty() && v.contains(module),
    }
}

/// Whether the port of `module` is in use (`SLEAN_RUST`, default: every port). `#[inline]`: every
/// port entry point asks, so its fast path (no `SLEAN_RUST`) is inlined into each of them.
#[cfg(not(slean_release))]
#[inline]
pub fn enabled(module: &str) -> bool {
    match switch() {
        None => true,
        Some(set) => contains(set, module),
    }
}

/// `SLEAN_RUST`, read once.
#[cfg(not(slean_release))]
fn switch() -> Option<&'static Set> {
    static SET: OnceLock<Option<Set>> = OnceLock::new();
    SET.get_or_init(|| parse("SLEAN_RUST")).as_ref()
}

/// Whether every port is in use: no `SLEAN_RUST`, or `all` with no exclusion. What a port may
/// rely on that its compiled original does not know about needs it (spec 017 FR23's lazy imported
/// states: an original, or a compiled copy of one in another module, reads an extension's slot
/// without forcing its thunk).
#[cfg(not(slean_release))]
pub fn all_enabled() -> bool {
    is_all(switch())
}

/// The release toolchain's [`all_enabled`]: every port in use.
#[cfg(slean_release)]
#[inline(always)]
pub fn all_enabled() -> bool {
    true
}

#[cfg_attr(slean_release, allow(dead_code))]
fn is_all(set: Option<&Set>) -> bool {
    matches!(set, None | Some(Set::All))
}

/// Every port is in use in the release toolchain (`--cfg slean_release`: `cargo xtask slean`'s
/// PGO builds, spec 004 FR23), which reads no `SLEAN_RUST`: the switch is compiled out of every
/// entry point.
#[cfg(slean_release)]
#[inline(always)]
pub fn enabled(_module: &str) -> bool {
    true
}

/// [`enabled`], cached at one entry point's site: `site` holds 0 until the first call, then 1
/// (on) or 2 (off). `SLEAN_RUST` is read once, so the answer never changes; with it set, each call
/// of each entry point otherwise hashed the module name into the switch's set (0.49 G, 2.4%, of
/// the big_do benchmark under `SLEAN_RUST=all,-Lean.Nonexistent`).
#[cfg(not(slean_release))]
#[inline]
pub fn enabled_at(site: &std::sync::atomic::AtomicU8, module: &str) -> bool {
    match site.load(Ordering::Relaxed) {
        1 => true,
        2 => false,
        _ => {
            let on = enabled(module);
            site.store(if on { 1 } else { 2 }, Ordering::Relaxed);
            on
        }
    }
}

/// The release toolchain's [`enabled_at`]: every port in use, as [`enabled`].
#[cfg(slean_release)]
#[inline(always)]
pub fn enabled_at(_site: &std::sync::atomic::AtomicU8, _module: &str) -> bool {
    true
}

/// [`enabled_at`] with a site of its own (one per expansion, so per entry point).
#[doc(hidden)]
#[macro_export]
macro_rules! __port_enabled {
    ($module:expr) => {{
        static SITE: ::std::sync::atomic::AtomicU8 = ::std::sync::atomic::AtomicU8::new(0);
        $crate::port::enabled_at(&SITE, $module)
    }};
}

/// Which run of a compared call a thread is in (see [`plan`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    /// The port's run.
    Port,
    /// The original's run.
    Lean,
}

thread_local! {
    static SIDE: std::cell::Cell<Option<Side>> = const { std::cell::Cell::new(None) };
}

/// What a checked entry point does with a call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plan {
    /// Run both and compare.
    Compare,
    /// Run one side only: the call is nested in a compared call's run of that side.
    Only(Side),
    /// Run the original alone, nested calls included: an outermost call that is not sampled
    /// ([`plan_for`]).
    Skip,
}

/// The plan for a call of a checked entry point (spec 002 FR10): compared at the outermost
/// level only. Nested in a compared call, the port's run uses the ports throughout and Lean's run
/// the originals throughout, so each comparison is between the whole Rust path and the whole
/// Lean path, and a call nested d deep costs two runs, not 2^d (parser combinators nest dozens
/// deep).
///
/// The side is per thread, so a task one run starts (or a thread it wakes) runs outside it. While
/// any thread's comparison runs, such a call runs the original alone, its nested calls included
/// ([`Plan::Skip`]): compared, it would run both sides of the tasks it starts again, and work that
/// starts tasks recursively (a snapshot tree's `cancelRec`, `forM`, `foldM`) would double at
/// every level.
pub fn plan() -> Plan {
    match SIDE.with(|s| s.get()) {
        Some(side) => Plan::Only(side),
        None if COMPARING.load(Ordering::SeqCst) > 0 => Plan::Skip,
        None => Plan::Compare,
    }
}

/// Compared calls running now, on any thread (see [`plan`]).
static COMPARING: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A compared call running, for its lifetime (unwinding included): calls outside any side wait
/// their turn ([`plan`]).
pub struct Comparing(());

impl Comparing {
    /// Marks a compared call running until the value drops.
    pub fn begin() -> Comparing {
        COMPARING.fetch_add(1, Ordering::SeqCst);
        Comparing(())
    }
}

impl Drop for Comparing {
    fn drop(&mut self) {
        COMPARING.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Whether call `n` (from 0) of a checked function is compared: the first `first` calls, then
/// every `every`th (spec 002 FR12).
pub fn sampled(n: u64, first: u64, every: u64) -> bool {
    n < first || (every != 0 && (n - first) % every == 0)
}

/// `SLEAN_RUST_CHECK_SAMPLE`: `first,every` (default `100,100`), or `all` for every call.
fn sample_rate() -> Option<(u64, u64)> {
    static RATE: OnceLock<Option<(u64, u64)>> = OnceLock::new();
    *RATE.get_or_init(|| {
        let v = std::env::var("SLEAN_RUST_CHECK_SAMPLE").ok();
        match v.as_deref().map(str::trim) {
            Some("all") => None,
            Some(v) => Some(
                v.split_once(',')
                    .and_then(|(a, b)| Some((a.trim().parse().ok()?, b.trim().parse().ok()?)))
                    .unwrap_or((100, 100)),
            ),
            None => Some((100, 100)),
        }
    })
}

/// Calls of each checked function so far, by the address of its name.
static SAMPLE_COUNTS: std::sync::Mutex<Option<crate::fx::FxHashMap<usize, u64>>> =
    std::sync::Mutex::new(None);

/// The plan for a call of checked `function`: [`plan`], and at the outermost level a comparison
/// only for sampled calls (spec 002 FR12); the others run the original alone, nested calls
/// included ([`Plan::Skip`]), as check mode returns the original's results anyway.
pub fn plan_for(function: &str) -> Plan {
    let p = plan();
    if p != Plan::Compare {
        return p;
    }
    let Some((first, every)) = sample_rate() else {
        return Plan::Compare;
    };
    let n = {
        let mut m = SAMPLE_COUNTS.lock().unwrap_or_else(|e| e.into_inner());
        let c = m
            .get_or_insert_with(crate::fx::FxHashMap::default)
            .entry(function.as_ptr() as usize)
            .or_insert(0);
        *c += 1;
        *c - 1
    };
    if sampled(n, first, every) {
        Plan::Compare
    } else {
        Plan::Skip
    }
}

/// Runs `f` as `side` of a compared call, restoring the previous side after (unwinding included).
pub fn as_side<R>(side: Side, f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Side>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SIDE.with(|s| s.set(self.0));
        }
    }
    let _restore = Restore(SIDE.with(|s| s.replace(Some(side))));
    f()
}

/// Whether every port is in use and none is cross-checked: `SLEAN_RUST` unset (or `all` alone)
/// and no `SLEAN_RUST_CHECK`, so no compiled original of a ported module runs. Data that compiled
/// code would misread may then take a Rust representation (slean-env's realizeValue parts).
#[cfg(not(slean_release))]
pub fn every_port_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| {
        matches!(parse("SLEAN_RUST"), None | Some(Set::All)) && parse("SLEAN_RUST_CHECK").is_none()
    })
}

/// Every port is on and none is checked in the release toolchain (see the release [`enabled`]).
#[cfg(slean_release)]
#[inline(always)]
pub fn every_port_on() -> bool {
    true
}

/// Whether this build has check mode at all (spec 004 FR27): false under `slean_release` and
/// `slean_no_crosscheck`. The export glue tests it before calling a comparison wrapper
/// ([`object`], [`crate::crosscheck_m::monadic`] ...), so that without check mode no wrapper is
/// instantiated per port at all: `checked` being false only folded their bodies, after LLVM had
/// been handed every instance (slean-grammar: 1,133 `monadic_unless` instances, 38 MB of
/// unoptimized code in one codegen unit, optimized to 0.14 MB).
pub const CHECK_MODE: bool = !cfg!(any(slean_release, slean_no_crosscheck));

/// Whether calls of `module`'s entry points are cross-checked (`SLEAN_RUST_CHECK`). `#[inline]`,
/// as [`enabled`]: asked by every port entry point.
#[cfg(not(any(slean_release, slean_no_crosscheck)))]
#[inline]
pub fn checked(module: &str) -> bool {
    static SET: OnceLock<Option<Set>> = OnceLock::new();
    let listed = match SET.get_or_init(|| parse("SLEAN_RUST_CHECK")) {
        None => false,
        Some(set) => contains(set, module),
    };
    listed && in_checked_phase()
}

/// No call is cross-checked in the release toolchain (see the release [`enabled`]), nor in the
/// builds without check mode (`--cfg slean_no_crosscheck`: `cargo xtask slean`'s default, spec 004
/// FR27): the comparison machinery (crosscheck, crosscheck_m) is never instantiated, so each port
/// entry point is its Rust function behind the `SLEAN_RUST` switch.
#[cfg(any(slean_release, slean_no_crosscheck))]
#[inline(always)]
pub fn checked(_module: &str) -> bool {
    false
}

/// Whether calls made now are compared (spec 002 FR13): once a command has begun elaborating, not
/// while the header's imports and the initializers run (each test replays thousands of extension
/// entries there), unless `SLEAN_RUST_CHECK_IMPORTS` is set.
pub fn in_checked_phase() -> bool {
    static IMPORTS: OnceLock<bool> = OnceLock::new();
    *IMPORTS.get_or_init(|| std::env::var_os("SLEAN_RUST_CHECK_IMPORTS").is_some())
        || slean_record::commands_started()
}

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// With `SLEAN_LOG_ORIGINALS=<file>`, appends each symbol looked up at run time (a compiled
/// original, `slean_lean_<symbol>`) to the file, one per line: the originals a run reaches, for
/// `cargo xtask link-check --discover` (spec 040 FR27). Each lookup site resolves once.
fn log_original(name: &[u8]) {
    static LOG: OnceLock<Option<std::sync::Mutex<std::fs::File>>> = OnceLock::new();
    let log = LOG.get_or_init(|| {
        let path = std::env::var_os("SLEAN_LOG_ORIGINALS")?;
        let f = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .ok()?;
        Some(std::sync::Mutex::new(f))
    });
    if let Some(f) = log
        && let Ok(mut f) = f.lock()
    {
        let mut line = name.to_vec();
        line.push(b'\n');
        let _ = f.write_all(&line);
    }
}

/// `slean_lean_<symbol>`, the name of a compiled original.
fn original_name(symbol: &str) -> Vec<u8> {
    let mut name = Vec::with_capacity(11 + symbol.len());
    name.extend_from_slice(b"slean_lean_");
    name.extend_from_slice(symbol.as_bytes());
    name
}

/// The address of the executable's symbol `name` (spec 002 FR22): its GNU hash table's, else
/// `dlsym`'s; null when neither has it. The lookup is logged for `SLEAN_LOG_ORIGINALS`.
fn find_symbol(name: &[u8]) -> *mut c_void {
    log_original(name);
    if let Some(a) = lean_obj::dynsym::lookup(name) {
        return a as *mut c_void;
    }
    // RTLD_DEFAULT searches the executable, which is linked with -rdynamic.
    lean_obj::dynsym::dlsym_addr(&CString::new(name).unwrap()) as *mut c_void
}

/// The address of a compiled original (`name` is `slean_lean_<symbol>`), as [`find_symbol`],
/// except that a name the executable's GNU hash table lacks is not asked of `dlsym` again when
/// that table is there (spec 002 FR22): an original can only be the executable's own symbol. The
/// all-Rust binary has none of Lean's, so nearly all of the ~17,000 lookups a process makes miss,
/// and each `dlsym` miss walked every loaded object (perf-sat: about 3% of an empty file's
/// startup).
fn find_original(name: &[u8]) -> *mut c_void {
    log_original(name);
    if let Some(a) = lean_obj::dynsym::lookup(name) {
        return a as *mut c_void;
    }
    if lean_obj::dynsym::has_table() {
        return std::ptr::null_mut();
    }
    lean_obj::dynsym::dlsym_addr(&CString::new(name).unwrap()) as *mut c_void
}

/// The compiled Lean original of a ported entry point (`slean_lean_<symbol>`). Aborts when the
/// binary lacks it.
///
/// # Safety
/// `F` must be the `extern "C"` function pointer type of the symbol.
pub unsafe fn original<F: Copy>(symbol: &str) -> F {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let p = find_original(&original_name(symbol));
    if p.is_null() {
        eprintln!("slean: slean_lean_{symbol} is not linked");
        std::process::abort();
    }
    // SAFETY: a found symbol is a function of type `F` (the caller's contract).
    unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) }
}

/// Whether the running executable has the function or variable `name` (its exact symbol): a
/// registration's original, which check mode runs before comparing (spec 002 FR29), is missing
/// from an all-Rust binary.
pub fn linked(name: &str) -> bool {
    !find_symbol(name.as_bytes()).is_null()
}

/// The function `name` of the running executable, by its exact symbol. Aborts when the binary
/// lacks it.
///
/// # Safety
/// `F` must be the `extern "C"` function pointer type of the symbol.
pub unsafe fn resolve<F: Copy>(name: &str) -> F {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let p = find_symbol(name.as_bytes());
    if p.is_null() {
        eprintln!("slean: {name} is not linked");
        std::process::abort();
    }
    // SAFETY: a found symbol is a function of type `F` (the caller's contract).
    unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) }
}

/// The address of the compiled Lean original `slean_lean_<symbol>` (a function or a global).
/// Aborts when the binary lacks it.
///
/// # Safety
/// Only resolves a symbol; using the address is the caller's business.
pub unsafe fn original_addr(symbol: &str) -> usize {
    original_addr_if_linked(symbol).unwrap_or_else(|| {
        eprintln!("slean: the original of {symbol} (slean_lean_{symbol}) is not linked");
        std::process::abort();
    })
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

/// [`original`], looked up once and kept in `cell` (one per entry point, see [`entry!`]).
///
/// # Safety
/// As [`original`].
pub unsafe fn original_cached<F: Copy>(cell: &std::sync::atomic::AtomicUsize, symbol: &str) -> F {
    let mut p = cell.load(Ordering::Relaxed);
    // SAFETY: the caller's contract (`F` is the original's function type); the cell caches the
    // resolved address.
    unsafe {
        if p == 0 {
            p = original::<usize>(symbol);
            cell.store(p, Ordering::Relaxed);
        }
        std::mem::transmute_copy::<usize, F>(&p)
    }
}

/// Defines a ported entry point: the C function `$sym`, which runs `$body` (the port), forwards
/// to the compiled original when `SLEAN_RUST` disables `$module` (the original's address is
/// looked up once), and is cross-checked under `SLEAN_RUST_CHECK` ([`object`] comparing the full
/// result for `-> O`, or the given `shape:` (`Shape::DiffFrom(env)` for an entry point that returns
/// an updated environment, say), [`scalar`] for scalar results). `unchecked` instead of `owned [...]` runs
/// the port alone even in check mode, for an entry point whose effect on shared state (an
/// environment extension write logged in `declChangeLog`, say) must not happen twice. `owned` lists the arguments the function
/// consumes (Lean's calling convention: every object argument not marked `@&`, as the generated
/// C's `_boxed` wrapper shows by not releasing it).
///
/// ```ignore
/// slean_leanobj::entry!(MODULE, "Lean.isAuxRecursor",
///     fn l_Lean_isAuxRecursor(env: O, n: O) -> u8, owned [env, n], is_aux_recursor(env, n));
/// ```
#[macro_export]
macro_rules! entry {
    ($module:expr, $name:literal, fn $sym:ident($($a:ident : $t:ty),* $(,)?) -> $r:ty, unchecked, $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $sym($($a: $t),*) -> $r {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($t),*) -> $r;
            if !$crate::__port_enabled!($module) {
                // SAFETY: `F` is `$sym`'s C signature, under which `original_cached` finds its
                // compiled original; the arguments are the caller's, passed on with the ownership
                // that signature declares, and `$body` runs under the same contract.
                return unsafe { $crate::port::original_cached::<F>(&ORIGINAL, stringify!($sym))($($a),*) };
            }
            unsafe { $body }
        }
    };
    ($module:expr, $name:literal, fn $sym:ident($($a:ident : $t:ty),* $(,)?) -> O, owned [$($o:ident),* $(,)?], shape: $shape:expr, $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $sym($($a: $t),*) -> *mut $crate::__lean::lean_object {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($t),*) -> *mut $crate::__lean::lean_object;
            // SAFETY: `F` is `$sym`'s C signature, under which `original_cached` finds its compiled
            // original; the arguments are the caller's, passed on with the ownership that signature
            // declares, and `$body` runs under the same contract.
            let lean = move || unsafe { $crate::port::original_cached::<F>(&ORIGINAL, stringify!($sym))($($a),*) };
            if !$crate::__port_enabled!($module) {
                return lean();
            }
            $crate::port::object($module, $name, $shape, &[$($o),*], move || unsafe { $body }, lean)
        }
    };
    ($module:expr, $name:literal, fn $sym:ident($($a:ident : $t:ty),* $(,)?) -> O, owned [$($o:ident),* $(,)?], $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $sym($($a: $t),*) -> *mut $crate::__lean::lean_object {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($t),*) -> *mut $crate::__lean::lean_object;
            // SAFETY: `F` is `$sym`'s C signature, under which `original_cached` finds its compiled
            // original; the arguments are the caller's, passed on with the ownership that signature
            // declares, and `$body` runs under the same contract.
            let lean = move || unsafe { $crate::port::original_cached::<F>(&ORIGINAL, stringify!($sym))($($a),*) };
            if !$crate::__port_enabled!($module) {
                return lean();
            }
            $crate::port::object($module, $name, $crate::crosscheck::Shape::Full, &[$($o),*], move || unsafe { $body }, lean)
        }
    };
    ($module:expr, $name:literal, fn $sym:ident($($a:ident : $t:ty),* $(,)?) -> $r:ty, owned [$($o:ident),* $(,)?], $body:expr $(,)?) => {
        #[unsafe(no_mangle)]
        #[allow(unused_unsafe)]
        pub unsafe extern "C" fn $sym($($a: $t),*) -> $r {
            static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            type F = unsafe extern "C" fn($($t),*) -> $r;
            // SAFETY: `F` is `$sym`'s C signature, under which `original_cached` finds its compiled
            // original; the arguments are the caller's, passed on with the ownership that signature
            // declares, and `$body` runs under the same contract.
            let lean = move || unsafe { $crate::port::original_cached::<F>(&ORIGINAL, stringify!($sym))($($a),*) };
            if !$crate::__port_enabled!($module) {
                return lean();
            }
            $crate::port::scalar($module, $name, &[$($o),*], move || unsafe { $body }, lean)
        }
    };
}

static CALLS: AtomicU64 = AtomicU64::new(0);

// In check mode the port runs first and the original second, and only the original's effects may
// show: while the port runs, its thread's `IO.getStdout`/`IO.getStderr` streams (where Lean's
// panic messages go too) are this stream, which drops what is written and counts the writes. A
// run that wrote (a panic, say) skips the heartbeat comparison, since the original's writes
// allocate and the dropped ones do not.

thread_local! {
    static DROPPED_WRITES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn count_dropped_write() {
    DROPPED_WRITES.with(|c| c.set(c.get() + 1));
}

unsafe extern "C" {
    fn lean_get_set_stdout(h: *mut lean_object) -> *mut lean_object;
    fn lean_get_set_stderr(h: *mut lean_object) -> *mut lean_object;
}

unsafe extern "C" fn null_flush(_w: *mut lean_object) -> *mut lean_object {
    // SAFETY: Lean calls these `IO.FS.Stream` fields with their declared arguments (owned, with the
    // world); each result is a boxed scalar or an empty byte array, and an owned argument is
    // released once.
    unsafe { lean_io_result_mk_ok(lean_box(0)) }
}

unsafe extern "C" fn null_read(n: *mut lean_object, _w: *mut lean_object) -> *mut lean_object {
    unsafe {
        lean_dec(n);
        lean_io_result_mk_ok(lean_mk_empty_byte_array(lean_box(0)))
    }
}

unsafe extern "C" fn null_write(b: *mut lean_object, _w: *mut lean_object) -> *mut lean_object {
    count_dropped_write();
    // SAFETY: as for `null_flush`; the static empty string is persistent.
    unsafe {
        lean_dec(b);
        lean_io_result_mk_ok(lean_box(0))
    }
}

static EMPTY_STRING: crate::statics::StaticString<1> = crate::static_string!("");

unsafe extern "C" fn null_get_line(_w: *mut lean_object) -> *mut lean_object {
    // SAFETY: as for `null_flush`.
    unsafe { lean_io_result_mk_ok(EMPTY_STRING.get()) }
}

unsafe extern "C" fn null_put_str(s: *mut lean_object, _w: *mut lean_object) -> *mut lean_object {
    count_dropped_write();
    unsafe {
        lean_dec(s);
        lean_io_result_mk_ok(lean_box(0))
    }
}

unsafe extern "C" fn null_is_tty(_w: *mut lean_object) -> *mut lean_object {
    // SAFETY: as for `null_flush`.
    unsafe { lean_io_result_mk_ok(lean_box(0)) }
}

use crate::statics::{StaticClosure, StaticCtor, SyncPtr};
static NULL_FLUSH: StaticClosure = StaticClosure::new(null_flush as *const c_void, 1);
static NULL_READ: StaticClosure = StaticClosure::new(null_read as *const c_void, 2);
static NULL_WRITE: StaticClosure = StaticClosure::new(null_write as *const c_void, 2);
static NULL_GET_LINE: StaticClosure = StaticClosure::new(null_get_line as *const c_void, 1);
static NULL_PUT_STR: StaticClosure = StaticClosure::new(null_put_str as *const c_void, 2);
static NULL_IS_TTY: StaticClosure = StaticClosure::new(null_is_tty as *const c_void, 1);
/// An `IO.FS.Stream` `{ flush, read, write, getLine, putStr, isTty }` that drops its output.
static NULL_STREAM: StaticCtor<6, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&NULL_FLUSH),
        SyncPtr::of(&NULL_READ),
        SyncPtr::of(&NULL_WRITE),
        SyncPtr::of(&NULL_GET_LINE),
        SyncPtr::of(&NULL_PUT_STR),
        SyncPtr::of(&NULL_IS_TTY),
    ],
    [],
);

/// Runs `f` with this thread's standard output and error streams dropping what is written;
/// returns its result and whether it wrote anything.
fn silenced<T>(f: impl FnOnce() -> T) -> (T, bool) {
    let w0 = DROPPED_WRITES.with(|c| c.get());
    // SAFETY: the streams are owned objects; the null stream is static (persistent).
    let (out, err) = unsafe {
        (
            lean_get_set_stdout(NULL_STREAM.get()),
            lean_get_set_stderr(NULL_STREAM.get()),
        )
    };
    let r = f();
    unsafe {
        lean_get_set_stdout(out);
        lean_get_set_stderr(err);
    }
    (r, DROPPED_WRITES.with(|c| c.get()) != w0)
}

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
    crate::crosscheck::compares_heartbeats() && !UNBUDGETED.lock().unwrap().contains(&module)
}

/// Logs a mismatch to `SLEAN_RUST_CHECK_LOG` (or stderr).
/// Mismatch lines logged per function before the rest are only counted: a port bug that
/// mismatches on every call must not fill the disk (a parser port once wrote 16 GB in 8 minutes).
const LOGGED_PER_FUNCTION: u64 = 100;

/// Whether the `n`th (1-based) mismatch of a function is logged in full: the first
/// [`LOGGED_PER_FUNCTION`]; after that a count line at each power of ten.
fn logged_in_full(n: u64) -> Option<bool> {
    if n <= LOGGED_PER_FUNCTION {
        Some(true)
    } else if n.is_power_of_two() || (n % 10 == 0 && n.to_string().trim_end_matches('0') == "1") {
        Some(false)
    } else {
        None
    }
}

pub fn log_mismatch(module: &str, function: &str, call: u64, expected: &str, actual: &str) {
    static COUNTS: std::sync::Mutex<Option<std::collections::HashMap<String, u64>>> =
        std::sync::Mutex::new(None);
    let n = {
        let mut counts = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
        let c = counts
            .get_or_insert_with(Default::default)
            .entry(function.to_string())
            .or_insert(0);
        *c += 1;
        *c
    };
    let (expected, actual) = match logged_in_full(n) {
        Some(true) => (expected.to_string(), actual.to_string()),
        Some(false) => (
            format!(
                "{n} mismatches of this function so far; lines after the first {LOGGED_PER_FUNCTION} are counted, not logged"
            ),
            String::new(),
        ),
        None => return,
    };
    let (expected, actual) = (expected.as_str(), actual.as_str());
    let esc = |s: &str| {
        s.replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
    };
    let line = format!(
        "{{\"module\": \"{}\", \"function\": \"{}\", \"call\": {call}, \"expected\": \"{}\", \"actual\": \"{}\", \"pid\": {}}}\n",
        esc(module),
        esc(function),
        esc(expected),
        esc(actual),
        std::process::id()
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
/// module is checked, runs `rust` (what it writes to stdout/stderr is dropped, so only the
/// original's output shows) and releases its result, then runs `lean` (the original). Each run
/// gets its own new reference to every owned argument, taken just before it, so both see the same
/// reference counts; the caller's references are released after both. Compares results by `shape`,
/// structurally (sharing too with `SLEAN_RUST_CHECK_SHARING=1`), and heartbeats only with
/// `SLEAN_CHECK_HEARTBEATS=1`; logs any difference, and returns the original's result with the
/// heartbeat count of the original alone.
///
/// When compared, heartbeats are compared only when the port's run wrote nothing (a panic message allocates on
/// the original's side only). The first run pays for Lean closed terms initialized on first use
/// (`lean_obj_once`) by code both runs call, so when the counts differ the port runs once more,
/// warm, and that run is compared instead.
pub fn object(
    module: &str,
    function: &str,
    shape: Shape,
    owned: &[*mut lean_object],
    rust: impl Fn() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> *mut lean_object {
    if !checked(module) {
        return rust();
    }
    match plan_for(function) {
        Plan::Only(Side::Port) => return rust(),
        Plan::Only(Side::Lean) => return lean(),
        Plan::Skip => return as_side(Side::Lean, lean),
        Plan::Compare => {}
    }
    let _comparing = Comparing::begin();
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let h0 = heartbeats();
    take_refs(owned);
    let (r, wrote) = as_side(Side::Port, || silenced(&rust));
    let h1 = heartbeats();
    // SAFETY: owned results.
    crate::crosscheck::begin_pair();
    // Tasks each run made finish by timing: every task digests as running (spec 002 FR11).
    // A Rust closure in the port's result: every closure of the pair by arity (spec 002 FR14).
    use crate::crosscheck::PairClosures;
    crate::crosscheck::pair_closure_mode(PairClosures::Start);
    // SAFETY: `r` is the port's owned result, released here once digested.
    let shape_r = crate::crosscheck::with_opaque_tasks(|| unsafe {
        let ro = lean_obj::ffi::borrow::<lean_obj::Obj>(&r);
        let mut s = shape.of(ro);
        if crate::crosscheck::pair_closure_mode(PairClosures::Check) {
            s = shape.of(ro);
        }
        lean_dec(r);
        s
    });
    // Lean's run starts from the port's heartbeat count (see [`lean_from`]).
    let h2 = lean_from(h0);
    take_refs(owned);
    let l = as_side(Side::Lean, lean);
    let h3 = heartbeats();
    crate::crosscheck::second_of_pair();
    // SAFETY: `l` is Lean's owned result, alive until it is returned below.
    let shape_l = crate::crosscheck::with_opaque_tasks(|| unsafe {
        shape.of(lean_obj::ffi::borrow::<lean_obj::Obj>(&l))
    });
    crate::crosscheck::end_pair();
    crate::crosscheck::pair_closure_mode(PairClosures::End);
    if !crate::crosscheck::same_result(&shape_l, &shape_r) {
        log_mismatch(module, function, call, &digest(&shape_l), &digest(&shape_r));
    }
    if h3 - h2 != h1 - h0 && !wrote && compares_heartbeats(module) {
        // Warm: the closed terms the first run initialized exist now.
        take_refs(owned);
        let h4 = heartbeats();
        let (r2, wrote2) = as_side(Side::Port, || silenced(&rust));
        let h5 = heartbeats();
        // SAFETY: `r2` is the port's owned result of the warm run, released once.
        unsafe { lean_dec(r2) };
        if h5 - h4 != h3 - h2 && !wrote2 {
            log_mismatch(
                module,
                function,
                call,
                &format!("{} heartbeats", h3 - h2),
                &format!("{} heartbeats", h5 - h4),
            );
        }
    }
    release_refs(owned);
    set_heartbeats(h0 + (h3 - h2));
    l
}

/// [`object`] for entry points returning a scalar: the port runs first, then the original, each
/// on its own new references to the `owned` arguments.
pub fn scalar<T: PartialEq + std::fmt::Debug>(
    module: &str,
    function: &str,
    owned: &[*mut lean_object],
    rust: impl Fn() -> T,
    lean: impl FnOnce() -> T,
) -> T {
    if !checked(module) {
        return rust();
    }
    match plan_for(function) {
        Plan::Only(Side::Port) => return rust(),
        Plan::Only(Side::Lean) => return lean(),
        Plan::Skip => return as_side(Side::Lean, lean),
        Plan::Compare => {}
    }
    let _comparing = Comparing::begin();
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let h0 = heartbeats();
    take_refs(owned);
    let (r, wrote) = as_side(Side::Port, || silenced(&rust));
    let h1 = heartbeats();
    let hl = lean_from(h0);
    take_refs(owned);
    let l = as_side(Side::Lean, lean);
    let h2 = heartbeats();
    if l != r {
        log_mismatch(module, function, call, &format!("{l:?}"), &format!("{r:?}"));
    }
    if h2 - hl != h1 - h0 && !wrote && compares_heartbeats(module) {
        take_refs(owned);
        let h3 = heartbeats();
        let (_, wrote2) = as_side(Side::Port, || silenced(&rust));
        let h4 = heartbeats();
        if h4 - h3 != h2 - hl && !wrote2 {
            log_mismatch(
                module,
                function,
                call,
                &format!("{} heartbeats", h2 - hl),
                &format!("{} heartbeats", h4 - h3),
            );
        }
    }
    release_refs(owned);
    set_heartbeats(h0 + (h2 - hl));
    l
}

/// The heartbeats of one more run of the port, on new references to the owned arguments. The
/// caller still holds its own references (call it before releasing them). A
/// heartbeat difference is confirmed by it before it is logged: the first use of a shared
/// closed term (a `lean_obj_once` of another module, say) allocates in whichever
/// implementation runs first, so a first run of the port can pay what the original then finds
/// done. The rerun's result and side effects are dropped; entry points with effects compare
/// through `crosscheck_m`, which restores their state.
pub fn warm_heartbeats(owned: &[*mut lean_object], run: impl FnOnce()) -> u64 {
    take_refs(owned);
    let h = heartbeats();
    run();
    heartbeats() - h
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
    let p = find_original(&original_name(symbol));
    if p.is_null() {
        eprintln!("slean: the original of {symbol} (slean_lean_{symbol}) is not linked");
        std::process::abort();
    }
    // SAFETY: the symbol is a `lean_object*` variable of the executable.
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
/// When `SLEAN_RUST_CHECK` covers the module, it also points the optional `local_aliases`
/// (`static mut` `SyncPtr`s, each named with the original's local symbol of a closed term's
/// object, `..._closed__N_value`) and `once_aliases` (`ObjOnce`s, each named with the original's
/// `lean_obj_once` term, `..._closed__N`) at the original's objects, found in the executable's
/// symbol table ([`local_symbols`]): check mode keeps the original's results, so ports must
/// build with the same closed-term objects to compare equal.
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
/// `runtime` and `meta` return `None` on success or `Some(error IO result)`. Scalar globals the
/// initializer sets (`uint8_t l_M_flag`, say) go in the optional `scalar_globals: [l_M_flag: u8];`
/// after `globals`, copied and shared the same way.
#[macro_export]
macro_rules! module_init {
    // Without `phases`, the runtime initializer runs every import's runtime initializer and the
    // comptime one none.
    (
        module: $module:expr,
        names: $rt:ident, $meta:ident, $init:ident;
        imports: [$($imp:ident: $imp_rt:ident, $imp_init:ident),* $(,)?];
        globals: $globals:tt;
        $(scalar_globals: $sg:tt;)?
        $(ported_globals: $pg:tt;)?
        aliases: $aliases:tt;
        $(local_aliases: $la:tt;)?
        $(once_aliases: $oa:tt;)?
        runtime: $runtime:expr;
        meta: $meta_body:expr;
    ) => {
        $crate::module_init! {
            module: $module,
            names: $rt, $meta, $init;
            imports: [$($imp: $imp_rt, $imp_init),*];
            phases: runtime [$($imp_rt),*], meta [];
            globals: $globals;
            $(scalar_globals: $sg;)?
            $(ported_globals: $pg;)?
            aliases: $aliases;
            $(local_aliases: $la;)?
            $(once_aliases: $oa;)?
            runtime: $runtime;
            meta: $meta_body;
        }
    };
    // `phases`, as Lean's `emitInitFn`: the runtime initializer runs the non-`meta` imports'
    // runtime initializers, the comptime one the `meta` imports' runtime initializers; the
    // combined initializer (`imports`) runs every import's.
    (
        module: $module:expr,
        names: $rt:ident, $meta:ident, $init:ident;
        imports: [$($imp:ident: $imp_rt:ident, $imp_init:ident),* $(,)?];
        phases: runtime [$($rimp:ident),* $(,)?], meta [$($mimp:ident),* $(,)?];
        globals: [$($g:ident),* $(,)?];
        $(scalar_globals: [$($sg:ident: $st:ty),* $(,)?];)?
        // Constants a port defines (export!'s `global`): set by the port's body when the module is
        // on, copied from the original's when it is off (spec 016 FR13).
        $(ported_globals: [$($pg:ident),* $(,)?];)?
        aliases: [$($alias:ident),* $(,)?];
        $(local_aliases: [$($la:ident = $lsym:expr),* $(,)?];)?
        $(once_aliases: [$($oa:ident = $osym:expr),* $(,)?];)?
        runtime: $runtime:expr;
        meta: $meta_body:expr;
    ) => {
        mod __module_init {
            unsafe extern "C" {
                $(
                    pub fn $imp_init(builtin: u8) -> *mut $crate::__lean::lean_object;
                )*
                pub fn lean_initialize_runtime_module();
            }
            pub mod rt {
                unsafe extern "C" {
                    $(
                        pub fn $rimp(builtin: u8) -> *mut $crate::__lean::lean_object;
                    )*
                }
            }
            pub mod meta {
                unsafe extern "C" {
                    $(
                        pub fn $mimp(builtin: u8) -> *mut $crate::__lean::lean_object;
                    )*
                }
            }
            pub static mut RUNTIME: bool = false;
            pub static mut META: bool = false;
            pub static mut INIT: bool = false;
        }

        #[allow(unused_variables)]
        unsafe fn __copy_globals() {
            // SAFETY: called from the module's initializer before any reader runs; the statics are
            // this module's own, and the original's globals are initialized (its initializer ran
            // first). A static the original's initializer already set (its data symbol weak, the
            // strong one ours: spec 002 DEC-8) keeps its value: only null (zero) ones are copied.
            unsafe {
                $(
                    if $g.is_null() {
                        $g = $crate::port::original_global(stringify!($g));
                    }
                )*
                $($(
                    if $sg == <$st as ::core::default::Default>::default() {
                        $sg = *($crate::port::original_addr(stringify!($sg)) as *const $st);
                    }
                )*)?
                $($(
                    if $pg.is_null() {
                        $pg = $crate::port::original_global(stringify!($pg));
                    }
                )*)?
            }
        }

        #[allow(unused_variables)]
        // SAFETY: initialization runs once, before Lean code reads these aliases; each becomes the
        // address of the original's own global (`original_global`), which lives for the process.
        unsafe fn __alias_statics() {
            $(
                unsafe { $alias = $crate::statics::SyncPtr($crate::port::original_global(stringify!($alias))) };
            )*
        }

        // Checked ports only: local statics and once terms adopt the original's objects.
        #[allow(unused_variables, unused_mut)]
        unsafe fn __alias_locals() {
            let mut names: Vec<String> = Vec::new();
            $($( names.push(String::from($lsym)); )*)?
            $($(
                let base: &str = $osym;
                names.push(base.to_string());
                names.push(format!("{base}_once"));
                names.push(format!("_init_{base}"));
            )*)?
            if names.is_empty() {
                return;
            }
            let addrs = $crate::port::local_symbols($module, &names);
            let mut i = 0usize;
            $($(
                // SAFETY: initialization runs once, before Lean code reads these statics; `addrs`
                // holds the original's local objects, found by name in the executable's symbol
                // table, alive for the process, three consecutive addresses per adopted object.
                unsafe { $la = $crate::statics::SyncPtr(addrs[i] as *const $crate::__lean::lean_object) };
                i += 1;
            )*)?
            $($(
                unsafe { $oa.adopt(addrs[i], addrs[i + 1], addrs[i + 2]) };
                i += 3;
            )*)?
        }

        #[allow(unused_variables)]
        unsafe fn __share_globals() {
            $(
                // SAFETY: each global is read after this module's initializer set it
                // (initialization is single-threaded).
                $crate::port::set_original_global(stringify!($g), unsafe { $g });
            )*
            $($(
                // The all-Rust binary has no original to share into (spec 040 FR36).
                if let Some(p) = $crate::port::original_addr_if_linked(stringify!($sg)) {
                    // SAFETY: the original's variable, of the global's type `$st`.
                    unsafe { *(p as *mut $st) = $sg };
                }
            )*)?
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $rt(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            type Init = unsafe extern "C" fn(u8) -> *mut lean_object;
            let body: fn(u8) -> Option<*mut lean_object> = $runtime;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces; the originals called as `Init` have that C
            // signature.
            unsafe {
                // Static objects the port shares with the original (one identity for both).
                __alias_statics();
                if !$crate::__port_enabled!($module) {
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
                if $crate::port::checked($module) {
                    __alias_locals();
                }
                __module_init::lean_initialize_runtime_module();
                $(
                    let res = __module_init::rt::$rimp(builtin);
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
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces; the originals called as `Init` have that C
            // signature.
            unsafe {
                if !$crate::__port_enabled!($module) {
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
                $(
                    let res = __module_init::meta::$mimp(builtin);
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
        pub unsafe extern "C" fn $init(builtin: u8) -> *mut $crate::__lean::lean_object {
            use $crate::__lean::*;
            type Init = unsafe extern "C" fn(u8) -> *mut lean_object;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces; the originals called as `Init` have that C
            // signature.
            unsafe {
                if !$crate::__port_enabled!($module) {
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

/// Copies a ported module's global into the compiled Lean original's (`slean_lean_<symbol>`,
/// found by `lookup`), so that the original, which the cross-check and disabled entry points
/// run, sees the state the port's initializer created (the same `IO.Ref`s, ...). Returns whether
/// the original exists: the all-Rust binary links none, and then there is nothing to share
/// (spec 040 FR36).
fn share_global_with(
    symbol: &str,
    value: *mut lean_object,
    lookup: impl FnOnce(&[u8]) -> *mut c_void,
) -> bool {
    let p = lookup(&original_name(symbol));
    if p.is_null() {
        return false;
    }
    // SAFETY: a found `slean_lean_<symbol>` is the original's `lean_object*` variable (the
    // lookup's contract).
    unsafe { *(p as *mut *mut lean_object) = value };
    true
}

/// Sets a ported module's global in the compiled Lean original (`slean_lean_<symbol>`) to the
/// port's value (see [`share_global_with`]); a binary without the original (the all-Rust
/// binary) skips it.
pub fn set_original_global(symbol: &str, value: *mut lean_object) {
    // The name is built once, without `format!` or a `CString` (every ported module's initializer
    // shares its globals: about 5% of `lean`'s instructions on an empty file went to formatting
    // the names twice).
    share_global_with(symbol, value, find_original);
}

/// The address of the compiled original's global `slean_lean_<symbol>`, or `None` when the
/// binary lacks it (the all-Rust binary, spec 040 FR36): the executable's GNU hash table, else
/// `dlsym` (spec 002 FR22).
pub fn original_addr_if_linked(symbol: &str) -> Option<usize> {
    let p = find_original(&original_name(symbol));
    (!p.is_null()).then_some(p as usize)
}

/// The object constants `init!` steps store (module, symbol, address of the Rust static), for
/// [`check_registrations`].
static INIT_CONSTANTS: std::sync::Mutex<Vec<(&'static str, &'static str, usize)>> =
    std::sync::Mutex::new(Vec::new());

/// Records a constant that `module`'s `init!` steps store into the Rust static at `rust_static`
/// (a `lean_object*` static) and into the original's storage.
pub fn register_init_constant(module: &'static str, symbol: &'static str, rust_static: usize) {
    INIT_CONSTANTS
        .lock()
        .unwrap()
        .push((module, symbol, rust_static));
}

/// spec 016 FR23: whether registrations reach the ports, as a report (`Err` with a violation).
///
/// - Closures: registrations pass closed terms, `static const` closure objects whose function is
///   bound at link time. Every such object of the executable whose function is a Rust-defined
///   entry point must point at the Rust definition, never at the original's `slean_lean_`
///   alias. A scan that finds none over Rust-defined entries fails too.
/// - Constants: every object constant an `init!` step stored must be the same non-null object in
///   the Rust static and in the original's storage, which registrations read.
pub fn check_registrations() -> Result<String, String> {
    let syms = exe_symbols();
    let u32_at = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap()) as usize;
    let u64_at = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    let name_of = |e: &[u8]| -> &[u8] {
        let start = u32_at(e, 0);
        let len = syms.strtab[start..]
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(0);
        &syms.strtab[start..start + len]
    };
    // Function symbols by name (STT_FUNC = 2), at their run-time addresses.
    let mut functions: crate::fx::FxHashMap<&[u8], usize> = Default::default();
    for e in syms.symtab.chunks_exact(24) {
        if e[4] & 0xf == 2 && u64_at(e, 8) != 0 {
            functions.insert(name_of(e), (u64_at(e, 8) as usize).wrapping_add(syms.bias));
        }
    }
    // The originals of Rust-defined entry points (their `slean_lean_` aliases) and the Rust
    // definitions, by address.
    let mut originals: crate::fx::FxHashMap<usize, &[u8]> = Default::default();
    let mut rust: crate::fx::FxHashMap<usize, &[u8]> = Default::default();
    for (&name, &addr) in &functions {
        if let Some(entry) = name.strip_prefix(b"slean_lean_")
            && let Some(&r) = functions.get(entry)
            && r != addr
        {
            originals.insert(addr, entry);
            rust.insert(r, entry);
        }
    }
    let consts = INIT_CONSTANTS.lock().unwrap().clone();
    let (mut reach, mut to_originals) = (0usize, Vec::new());
    let (mut same, mut differ) = (0usize, Vec::new());
    // SAFETY: each scanned symbol is a Lean closed term (`l_…_value`, STT_OBJECT = 1, at least a
    // header and a function pointer long) in the executable's loaded data, so its header byte 7
    // (`m_tag`) and, for a closure (tag 245), its `m_fun` word are readable; each registered
    // constant's address is a `lean_object*` static (`register_init_constant`'s contract).
    unsafe {
        for e in syms.symtab.chunks_exact(24) {
            let name = name_of(e);
            if e[4] & 0xf != 1
                || u64_at(e, 8) == 0
                || u64_at(e, 16) < 16
                || !name.starts_with(b"l_")
                || !name.ends_with(b"_value")
            {
                continue;
            }
            let addr = (u64_at(e, 8) as usize).wrapping_add(syms.bias);
            if *((addr + 7) as *const u8) != 245 {
                continue;
            }
            let fun = *((addr + 8) as *const usize);
            if let Some(entry) = originals.get(&fun) {
                to_originals.push(format!(
                    "{} -> slean_lean_{}",
                    String::from_utf8_lossy(name),
                    String::from_utf8_lossy(entry)
                ));
            } else if rust.contains_key(&fun) {
                reach += 1;
            }
        }
        for &(module, symbol, at) in &consts {
            let r = *(at as *const *mut lean_object);
            let o = original_global(symbol);
            if !r.is_null() && r == o {
                same += 1;
            } else {
                differ.push(format!("{module}: {symbol}: Rust {r:p}, original {o:p}"));
            }
        }
    }
    let shown = |v: &[String]| v.iter().take(20).cloned().collect::<Vec<_>>().join("; ");
    let report = format!(
        "closures: {reach} closed terms over Rust-defined entry points reach the Rust definitions, {} reach originals{}{}; constants: {same} init! constants are the same object in both storages, {} differ{}{}",
        to_originals.len(),
        if to_originals.is_empty() { "" } else { ": " },
        shown(&to_originals),
        differ.len(),
        if differ.is_empty() { "" } else { ": " },
        shown(&differ),
    );
    if to_originals.is_empty() && differ.is_empty() && (reach > 0 || originals.is_empty()) {
        Ok(format!("registrations ok: {report}"))
    } else {
        Err(format!("registrations FAILED: {report}"))
    }
}

/// The evaluator of a nullary declaration's IR body (slean-ir's interpreter), which a binary
/// registers before Lean's initializers run: an `init!` step computes with it a constant of a
/// module whose ported constants the compiled initializer would register (spec 016 FR22).
static CONSTANT_EVALUATOR: OnceLock<fn(&str, &str) -> Result<usize, String>> = OnceLock::new();

/// Registers the constant evaluator (the first registration wins).
pub fn set_constant_evaluator(f: fn(&str, &str) -> Result<usize, String>) {
    let _ = CONSTANT_EVALUATOR.set(f);
}

/// The value (owned) of the nullary declaration `decl` of `module`, computed from its IR by the
/// registered evaluator (`init!`).
pub fn eval_constant(module: &str, decl: &str) -> *mut lean_object {
    eval_constant_bits(module, decl) as usize as *mut lean_object
}

/// As [`eval_constant`], for a declaration of a scalar type: its value's bits.
pub fn eval_constant_bits(module: &str, decl: &str) -> u64 {
    let Some(f) = CONSTANT_EVALUATOR.get() else {
        eprintln!(
            "slean: init! of {module} computes {decl} with the interpreter, which this binary did not register (port::set_constant_evaluator)"
        );
        std::process::abort();
    };
    match f(module, decl) {
        Ok(p) => p as u64,
        Err(e) => {
            eprintln!("slean: init! of {module}: {decl}: {e}");
            std::process::abort();
        }
    }
}

/// The local symbols of the running executable (its ELF `.symtab`), read once: the compiled
/// modules' closed terms (`static const` objects, `lean_obj_once` cells and their `_init_`
/// functions) are local, so `dlsym` cannot find them. Needs an unstripped binary.
struct ExeSymbols {
    /// `.symtab` entries (24 bytes each) and the `.strtab` they name into.
    symtab: Vec<u8>,
    strtab: Vec<u8>,
    /// Run-time address minus link-time address (position-independent executables).
    bias: usize,
}

fn exe_symbols() -> &'static ExeSymbols {
    static SYMS: OnceLock<ExeSymbols> = OnceLock::new();
    SYMS.get_or_init(|| {
        let fail = |what: &str| -> ! {
            eprintln!("slean: cannot read the executable's symbol table ({what}); local aliases need an unstripped binary");
            std::process::abort();
        };
        use std::io::{Read, Seek, SeekFrom};
        let mut f = std::fs::File::open("/proc/self/exe").unwrap_or_else(|_| fail("open"));
        let mut read_at = |off: u64, len: usize| -> Vec<u8> {
            let mut buf = vec![0u8; len];
            f.seek(SeekFrom::Start(off)).unwrap_or_else(|_| fail("seek"));
            f.read_exact(&mut buf).unwrap_or_else(|_| fail("read"));
            buf
        };
        let u16_at = |b: &[u8], o: usize| u16::from_le_bytes([b[o], b[o + 1]]) as usize;
        let u32_at = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
        let u64_at = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        let eh = read_at(0, 64);
        if &eh[0..4] != b"\x7fELF" || eh[4] != 2 {
            fail("not a 64-bit ELF file");
        }
        let (shoff, shentsize, shnum) = (u64_at(&eh, 0x28), u16_at(&eh, 0x3a), u16_at(&eh, 0x3c));
        let sh = read_at(shoff, shentsize * shnum);
        let section = |i: usize| &sh[i * shentsize..(i + 1) * shentsize];
        // SHT_SYMTAB = 2; sh_link is its string table.
        let Some(sym_i) = (0..shnum).find(|&i| u32_at(section(i), 4) == 2) else {
            fail("no .symtab")
        };
        let s = section(sym_i);
        let (sym_off, sym_size, link) = (u64_at(s, 0x18), u64_at(s, 0x20), u32_at(s, 0x28));
        let t = section(link as usize);
        let (str_off, str_size) = (u64_at(t, 0x18), u64_at(t, 0x20));
        let symtab = read_at(sym_off, sym_size as usize);
        let strtab = read_at(str_off, str_size as usize);
        // The bias: where a known global function is now, minus where the symbol table puts it.
        let probe = CString::new("lean_initialize_runtime_module").unwrap();
        // SAFETY: RTLD_DEFAULT lookup.
        let now = unsafe { dlsym(lean_obj::dynsym::RTLD_DEFAULT, probe.as_ptr()) } as usize;
        let mut bias = None;
        for e in symtab.chunks_exact(24) {
            let name = &strtab[u32_at(e, 0) as usize..];
            if name.starts_with(b"lean_initialize_runtime_module\0") && u64_at(e, 8) != 0 {
                bias = Some(now.wrapping_sub(u64_at(e, 8) as usize));
                break;
            }
        }
        let Some(bias) = bias.filter(|_| now != 0) else { fail("no lean_initialize_runtime_module") };
        ExeSymbols { symtab, strtab, bias }
    })
}

/// The run-time addresses of the executable's local symbols `names` (closed terms of `module`'s
/// original, for [`module_init!`]'s `local_aliases` and `once_aliases`). Aborts listing those
/// it lacks.
pub fn local_symbols(module: &str, names: &[String]) -> Vec<*mut c_void> {
    let syms = exe_symbols();
    let mut want: std::collections::HashMap<&[u8], usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_bytes(), i))
        .collect();
    let mut found = vec![std::ptr::null_mut(); names.len()];
    for e in syms.symtab.chunks_exact(24) {
        // STB_LOCAL symbols with a value.
        let value = u64::from_le_bytes(e[8..16].try_into().unwrap());
        if e[4] >> 4 != 0 || value == 0 {
            continue;
        }
        let start = u32::from_le_bytes(e[0..4].try_into().unwrap()) as usize;
        let len = syms.strtab[start..]
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(0);
        if let Some(i) = want.remove(&syms.strtab[start..start + len]) {
            found[i] = (value as usize).wrapping_add(syms.bias) as *mut c_void;
            if want.is_empty() {
                break;
            }
        }
    }
    if !want.is_empty() {
        let mut missing: Vec<&str> = want
            .keys()
            .map(|n| std::str::from_utf8(n).unwrap())
            .collect();
        missing.sort();
        eprintln!(
            "slean: {module}: local symbols of the original not found: {}",
            missing.join(", ")
        );
        std::process::abort();
    }
    found
}

#[cfg(test)]
mod module_init_tests {
    // Compiles `module_init!` with every optional section (the initializers are not run here:
    // they need the compiled originals).
    #[unsafe(no_mangle)]
    pub static mut l_Slean_Test_flag: u8 = 0;
    #[unsafe(no_mangle)]
    pub static mut l_Slean_Test_obj: *mut slean_rt::lean::lean_object = std::ptr::null_mut();

    crate::module_init! {
        module: "Slean.Test",
        names: runtime_initialize_Slean_Test, meta_initialize_Slean_Test, initialize_Slean_Test;
        imports: [];
        globals: [l_Slean_Test_obj];
        scalar_globals: [l_Slean_Test_flag: u8];
        aliases: [];
        runtime: |_| None;
        meta: |_| None;
    }

    #[test]
    fn initializers_exist() {
        let _ = [
            runtime_initialize_Slean_Test as *const (),
            initialize_Slean_Test as *const (),
        ];
    }
}

#[cfg(test)]
mod share_globals_tests {
    use super::{lean_object, original_addr_if_linked, set_original_global, share_global_with};

    /// spec 040 FR36: a module initializer shares the port's globals into the compiled
    /// originals only where they exist. A missing original (the all-Rust binary links none) is
    /// skipped instead of aborting the start-up; an existing one still gets the port's value.
    #[test]
    fn shared_globals_skip_a_missing_original() {
        // Never dereferenced: only stored and compared.
        let v = 0x2a1 as *mut lean_object;
        assert!(!share_global_with("l_Slean_missing", v, |_| {
            std::ptr::null_mut()
        }));
        // The positive control: the original's variable is found and gets the value.
        let mut original: *mut lean_object = std::ptr::null_mut();
        let found = share_global_with("l_Slean_present", v, |name| {
            assert_eq!(name, b"slean_lean_l_Slean_present");
            (&raw mut original).cast()
        });
        assert!(found);
        assert_eq!(original, v);
        // Through dlsym: nothing defines this symbol, and both return instead of aborting.
        set_original_global("l_Slean_no_such_global_anywhere", v);
        assert_eq!(
            original_addr_if_linked("l_Slean_no_such_global_anywhere"),
            None
        );
    }
}

#[cfg(test)]
mod log_cap_tests {
    /// spec 004 FR2: check mode logs the first mismatches of a function in full, then only
    /// count lines at powers of two and ten, so a port that mismatches on every call cannot fill
    /// the disk.
    #[test]
    fn mismatch_logging_is_capped_per_function() {
        use super::logged_in_full;
        assert_eq!(logged_in_full(1), Some(true));
        assert_eq!(logged_in_full(100), Some(true));
        assert_eq!(logged_in_full(101), None);
        assert_eq!(logged_in_full(128), Some(false));
        assert_eq!(logged_in_full(1000), Some(false));
        assert_eq!(logged_in_full(1001), None);
        let logged = (1..=1_000_000u64)
            .filter(|n| logged_in_full(*n).is_some())
            .count();
        assert!(logged < 130, "{logged} lines for a million mismatches");
    }
}

#[cfg(test)]
mod plan_tests {
    use super::{Comparing, Plan, Side, as_side, plan};
    use std::sync::atomic::{AtomicU64, Ordering};

    /// Held by the tests that read the plan: a comparison another test runs would make theirs a
    /// skip.
    static PLAN: std::sync::Mutex<()> = std::sync::Mutex::new(());

    /// Two checked entry points structured as `object` is, calling each other `d` deep: each run
    /// starts a task (a thread here) that calls the other entry point and waits for it. Returns
    /// through `calls` the calls made.
    fn tasked(d: u32, calls: &AtomicU64) {
        calls.fetch_add(1, Ordering::SeqCst);
        if d == 0 {
            return;
        }
        let run = || std::thread::scope(|s| drop(s.spawn(|| tasked_other(d - 1, calls))));
        match plan() {
            Plan::Only(_) => run(),
            Plan::Skip => as_side(Side::Lean, run),
            Plan::Compare => {
                let _comparing = Comparing::begin();
                as_side(Side::Port, run);
                as_side(Side::Lean, run);
            }
        }
    }

    fn tasked_other(d: u32, calls: &AtomicU64) {
        tasked(d, calls)
    }

    /// spec 002 FR10: a task one run of a compared call starts runs outside that run's side; it
    /// runs the original alone, so mutually recursive entry points that start tasks cost two runs
    /// of the outermost call, not 2^depth.
    #[test]
    fn calls_in_tasks_of_a_compared_call_run_one_side() {
        let _plan = PLAN.lock().unwrap_or_else(|e| e.into_inner());
        let calls = AtomicU64::new(0);
        tasked(12, &calls);
        assert_eq!(calls.load(Ordering::SeqCst), 1 + 2 * 12);
        assert_eq!(plan(), Plan::Compare, "nothing is compared any more");
        let skipped = {
            let _comparing = Comparing::begin();
            std::thread::spawn(plan).join().unwrap()
        };
        assert_eq!(skipped, Plan::Skip);
        assert_eq!(std::thread::spawn(plan).join().unwrap(), Plan::Compare);
    }

    /// A checked entry point nested `d` deep, structured as `object` is: compare at the outermost
    /// level (one run of each side), run one side when nested. Returns the calls made.
    fn nested(d: u32, calls: &mut u64) {
        *calls += 1;
        if d == 0 {
            return;
        }
        match plan() {
            Plan::Only(_) | Plan::Skip => nested(d - 1, calls),
            Plan::Compare => {
                as_side(Side::Port, || nested(d - 1, calls));
                as_side(Side::Lean, || nested(d - 1, calls));
            }
        }
    }

    /// spec 002 FR10: nested checked calls run one side only, so checking costs two runs of the
    /// outermost call, not 2^depth; the side is restored after each run, unwinding included.
    /// spec 002 FR13: calls are compared once a command has begun, not while importing.
    #[test]
    fn check_mode_skips_the_imports() {
        // The variable is unset in tests; no command has begun in this test binary yet.
        assert!(!super::in_checked_phase());
        slean_record::note_command_begin();
        assert!(super::in_checked_phase());
    }

    /// spec 002 FR12: a checked function's first calls are compared, then every `every`th; the
    /// count is per function, and the others run the original alone.
    #[test]
    fn check_mode_samples_calls_per_function() {
        let _plan = PLAN.lock().unwrap_or_else(|e| e.into_inner());
        assert!((0..100).all(|n| super::sampled(n, 100, 100)));
        assert!(!(101..200).any(|n| super::sampled(n, 100, 100)));
        assert!(super::sampled(100, 100, 100) && super::sampled(200, 100, 100));
        assert!((0..1000).all(|n| super::sampled(n, 0, 1)), "every call");
        let compared = |f: &str, calls: u64| {
            (0..calls)
                .filter(|_| super::plan_for(f) == Plan::Compare)
                .count()
        };
        // Default rate (the variable is unset in tests): 100, then every 100th.
        assert_eq!(compared("sampled_f", 250), 102);
        assert_eq!(
            compared("sampled_g", 50),
            50,
            "each function counts its own calls"
        );
        as_side(Side::Port, || {
            assert_eq!(super::plan_for("sampled_f"), Plan::Only(Side::Port))
        });
    }

    #[test]
    fn nested_checked_calls_run_one_side() {
        let _plan = PLAN.lock().unwrap_or_else(|e| e.into_inner());
        let mut calls = 0;
        nested(20, &mut calls);
        assert_eq!(calls, 1 + 2 * 20);
        assert_eq!(plan(), Plan::Compare);
        as_side(Side::Port, || {
            assert_eq!(plan(), Plan::Only(Side::Port));
            as_side(Side::Lean, || assert_eq!(plan(), Plan::Only(Side::Lean)));
            assert_eq!(plan(), Plan::Only(Side::Port));
        });
        let r = std::panic::catch_unwind(|| as_side(Side::Lean, || panic!("in a run")));
        assert!(r.is_err());
        assert_eq!(plan(), Plan::Compare);
    }
}

/// spec 002 FR11: starts the original's run of a compared call at the port's starting heartbeat count `h0`, and
/// returns it: both runs then see the same counter, so a result that records it (a write an
/// environment logs, stamped with the count) does not differ by the port's run.
fn lean_from(h0: u64) -> u64 {
    set_heartbeats(h0);
    h0
}

#[cfg(test)]
mod switch_tests {
    use super::{Set, contains, is_all, parse_value};

    /// spec 002 FR21: an entry point's cached answer is the switch's, and stays it.
    #[test]
    fn port_switch_site_cache() {
        let site = std::sync::atomic::AtomicU8::new(0);
        let first = crate::port::enabled_at(&site, "Lean.Nonexistent");
        assert_eq!(first, crate::port::enabled("Lean.Nonexistent"));
        assert_ne!(site.load(std::sync::atomic::Ordering::Relaxed), 0);
        assert_eq!(crate::port::enabled_at(&site, "Lean.Nonexistent"), first);
        assert_eq!(crate::__port_enabled!("Lean.Nonexistent"), first);
    }

    /// spec 002 FR21: `SLEAN_RUST` reads `all`, `none`, module names and `-M` exclusions;
    /// `all,-M` is every port but `M` (it was the literal set {"all", "-M"}, every port off).
    #[test]
    fn port_switch_reads_exclusions() {
        assert_eq!(parse_value("all"), Set::All);
        let all_but = parse_value("all,-Lean.Data.Json.Basic");
        assert!(!contains(&all_but, "Lean.Data.Json.Basic"));
        assert!(contains(&all_but, "Lean.Environment"));
        let two = parse_value(" all , -A,-B ");
        assert!(!contains(&two, "A") && !contains(&two, "B") && contains(&two, "C"));
        let list = parse_value("A,B");
        assert!(contains(&list, "A") && contains(&list, "B") && !contains(&list, "C"));
        let list_but = parse_value("A,B,-B");
        assert!(contains(&list_but, "A") && !contains(&list_but, "B"));
        for none in ["none", "", "A,none"] {
            let n = parse_value(none);
            assert!(
                !contains(&n, "A") && !contains(&n, "Lean.Environment"),
                "{none}"
            );
        }
        // A list naming no port still switches every port off.
        assert!(!contains(&parse_value("bogus"), "Lean.Environment"));
        assert!(contains(&parse_value("none,all"), "Lean.Environment"));
    }

    /// spec 002 FR21, spec 017 FR23: only an unset switch or `all` alone counts as every port in
    /// use (the lazy imported states are off otherwise).
    #[test]
    fn port_switch_all_enabled() {
        assert!(is_all(None));
        assert!(is_all(Some(&parse_value("all"))));
        assert!(is_all(Some(&parse_value("none,all"))));
        assert!(!is_all(Some(&parse_value("all,-Lean.Environment"))));
        assert!(!is_all(Some(&parse_value("Lean.Environment"))));
        assert!(!is_all(Some(&parse_value("none"))));
    }
}
