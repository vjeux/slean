//! The plumbing of the Rust port's entry points (PORTING.md, "How a port plugs in"): every ported
//! module is always in use (the port switch, `SLEAN_RUST`, and the cross-checks against the
//! compiled originals, `SLEAN_RUST_CHECK` and `SLEAN_BUILTIN_CHECK`, were deleted with the hybrid
//! build, PLAN Phase 1 #4, Dec 13).
//!
//! The compiled originals that stay linked (Init's, Std's and Lake's, whose compiled callers read
//! the ported modules' globals) are still resolved by name: [`set_original_global`] shares a
//! port's value with them, and [`original`] and [`original_global`] reach them (spec 002 FR22).

use slean_rt::lean::*;
use std::ffi::{CString, c_void};
use std::sync::OnceLock;
use std::sync::atomic::Ordering;

/// With `SLEAN_LOG=originals=<file>`, appends each symbol looked up at run time (a compiled
/// original, `slean_lean_<symbol>`) to the file, one per line (spec 007 FR4): the originals a run reaches, for
/// `cargo xtask link-check --discover` (spec 040 FR27). Each lookup site resolves once.
fn log_original(name: &[u8]) {
    static LOG: OnceLock<Option<slean_config::LogTarget>> = OnceLock::new();
    if let Some(t) = LOG.get_or_init(|| slean_config::log("originals")) {
        t.write(&format!("{}\n", String::from_utf8_lossy(name)));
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
/// `dlsym`'s; null when neither has it. The lookup is logged for `SLEAN_LOG=originals`.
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
        // A binary with no compiled original (the all-Rust binary, spec 040 FR36): an initializer
        // is a no-op (spec 002 FR30: nothing is compiled from IR).
        if is_module_initializer(symbol) {
            let f: extern "C" fn(u8) -> *mut lean_object = noop_initializer;
            // SAFETY: the caller asks for an initializer, of type `extern "C" fn(u8) -> O`.
            return unsafe {
                std::mem::transmute_copy::<extern "C" fn(u8) -> *mut lean_object, F>(&f)
            };
        }
        eprintln!("slean: slean_lean_{symbol} is not linked");
        std::process::abort();
    }
    // SAFETY: a found symbol is a function of type `F` (the caller's contract).
    unsafe { std::mem::transmute_copy::<*mut c_void, F>(&p) }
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
/// error, whose IO result it returns. The runtime initializer first points each of the `aliases`
/// (`SyncPtr` globals of static objects) at the original's object, so that objects built by the
/// port and by compiled code share one identity, as in Lean, where there is one copy (sharing is
/// visible in .olean files); after the initializers ran, the listed `globals` are shared into
/// the originals that stay linked ([`set_original_global`]).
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
/// after `globals`, shared the same way.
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
        // Constants a port defines (export!'s `global`): set by the port's body (spec 016 FR13).
        $(ported_globals: [$($pg:ident),* $(,)?];)?
        aliases: [$($alias:ident),* $(,)?];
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
            // spec 031 FR85: skipped while initializers are deferred (`port::begin_deferral`).
            pub static mut DEFERRED: bool = false;
        }

        #[allow(unused_variables)]
        // SAFETY: initialization runs once, before Lean code reads these aliases; each becomes the
        // address of the original's own global (`original_global`), which lives for the process.
        unsafe fn __alias_statics() {
            $(
                unsafe { $alias = $crate::statics::SyncPtr($crate::port::original_global(stringify!($alias))) };
            )*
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
            let body: fn(u8) -> Option<*mut lean_object> = $runtime;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces.
            unsafe {
                // Static objects the port shares with the original (one identity for both).
                __alias_statics();
                if __module_init::RUNTIME {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                // spec 031 FR85: a deferred module, by name or as an importer of one, is left
                // uninitialized for a later call.
                if $crate::port::deferring()
                    && (__module_init::DEFERRED || $crate::port::defer_by_name($module))
                {
                    __module_init::DEFERRED = true;
                    $crate::port::note_deferred();
                    return lean_io_result_mk_ok(lean_box(0));
                }
                __module_init::RUNTIME = true;
                let __deferred = $crate::port::deferred_count();
                __module_init::lean_initialize_runtime_module();
                $(
                    let res = __module_init::rt::$rimp(builtin);
                    if lean_io_result_is_error(res) {
                        return res;
                    }
                    lean_dec_ref(res);
                )*
                if $crate::port::deferring()
                    && $crate::port::deferred_count() != __deferred
                    && !$crate::port::init_independent($module)
                {
                    __module_init::RUNTIME = false;
                    __module_init::DEFERRED = true;
                    $crate::port::note_deferred();
                    return lean_io_result_mk_ok(lean_box(0));
                }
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
            let body: fn(u8) -> Option<*mut lean_object> = $meta_body;
            // SAFETY: called once by Lean's module initialization with the `builtin` flag, as the
            // compiled initializer it replaces.
            unsafe {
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
                if __module_init::INIT {
                    return lean_io_result_mk_ok(lean_box(0));
                }
                // spec 031 FR85: as the runtime initializer, while initializers are deferred.
                if $crate::port::deferring()
                    && (__module_init::DEFERRED || $crate::port::defer_by_name($module))
                {
                    __module_init::DEFERRED = true;
                    $crate::port::note_deferred();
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
/// found by `lookup`), so that compiled code reading the original's global (Init's, Std's and
/// Lake's, which stay linked) sees the state the port's initializer created (the same `IO.Ref`s,
/// ...). Returns whether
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
///   alias. A scan that finds no closed-term closure at all fails too (a broken scan). Since the
///   all-Rust link (spec 040 FR36) the only compiled code is Init's and Std's, whose closed terms
///   may name no Rust-defined entry point.
/// - Constants: every object constant an `init!` step stored must be the same non-null object in
///   the Rust static and in the original's storage, which registrations read, when the binary
///   links that original (Init's and Std's ported declarations; the all-Rust binary links none of
///   Lean's or Lake's, spec 040 FR36, so their constants have only the Rust static and are
///   counted apart).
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
    let (mut reach, mut to_originals, mut scanned) = (0usize, Vec::new(), 0usize);
    let (mut same, mut differ, mut rust_only) = (0usize, Vec::new(), 0usize);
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
            scanned += 1;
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
            let Some(storage) = original_addr_if_linked(symbol) else {
                rust_only += 1;
                continue;
            };
            let o = *(storage as *const *mut lean_object);
            if !r.is_null() && r == o {
                same += 1;
            } else {
                differ.push(format!("{module}: {symbol}: Rust {r:p}, original {o:p}"));
            }
        }
    }
    let shown = |v: &[String]| v.iter().take(20).cloned().collect::<Vec<_>>().join("; ");
    let report = format!(
        "closures: {scanned} closed-term closures scanned, {reach} over Rust-defined entry points reach the Rust definitions, {} reach originals{}{}; constants: {same} init! constants are the same object in both storages, {} differ{}{}, {rust_only} have no linked original",
        to_originals.len(),
        if to_originals.is_empty() { "" } else { ": " },
        shown(&to_originals),
        differ.len(),
        if differ.is_empty() { "" } else { ": " },
        shown(&differ),
    );
    if to_originals.is_empty() && differ.is_empty() && scanned > 0 {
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
            eprintln!("slean: cannot read the executable's symbol table ({what}); the registrations check needs an unstripped binary");
            std::process::abort();
        };
        use std::io::{Read, Seek, SeekFrom};
        let mut f = std::env::current_exe()
            .and_then(std::fs::File::open)
            .unwrap_or_else(|_| fail("open"));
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
        let now = lean_obj::dynsym::dlsym_addr(&probe);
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

/// Whether `symbol` is a module initializer (`initialize_<M>`, `runtime_initialize_<M>`,
/// `meta_initialize_<M>`).
fn is_module_initializer(symbol: &str) -> bool {
    symbol.starts_with("initialize_")
        || symbol.starts_with("runtime_initialize_")
        || symbol.starts_with("meta_initialize_")
}

/// spec 002 FR30: the initializer of a module whose compiled original the binary lacks (the all-Rust
/// binary, spec 040 FR36): an `IO` success.
extern "C" fn noop_initializer(_builtin: u8) -> *mut lean_object {
    // SAFETY: allocating the result object, as any initializer does.
    unsafe { crate::__lean::lean_io_result_mk_ok(crate::__lean::lean_box(0)) }
}

#[cfg(test)]
mod initializer_tests {
    /// spec 002 FR30: a module initializer an all-Rust binary lacks is recognized by its name (and
    /// only those).
    #[test]
    fn initializers_are_recognized_by_name() {
        assert!(super::is_module_initializer("runtime_initialize_Std_Time"));
        assert!(super::is_module_initializer("initialize_Init_Prelude"));
        assert!(!super::is_module_initializer("l_Std_initialize"));
    }
}

// ----- spec 031 FR85: deferred module initialization.

/// Whether module initializers are being deferred ([`begin_deferral`]).
static DEFERRING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// How many times an initializer was skipped, deferred: an importer compares it around its imports'
/// initializers to learn whether one of them is deferred.
static DEFERRED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// The modules deferred by name, and those initialized even when one of their imports is
/// deferred (their initializers read nothing a deferred module sets).
static DEFERRAL: OnceLock<(fn(&str) -> bool, fn(&str) -> bool)> = OnceLock::new();

/// spec 031 FR85: until [`end_deferral`], skips the initializers of the modules `defer` names and
/// of their importers, except those `independent` names (whose initializers read nothing of a
/// deferred module): each such initializer returns without marking its module initialized, so
/// that calling it again once the deferral ended initializes it (`lake` defers Lean's frontend
/// until it elaborates a `lakefile.lean`).
pub fn begin_deferral(defer: fn(&str) -> bool, independent: fn(&str) -> bool) {
    let _ = DEFERRAL.set((defer, independent));
    DEFERRING.store(true, Ordering::SeqCst);
}

/// Ends [`begin_deferral`]'s deferral: initializers run as usual from then on. Returns whether
/// any was deferred.
pub fn end_deferral() -> bool {
    DEFERRING.store(false, Ordering::SeqCst);
    DEFERRED.load(Ordering::SeqCst) > 0
}

#[doc(hidden)]
pub fn deferring() -> bool {
    DEFERRING.load(Ordering::Relaxed)
}

#[doc(hidden)]
pub fn defer_by_name(module: &str) -> bool {
    DEFERRAL.get().is_some_and(|(d, _)| d(module))
}

#[doc(hidden)]
pub fn init_independent(module: &str) -> bool {
    DEFERRAL.get().is_some_and(|(_, i)| i(module))
}

#[doc(hidden)]
pub fn note_deferred() {
    DEFERRED.fetch_add(1, Ordering::SeqCst);
}

#[doc(hidden)]
pub fn deferred_count() -> usize {
    DEFERRED.load(Ordering::SeqCst)
}

/// What a program that defers Lean's frontend ([`begin_deferral`]) runs before the frontend is
/// first needed ([`frontend_needed`]).
static FRONTEND_HOOK: OnceLock<fn()> = OnceLock::new();

/// spec 031 FR85: registers what initializes the deferred frontend (`lake`'s
/// `ensure_frontend`).
pub fn set_frontend_hook(hook: fn()) {
    let _ = FRONTEND_HOOK.set(hook);
}

/// spec 031 FR85: Lean's frontend is about to be used (modules are imported into an environment:
/// their extensions and attribute implementations are the frontend's modules' registrations): runs
/// the hook a program that deferred the frontend registered, if any.
pub fn frontend_needed() {
    if let Some(hook) = FRONTEND_HOOK.get() {
        hook();
    }
}
