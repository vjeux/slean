//! Port of Lean v4.36.0's `src/library/dynlib.cpp` (Copyright Microsoft Corporation, Apache
//! 2.0; authors Leonardo de Moura, Mac Malone): `Lean.Dynlib.load`, `get?` and
//! `Symbol.runAsInit` on `dlopen`/`dlsym` (Linux).

use slean_base::sync::OnceLock;
use slean_rt::lean::*;
#[cfg(unix)]
use std::ffi::c_int;
use std::ffi::{CStr, c_char, c_void};

#[cfg(unix)]
unsafe extern "C" {
    fn dlopen(filename: *const c_char, flag: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dlerror() -> *mut c_char;
}

#[cfg(windows)]
unsafe extern "system" {
    fn LoadLibraryA(lpLibFileName: *const c_char) -> *mut c_void;
    fn GetModuleHandleA(lpModuleName: *const c_char) -> *mut c_void;
    fn GetProcAddress(hModule: *mut c_void, lpProcName: *const c_char) -> *mut c_void;
    fn FreeLibrary(hLibModule: *mut c_void) -> i32;
    fn GetLastError() -> u32;
}

unsafe extern "C-unwind" {
    /// `IO.userError`'s export (`src/Init/System/IOError.lean`): consumes the message.
    pub(crate) fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object;
}

#[cfg(unix)]
const RTLD_LAZY: c_int = 0x1;
#[cfg(unix)]
const RTLD_GLOBAL: c_int = 0x100;

unsafe extern "C-unwind" fn dynlib_finalizer(h: *mut c_void) {
    // There is no sensible way to handle errors here (the same decision as Rust's libloading).
    // SAFETY: `h` is the handle returned for this external object, closed once when Lean frees
    // the object (skipping the current process handle on Windows, which must not be freed).
    unsafe {
        #[cfg(unix)]
        dlclose(h);
        #[cfg(windows)]
        if !h.is_null() && h != GetModuleHandleA(std::ptr::null()) {
            FreeLibrary(h);
        }
    };
}

unsafe extern "C-unwind" fn noop_foreach(_val: *mut c_void, _fn: *mut lean_object) {}

unsafe extern "C-unwind" fn noop_finalizer(_h: *mut c_void) {}

/// The external classes of library handles and symbols (C++ `initialize_dynlib`).
fn classes() -> (*mut lean_external_class, *mut lean_external_class) {
    static CLASSES: OnceLock<(usize, usize)> = OnceLock::new();
    let (a, b) = *CLASSES.get_or_init(|| {
        (
            lean_register_external_class(Some(dynlib_finalizer), Some(noop_foreach)) as usize,
            lean_register_external_class(Some(noop_finalizer), Some(noop_foreach)) as usize,
        )
    });
    (a as *mut lean_external_class, b as *mut lean_external_class)
}

fn io_error(msg: &str) -> *mut lean_object {
    // SAFETY: `msg` is valid UTF-8 of `msg.len()` bytes; `lean_mk_io_user_error` consumes the
    // new string and the result wraps the new error.
    unsafe {
        let s = lean_mk_string_from_bytes(msg.as_ptr() as *const c_char, msg.len());
        lean_io_result_mk_error(lean_mk_io_user_error(s))
    }
}

fn last_dl_error() -> String {
    // SAFETY: `dlerror` (Unix) returns null or a NUL-terminated message valid until the next dl
    // call on this thread, copied before any; `GetLastError` (Windows) returns the thread's code.
    unsafe {
        #[cfg(unix)]
        {
            let e = dlerror();
            if e.is_null() {
                String::new()
            } else {
                CStr::from_ptr(e).to_string_lossy().into_owned()
            }
        }
        #[cfg(windows)]
        {
            format!("Windows error {}", GetLastError())
        }
    }
}

/// spec 015 FR18 (perf-jit, slean-ir's plugin shim): before the library `file` is opened, the
/// SONAME stubs of Lean's shared libraries, and the functions it imports that this binary lacks
/// (Lean's specializations, on a binary without Lean's compiled code) compiled from their IR,
/// loaded first; a failure leaves the load as it was, noted in the probe log.
fn prepare(file: &CStr) {
    let file = file.to_string_lossy();
    match slean_ir::jit::shim::prepare(std::path::Path::new(&*file)) {
        Ok(None) => {}
        Ok(Some(lib)) => slean_ir::probe::line(&format!("plugin-shim\t{file}\t{}", lib.display())),
        Err(e) => slean_ir::probe::line(&format!("plugin-shim-error\t{file}\t{e}")),
    }
}

/// spec 035 FR10: the Lean package a stock shared library's name stands for, the one its default
/// plugin initializer names (`lib/lean/libLake_shared.so`: `Lake`, as `initialize_Lake`): the file
/// stem without a `lib` prefix and a `_shared` suffix. None for Lean's own (`libleanshared`,
/// `libleanshared_1`, ...), which no tool hides.
fn own_library_package(file: &str) -> Option<String> {
    let stem = std::path::Path::new(file).file_stem()?.to_str()?;
    let stem = stem.strip_prefix("lib").unwrap_or(stem);
    let package = stem.strip_suffix("_shared")?;
    (!package.is_empty()).then(|| package.to_string())
}

/// spec 044 FR43: the error of a run that is about to load the library `name` in a process it shares with
/// others, which would find its functions: the run leaves, to start over in a process of its own; or
/// it can't any more, and its next one will have such a process.
fn not_here(name: &str) -> String {
    if slean_rt::session::leave("a native library") {
        return "the run of this file is over".into();
    }
    let why = match slean_rt::runs::note_needs_own_process() {
        true => {
            "a module that loads one runs in a process of its own, and this one has already \
             written a file or started a program. Run `lake build` again: it then runs in one from \
             the start"
        }
        false => {
            "this code runs in one process with others', and a library is its process's. `lean` \
             loads it when it runs the file by itself"
        }
    };
    format!("error loading library, {name}: {why}")
}

/// `Dynlib.load : System.FilePath → IO Dynlib`: `path` borrowed. spec 035 FR10: slean's own
/// `libleanshared` (the toolchain's `lib/lean/libLake_shared.so` and Lean's other shared libraries
/// are names of it) is this process: a second slean, with a runtime of its own, is never loaded;
/// the handle is the process's.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_dynlib_load(path: *mut lean_object) -> *mut lean_object {
    slean_rt::observe::outside();
    // Both dynlibs and plugins are loaded with RTLD_GLOBAL, so the interpreter finds plugin
    // definitions that are also imported.
    // SAFETY: `path` is a borrowed Lean string, its C string valid while it lives; a null file
    // name opens the process itself.
    let h = unsafe {
        let file = lean_string_cstr(path) as *const c_char;
        let name = CStr::from_ptr(file).to_string_lossy().into_owned();
        if slean_rt::session::shares_process() {
            return io_error(&not_here(&name));
        }
        if slean_ir::abi::is_slean_library(std::path::Path::new(&name)) {
            // The package the name stands for (`libLake_shared` for Lake) is this process's:
            // its code, which the tool may hide, is found again (spec 035 FR10).
            if let Some(package) = own_library_package(&name) {
                slean_ir::abi::reveal_package(&package);
            }
            #[cfg(unix)]
            let handle = dlopen(std::ptr::null(), RTLD_LAZY | RTLD_GLOBAL);
            #[cfg(windows)]
            let handle = GetModuleHandleA(std::ptr::null());
            handle
        } else {
            // spec 044 FR41: native code may do anything
            slean_rt::runs::effect();
            // spec 043 FR20: before the library's own initializers run
            slean_base::natives::note_foreign_code();
            let handle = slean_rt::session::alone(|| {
                prepare(CStr::from_ptr(file));
                slean_base::natives::note_library(&name);
                #[cfg(unix)]
                let handle = dlopen(file, RTLD_LAZY | RTLD_GLOBAL);
                #[cfg(windows)]
                let handle = LoadLibraryA(file);
                handle
            });
            // spec 017 FR72: before Lean calls any of its code
            if !handle.is_null() && !slean_ir::abi::tells(handle, std::path::Path::new(&name)) {
                slean_base::natives::note_silent_code();
            }
            handle
        }
    };
    if h.is_null() {
        return io_error(&format!("error loading library, {}", last_dl_error()));
    }
    // (its module initializers, if any, are the process's now)
    slean_ir::abi::note_initializers_changed();
    // SAFETY: a new external object of the library class owning the handle `h`.
    unsafe { lean_io_result_mk_ok(lean_alloc_external(classes().0, h)) }
}

/// `Dynlib.get? : (dynlib : Dynlib) → String → Option dynlib.Symbol`: arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_dynlib_get(
    dynlib: *mut lean_object,
    name: *mut lean_object,
) -> *mut lean_object {
    // SAFETY: `dynlib` is a borrowed external object of the library class (its data is the
    // handle), `name` a borrowed NUL-terminated Lean string; the result is a new `Option`.
    unsafe {
        let handle = lean_get_external_data(dynlib);
        let sym_name = lean_string_cstr(name) as *const c_char;
        #[cfg(unix)]
        let sym = {
            // A valid symbol's address can be NULL: `dlerror` tells failures apart.
            dlerror();
            let sym = dlsym(handle, sym_name);
            if !dlerror().is_null() {
                return lean_box(0);
            }
            sym
        };
        #[cfg(windows)]
        let sym = {
            let sym = if handle == GetModuleHandleA(std::ptr::null()) {
                slean_rt::lookup_process_symbol(CStr::from_ptr(sym_name))
            } else {
                GetProcAddress(handle, sym_name)
            };
            if sym.is_null() {
                return lean_box(0);
            }
            sym
        };
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, lean_alloc_external(classes().1, sym));
        r
    }
}

/// `Dynlib.Symbol.runAsInit : {dynlib : Dynlib} → dynlib.Symbol → IO Unit`: runs a module
/// initializer as builtin; arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_dynlib_symbol_run_as_init(
    _dynlib: *mut lean_object,
    sym: *mut lean_object,
) -> *mut lean_object {
    slean_rt::observe::outside();
    // SAFETY: `sym` is a borrowed external object of the symbol class whose data is the address
    // of a module initializer (`Symbol.runAsInit`'s contract), of type
    // `lean_object* (uint8_t builtin)`.
    unsafe {
        let init_fn: unsafe extern "C" fn(u8) -> *mut lean_object =
            std::mem::transmute(lean_get_external_data(sym));
        init_fn(1)
    }
}

#[cfg(test)]
mod tests {
    use super::own_library_package;

    /// spec 035 FR10: a stock library name stands for the package its plugin initializer names.
    #[test]
    fn stock_library_names_stand_for_their_package() {
        assert_eq!(
            own_library_package("/t/lib/lean/libLake_shared.so").as_deref(),
            Some("Lake")
        );
        assert_eq!(
            own_library_package("libInit_shared.dylib").as_deref(),
            Some("Init")
        );
        assert_eq!(own_library_package("/t/lib/lean/libleanshared.so"), None);
        assert_eq!(own_library_package("libleanshared_1.so"), None);
    }
}
