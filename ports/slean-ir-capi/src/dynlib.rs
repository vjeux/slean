//! Port of Lean v4.37.0's `src/library/dynlib.cpp` (Copyright Microsoft Corporation, Apache
//! 2.0; authors Leonardo de Moura, Mac Malone): `Lean.Dynlib.load`, `get?` and
//! `Symbol.runAsInit` on `dlopen`/`dlsym` (Linux).

use slean_base::sync::OnceLock;
use slean_ir::abi::Object;
use slean_ir::jit::plugin;
use slean_os::objects;
use slean_rt::lean::*;
#[cfg(unix)]
use std::ffi::c_int;
use std::ffi::{CStr, c_char, c_void};
use std::path::Path;

#[cfg(unix)]
unsafe extern "C" {
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
}

#[cfg(windows)]
unsafe extern "system" {
    fn GetModuleHandleA(lpModuleName: *const c_char) -> *mut c_void;
    fn GetProcAddress(hModule: *mut c_void, lpProcName: *const c_char) -> *mut c_void;
    fn FreeLibrary(hLibModule: *mut c_void) -> i32;
}

unsafe extern "C-unwind" {
    /// `IO.userError`'s export (`src/Init/System/IOError.lean`): consumes the message.
    pub(crate) fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object;
}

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

/// spec 035 FR10: whether the library `path` (`System.FilePath`) is slean's own, this toolchain's or another's ([`slean_ir::abi::is_slean_library`]).
///
/// # Safety
/// Called with a valid borrowed object.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_is_own_library(path: *mut lean_object) -> u8 {
    // SAFETY: a borrowed Lean string (the caller's contract), its C string valid while it lives.
    let path = unsafe { CStr::from_ptr(lean_string_cstr(path) as *const c_char) };
    slean_ir::abi::is_slean_library(Path::new(&*path.to_string_lossy())).into()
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
    // SAFETY: `path` is a borrowed Lean string, its C string valid while it lives.
    let (file, name) = unsafe {
        let file = lean_string_cstr(path) as *const c_char;
        (file, CStr::from_ptr(file).to_string_lossy().into_owned())
    };
    // SAFETY: as above; a null file name opens the process itself.
    let h = unsafe {
        // spec 044 FR43: others in this process would find its functions
        if let Err(why) = slean_rt::runs::own_process("a native library", "loads a library") {
            return io_error(&format!("error loading library, {name}: {why}"));
        }
        if slean_ir::abi::is_slean_library(std::path::Path::new(&name)) {
            // The package the name stands for (`libLake_shared` for Lake) is this process's:
            // its code, which the tool may hide, is found again (spec 035 FR10).
            if let Some(package) = own_library_package(&name) {
                slean_ir::abi::reveal_package(&package);
            }
            objects::process()
        } else {
            // spec 044 FR41: native code may do anything
            slean_rt::runs::effect();
            // spec 043 FR20: before the library's own initializers run
            slean_base::natives::note_foreign_code();
            slean_rt::session::alone(|| {
                slean_base::natives::note_library(&name);
                let before = Object::libraries();
                // spec 015 FR18: with what it calls of Lean's own library and this program lacks
                let handle = plugin::load(Path::new(&name), || {
                    objects::load(CStr::from_ptr(file), false)
                })?;
                let mut now = Object::libraries();
                now.retain(|o| !before.contains(o));
                if let Err(why) = plugin::came_along(Path::new(&name), &now) {
                    // (whoever takes the error would find its functions, and the next load of the file would be none)
                    objects::unload(handle);
                    return Err(why);
                }
                Ok(handle)
            })
        }
    };
    let h = match h {
        Ok(h) => h,
        // (`dlopen` itself says which library)
        Err(why) if cfg!(windows) => {
            return io_error(&format!("error loading library {name}: {why}"));
        }
        Err(why) => return io_error(&format!("error loading library, {why}")),
    };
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
            objects::last_error();
            let sym = dlsym(handle, sym_name);
            if objects::last_error().is_some() {
                return lean_box(0);
            }
            sym
        };
        #[cfg(windows)]
        let sym = {
            let sym = if handle == GetModuleHandleA(std::ptr::null()) {
                objects::symbol(CStr::from_ptr(sym_name))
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
