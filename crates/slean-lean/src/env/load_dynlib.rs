//! Lean/LoadDynlib.lean: loading a shared library for the interpreter (`loadDynlib`,
//! `@[export lean_load_dynlib]`) and a plugin with its initializer (`loadPlugin`,
//! `@[export lean_load_plugin]`), over the runtime's `Dynlib` externs (`lean_dynlib_load`,
//! `lean_dynlib_get`, `lean_dynlib_symbol_run_as_init`).

use lean_obj::{LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::prelude::*;

/// Whether a library other than slean's own was loaded (`loadDynlib`, or a plugin): its code may
/// change the builtin tables before an import, so that an import image does not restore its
/// initializers' state over them (spec 011 FR19).
static FOREIGN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether [`load_dynlib`] or [`load_plugin`] loaded a library other than slean's own.
pub fn any_loaded() -> bool {
    FOREIGN.load(std::sync::atomic::Ordering::Relaxed)
}

/// `loadDynlib path`: `Dynlib.load path`, the handle then marked persistent (Lean never unloads a
/// library).
#[lean_obj::lean_export("Lean.loadDynlib", symbol = "lean_load_dynlib", io, boxed)]
pub fn load_dynlib(path: FilePath) -> Result<(), IoError> {
    FOREIGN.store(true, std::sync::atomic::Ordering::Relaxed);
    let dynlib = lean_types::externs::lean::load_dynlib::load(&path)?;
    let _ = lean_types::externs::init::system::io::mark_persistent(dynlib);
    Ok(())
}

/// The default initializer of the plugin at `path` (a real path): `initialize_<stem>`, the stem
/// without a `lib` prefix and a `_shared` suffix.
fn default_init_fn(path: &FilePath) -> Result<LString, IoError> {
    let Some(stem) = slean_init::system::init::system::file_path::file_stem(path.clone())
        .get()
        .cloned()
    else {
        return Err(IoError::user_error(LString::new(&format!(
            "error, plugin has invalid file name '{}'",
            path.to_string().as_str()
        ))));
    };
    let s = stem.as_str();
    let s = s.strip_prefix("lib").unwrap_or(s);
    let s = s.strip_suffix("_shared").unwrap_or(s);
    Ok(LString::new(&format!("initialize_{s}")))
}

/// spec 035 FR10: whether `path` (a real path) is this toolchain's own `libleanshared`, which Lake
/// names as a plugin under a stock name (`lib/lean/libLake_shared.so`, a link to it): Lean and
/// Lake are this process, already loaded, their modules initialized as they are imported.
fn is_own_library(path: &FilePath) -> bool {
    let Ok(exe) = std::env::current_exe() else {
        return false;
    };
    let Some(root) = exe.parent().and_then(std::path::Path::parent) else {
        return false;
    };
    let own = root
        .join("lib")
        .join("lean")
        .join(format!("libleanshared{}", std::env::consts::DLL_SUFFIX));
    std::fs::canonicalize(own)
        .is_ok_and(|own| own == std::path::Path::new(path.to_string().as_str()))
}

/// `loadPlugin path initFn?`: loads the library at `path`'s real path and runs its initializer
/// (`initFn?`, else [`default_init_fn`]), the handle marked persistent first so that what the
/// initializer stores is never collected with it. This toolchain's own library is this process
/// (spec 035 FR10): loaded under the name given (which reveals the package it stands for, the
/// `Dynlib.load` of slean-frontend), its initializer not run: the package's modules are
/// initialized as they are imported.
#[lean_obj::lean_export("Lean.loadPlugin", symbol = "lean_load_plugin", io, boxed)]
pub fn load_plugin(path: FilePath, init_fn: lean_types::Option<LString>) -> Result<(), IoError> {
    let given = path.clone();
    let path = lean_types::externs::init::system::io::real_path(path)?;
    let own = is_own_library(&path);
    if !own {
        FOREIGN.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let name = match (own, init_fn.get()) {
        (true, _) => None,
        (false, Some(n)) => Some(n.clone()),
        (false, None) => Some(default_init_fn(&path)?),
    };
    let dynlib: Obj =
        lean_types::externs::lean::load_dynlib::load(if own { &given } else { &path })?;
    let Some(name) = name else {
        let _ = lean_types::externs::init::system::io::mark_persistent(dynlib);
        return Ok(());
    };
    let Some(sym) = lean_types::externs::lean::load_dynlib::get_q(&dynlib, &name)
        .get()
        .cloned()
    else {
        return Err(IoError::user_error(LString::new(&format!(
            "error loading plugin, initializer not found '{}'",
            name.as_str()
        ))));
    };
    let dynlib = lean_types::externs::init::system::io::mark_persistent(dynlib);
    lean_types::externs::lean::load_dynlib::run_as_init(&dynlib, &sym)?;
    Ok(())
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.LoadDynlib.0.Lean.DynlibImpl", module = "Lean.LoadDynlib")] pub c_l_private_lean_loaddynlib_0_lean_dynlibimpl "_private.Lean.LoadDynlib.0.Lean.DynlibImpl" = { boxed(0) } }
}
