//! spec 015 FR21, FR85 (in slean-lake, the one Lake: spec 031 FR84): the libraries Lake precompiles
//! (`precompileModules`, `precompileLibrary`, an importer's `precompileImports`) that run from their
//! modules' IR, on slean's JIT, without a shared library: those of Lean code alone that need the native code
//! of a downloaded package, which is never loaded (spec 031 FR18), and with `SLEAN_TUNE=precompile=memory`
//! all of Lean code alone. Lake's import libraries of such a library are never built or loaded
//! ([`never_loaded`]), and importers' traces have the library's modules in their place (FR76). An
//! importer's `lean` gets the modules whose native initializers Lake would have loaded in
//! `SLEAN_INTERNAL_NATIVE_IMPORTS` (perf-jit's contract: slean-compiler-ir runs their `[builtin_init]`
//! initializers). `SLEAN_TUNE=precompile=clang`: no library does (the oracle's Lake parity, spec 040
//! FR50).

use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi;
use slean_base::sync::{LazyLock, Mutex};
use std::collections::{HashMap, HashSet};

/// Whether the libraries of Lean code alone run from their IR, as `SLEAN_TUNE=precompile=` says (`memory`:
/// all, `clang`: none); `None`: those that need a downloaded package's native code.
pub fn wanted() -> Option<bool> {
    wanted_by(slean_base::tune::<String>("precompile").as_deref())
}

/// [`wanted`] for `SLEAN_TUNE`'s `precompile` value.
fn wanted_by(value: Option<&str>) -> Option<bool> {
    match value {
        Some("memory") => Some(true),
        Some("clang") => Some(false),
        _ => None,
    }
}

/// [`note_native_lib`]'s answers, by the library's shared library's path.
static NATIVE: LazyLock<Mutex<HashMap<String, bool>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// The import libraries never built or loaded, by path ([`note_never_loaded`]).
static NEVER_LOADED: LazyLock<Mutex<HashSet<String>>> =
    LazyLock::new(|| Mutex::new(HashSet::new()));

/// A module whose native initializers a `lean` run runs: its library directory and its name.
pub type NativeImport = (std::path::PathBuf, slean_ir::name::Name);

/// The modules whose native initializers each module's `lean` runs, by the module's setup file
/// ([`set_native_imports`]).
static IMPORTS: LazyLock<Mutex<HashMap<String, Vec<NativeImport>>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// [`NATIVE`]'s key of the `LeanLib` `lib`.
fn key(lib: &Obj) -> String {
    let file = crate::config::lean_lib::shared_lib_file(lib.clone());
    file.to_string().as_str().to_string()
}

/// Whether the `LeanLib` `lib`, which Lake precompiles, runs from its IR, once that is known.
pub fn known_native_lib(lib: &Obj) -> Option<bool> {
    let known = NATIVE.lock().unwrap_or_else(|e| e.into_inner());
    known.get(&key(lib)).copied()
}

/// Notes that `lib`, which Lake precompiles, runs from its IR when that is `wanted` and it is of Lean code
/// alone ([`pure_lean`]); whether it does.
pub fn note_native_lib(lib: &Obj, wanted: bool) -> bool {
    let v = wanted && pure_lean(lib);
    let mut known = NATIVE.lock().unwrap_or_else(|e| e.into_inner());
    known.insert(key(lib), v);
    v
}

/// Whether the library `lib` is of Lean code alone: its package declares no `extern_lib` (Lake links that
/// native code into its shared libraries), neither it nor its package links native code (`moreLinkObjs`,
/// `moreLinkLibs`, `moreLinkArgs`), and none of its modules has an extern symbol slean cannot call
/// (perf-jit's detector, over the modules' sources and the IR of those built).
fn pure_lean(lib: &Obj) -> bool {
    let pkg = crate::config::lean_lib::lib_package(lib);
    if !crate::config::config_target::extern_libs(pkg).is_empty()
        || crate::config::lean_lib::links_native_code(lib)
    {
        return false;
    }
    let Ok(mods) = crate::config::module::lean_lib_get_module_array(lib.clone()) else {
        return false;
    };
    let path = |f: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(f.to_string().as_str())
    };
    let sources: Vec<_> = (mods.iter())
        .map(|m| path(crate::config::module::lean_file(m.clone())))
        .collect();
    let modules: Vec<_> = mods.iter().map(native_import).collect();
    let externs = slean_ir::custom_externs_in_sources(&sources)
        .and_then(|mut e| {
            e.extend(slean_ir::custom_externs(&modules)?);
            Ok(e)
        })
        .unwrap_or_else(|e| vec![e]);
    externs.is_empty()
}

/// Notes that the import library at `path` is never built or loaded: its library runs natively.
pub fn note_never_loaded(path: &str) {
    NEVER_LOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(path.to_string());
}

/// Whether the import library at `path` is never loaded ([`note_never_loaded`]).
pub fn never_loaded(path: &str) -> bool {
    NEVER_LOADED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .contains(path)
}

/// The module `m` as a [`NativeImport`].
pub fn native_import(m: &Obj) -> NativeImport {
    let dir = crate::config::package::lean_lib_dir(crate::config::module::module_pkg(m));
    let name = Name::cast_ref(m.ctor().expect("a Module").field(1));
    (
        std::path::PathBuf::from(dir.to_string().as_str()),
        crate::build::module_imports::ir_name(name),
    )
}

/// Records the modules whose native initializers Lake would load for the module whose setup file is
/// `setup_file`.
pub fn set_native_imports(setup_file: &str, modules: Vec<NativeImport>) {
    let mut m = IMPORTS.lock().unwrap_or_else(|e| e.into_inner());
    if modules.is_empty() {
        m.remove(setup_file);
    } else {
        m.insert(setup_file.to_string(), modules);
    }
}

/// What is wrong with the externs of the modules that [`checked_native_imports`] looked at.
static MISDECLARED: LazyLock<Mutex<HashMap<NativeImport, Vec<String>>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// The modules [`set_native_imports`] recorded for the module whose setup file is `setup_file`, all of
/// them built now, as its `lean` is told them (their keys). spec 003 FR26: an error where one has an
/// extern that the C compiler refuses, in stock Lean: it then has no library for that `lean` to load.
pub fn checked_native_imports(setup_file: &str) -> Result<Vec<String>, String> {
    let checked = || MISDECLARED.lock().unwrap_or_else(|e| e.into_inner());
    let mut names = Vec::new();
    for import in native_imports(setup_file) {
        let known = checked().get(&import).cloned();
        let wrong = match known {
            Some(wrong) => wrong,
            None => {
                let wrong = slean_ir::misdeclared_externs(&import.0, &import.1)?;
                checked().insert(import.clone(), wrong.clone());
                wrong
            }
        };
        if !wrong.is_empty() {
            return Err(format!("{}: {}", import.1, wrong.join("\n")));
        }
        names.push(slean_ir::fileenv::module_key_of(&import.1));
    }
    Ok(names)
}

/// The modules [`set_native_imports`] recorded for the module whose setup file is `setup_file`.
pub fn native_imports(setup_file: &str) -> Vec<NativeImport> {
    IMPORTS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(setup_file)
        .cloned()
        .unwrap_or_default()
}

/// The file `SLEAN_INTERNAL_NATIVE_IMPORTS` names for a `lean` run: `names`, one per line, outside
/// the build directory (which keeps Lake's files only), named after its contents and kept: runs
/// importing the same precompiled modules share the file (a file of its own for each run once
/// left one per module run: bench-1.6.0's precompile-tactics, Dec 18, 12 modules importing one
/// precompiled library).
pub fn write_native_imports(names: &[String]) -> std::io::Result<std::path::PathBuf> {
    use std::hash::{Hash, Hasher};
    let text: String = names.iter().map(|n| format!("{n}\n")).collect();
    // `DefaultHasher::new` hashes with fixed keys: the same name in every process.
    let mut h = std::collections::hash_map::DefaultHasher::new();
    text.hash(&mut h);
    let file = std::env::temp_dir().join(format!("slean-native-imports-{:016x}", h.finish()));
    if std::fs::read_to_string(&file).is_ok_and(|t| t == text) {
        return Ok(file);
    }
    crate::plan::obs::mutate("write", &file);
    // A run reading it meanwhile reads it whole; the modules a build runs at once write it from as
    // many threads.
    slean_base::replace::replace_file(&file, text.as_bytes())?;
    Ok(file)
}

#[cfg(test)]
mod tests {
    /// spec 015 FR85: every library of Lean code alone runs from its IR, or none, only when
    /// `SLEAN_TUNE=precompile=` asks; unset or any other value, those that need it.
    #[test]
    fn libraries_run_from_their_ir_as_asked() {
        assert_eq!(super::wanted_by(Some("memory")), Some(true));
        assert_eq!(super::wanted_by(Some("clang")), Some(false));
        for other in [None, Some(""), Some("1")] {
            assert_eq!(super::wanted_by(other), None);
        }
    }

    /// spec 015 FR21: the modules a module's `lean` runs the initializers of are kept by its setup
    /// file, and written one per line for `SLEAN_INTERNAL_NATIVE_IMPORTS`.
    #[test]
    fn native_imports_are_kept_per_module_and_written_one_per_line() {
        let modules = |names: &[&str]| {
            let module = |n: &&str| ("/lib".into(), slean_ir::name::Name::from_dotted(n));
            names
                .iter()
                .map(module)
                .collect::<Vec<super::NativeImport>>()
        };
        super::set_native_imports("/w/A.setup.json", modules(&["Foo.Bar", "Lib"]));
        // (neither is built: nothing is wrong with them)
        let names = super::checked_native_imports("/w/A.setup.json").unwrap();
        assert_eq!(names, ["Foo.Bar", "Lib"]);
        assert!(super::native_imports("/w/B.setup.json").is_empty());
        let f = super::write_native_imports(&names).unwrap();
        assert_eq!(std::fs::read_to_string(&f).unwrap(), "Foo.Bar\nLib\n");
        // the same modules, the same file; others, another.
        assert_eq!(
            super::write_native_imports(&["Foo.Bar".into(), "Lib".into()]).unwrap(),
            f
        );
        assert_ne!(super::write_native_imports(&["Lib".into()]).unwrap(), f);
        super::set_native_imports("/w/A.setup.json", vec![]);
        assert!(super::native_imports("/w/A.setup.json").is_empty());
    }
}
