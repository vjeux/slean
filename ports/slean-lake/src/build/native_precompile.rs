//! spec 015 FR21, DEC-3 (in slean-lake, the one Lake: spec 031 FR84): a pure-Lean library Lake
//! precompiles (`precompileModules`, `precompileLibrary`, an importer's `precompileImports`) runs
//! on slean's Cranelift JIT/AOT, with no `clang` and no shared library. Lake's import libraries of
//! such a library are never built or loaded ([`never_loaded`]), and importers' traces have the
//! library's modules in their place (FR76). An importer's `lean` gets the modules whose native initializers
//! Lake would have loaded in `SLEAN_INTERNAL_NATIVE_IMPORTS` (perf-jit's contract: slean-compiler-ir
//! runs their `[builtin_init]` initializers). `SLEAN_TUNE=precompile=clang` keeps Lake's
//! precompilation with clang, stock Lake's `.so` files and traces (the oracle's Lake parity, spec
//! 040 FR50).

use crate::config::config_target::workspace_find_module_q;
use lean_obj::{LArray, LString, Obj, Value as _};
use lean_types::OptionApi as _;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi;
use lean_types::lean::setup::{Import, ImportApi as _, ModuleHeaderApi as _};
use slean_base::sync::{LazyLock, Mutex};
use slean_lean::elab::parse_imports_fast::parse_imports_prime;
use std::collections::{HashMap, HashSet};

/// Whether `SLEAN_TUNE=precompile=clang` asks for Lake's precompilation with clang.
pub fn clang_wanted() -> bool {
    clang_wanted_by(slean_base::tune::<String>("precompile").as_deref())
}

/// [`clang_wanted`] for `SLEAN_TUNE`'s `precompile` value: `clang` asks.
fn clang_wanted_by(value: Option<&str>) -> bool {
    value == Some("clang")
}

/// [`native_lib`]'s answers, by the library's shared library's path.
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

/// Whether the `LeanLib` `lib`, which Lake precompiles, runs natively: unless clang is asked
/// ([`clang_wanted`]), its package declares no `extern_lib` (Lake links that native code into its
/// shared libraries), neither it nor its package links native code (`moreLinkObjs`,
/// `moreLinkLibs`, `moreLinkArgs`), and none of its modules, nor of those of the workspace `ws` that
/// they import, has an extern symbol slean cannot call (perf-jit's detector, over the modules' sources and
/// the IR of the library's own that are built).
pub fn native_lib(lib: &Obj, ws: &Obj) -> bool {
    if clang_wanted() {
        return false;
    }
    let key = crate::config::lean_lib::shared_lib_file(lib.clone())
        .to_string()
        .as_str()
        .to_string();
    if let Some(&v) = NATIVE.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
        return v;
    }
    let v = pure_lean(lib, ws);
    NATIVE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(key, v);
    v
}

fn pure_lean(lib: &Obj, ws: &Obj) -> bool {
    let pkg = crate::config::lean_lib::lib_package(lib);
    if !crate::config::config_target::extern_libs(pkg).is_empty()
        || crate::config::lean_lib::links_native_code(lib)
    {
        return false;
    }
    let Ok(mods) = crate::config::module::lean_lib_get_module_array(lib.clone()) else {
        return false;
    };
    let modules: Vec<_> = mods.iter().map(native_import).collect();
    slean_ir::custom_externs(&modules).is_ok_and(|e| e.is_empty()) && !needs_c(&mods, ws)
}

/// Whether the source of one of `mods`, or of a module of the workspace `ws` that they import, directly or
/// not, has an extern slean cannot call. Lake links the libraries of all of them into a precompiled one,
/// whether they are precompiled themselves or not, but never those of a package unpacked from a
/// downloaded archive (spec 031 FR18).
fn needs_c(mods: &LArray<Obj>, ws: &Obj) -> bool {
    let mut seen = HashSet::new();
    let mut work: Vec<Obj> = mods.iter().cloned().collect();
    while let Some(m) = work.pop() {
        let file = crate::config::module::lean_file(m).to_string().clone();
        if !seen.insert(file.as_str().to_string()) {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(file.as_str()) else {
            return true;
        };
        if !slean_ir::custom_externs_in_source(&text).is_empty() {
            return true;
        }
        // (one whose header does not parse is not built)
        let Ok(header) = parse_imports_prime(LString::new(&text), file) else {
            continue;
        };
        let found = |i: &Import| {
            let m = workspace_find_module_q(i.module().clone(), ws)
                .get()
                .cloned()?;
            let archived =
                crate::build::package::from_archive(&crate::config::module::module_pkg(&m));
            (!archived).then_some(m)
        };
        work.extend(header.imports().iter().filter_map(found));
    }
    false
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
    /// spec 015 FR21: `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation with clang; unset
    /// or any other value, a pure-Lean precompiled library runs on slean's JIT/AOT.
    #[test]
    fn precompilation_goes_to_clang_only_when_asked() {
        assert!(super::clang_wanted_by(Some("clang")));
        assert!(!super::clang_wanted_by(Some("1")));
        assert!(!super::clang_wanted_by(None));
        assert!(!super::clang_wanted_by(Some("")));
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
