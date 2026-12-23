//! spec 015 FR21, DEC-3 (in slean-lake, the one Lake: spec 031 FR84): a pure-Lean library Lake
//! precompiles (`precompileModules`, `precompileLibrary`, an importer's `precompileImports`) runs
//! on slean's Cranelift JIT, with no `clang` and no shared library: `lean` loads it in memory
//! ([`crate::build::in_memory`]). `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation with
//! clang, stock Lake's `.so` files and traces (the oracle's Lake parity, spec 040 FR50).

use lean_obj::{LArray, Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi;
use slean_base::sync::{LazyLock, Mutex};
use std::collections::HashMap;
use std::path::PathBuf;

/// Whether `SLEAN_TUNE=precompile=clang` asks for Lake's precompilation with clang.
pub fn clang_wanted() -> bool {
    clang_wanted_by(slean_base::tune::<String>("precompile").as_deref())
}

/// [`clang_wanted`] for `SLEAN_TUNE`'s `precompile` value: `clang` asks.
fn clang_wanted_by(value: Option<&str>) -> bool {
    value == Some("clang")
}

/// The answers of a question about modules, by the path of the module's source.
type Answers = LazyLock<Mutex<HashMap<PathBuf, bool>>>;
static HAS_EXTERN: Answers = LazyLock::new(|| Mutex::new(HashMap::new()));
static HAS_EXPORT: Answers = LazyLock::new(|| Mutex::new(HashMap::new()));

/// Whether `modules`, a shared library's in stock Lake, of the `LeanLib` `lib`, which Lake precompiles, need a
/// C compiler: clang is asked for ([`clang_wanted`]), the library's package declares an `extern_lib`
/// (Lake links that native code into its shared libraries), it or its package links native code
/// (`moreLinkObjs`, `moreLinkLibs`, `moreLinkArgs`), or one of them has an extern whose C function
/// slean does not run (perf-jit's detector). `modules` are all that the shared library has, not only those
/// that the library's globs name: these import the others.
pub fn needs_c(lib: &Obj, modules: &LArray<Obj>) -> bool {
    let links_c = || {
        let pkg = crate::config::lean_lib::lib_package(lib);
        !crate::config::config_target::extern_libs(pkg).is_empty()
            || crate::config::lean_lib::links_native_code(lib)
    };
    let in_source = |text: &str| !slean_ir::custom_externs_in_source(text).is_empty();
    let built = |m: &[_]| slean_ir::custom_externs(m).map(|externs| !externs.is_empty());
    clang_wanted() || links_c() || one_of(modules, &HAS_EXTERN, in_source, built)
}

/// Whether one of `modules`, as [`needs_c`]'s, exports a definition by a name in C (`@[export]`), which C code can
/// call.
pub fn exports_to_c(modules: &LArray<Obj>) -> bool {
    let built = |m: &[_]| slean_ir::exports(m).map(|names| !names.is_empty());
    one_of(modules, &HAS_EXPORT, slean_ir::exports_in_source, built)
}

/// Whether `in_source` holds of the source of one of `modules`, or `built` of one that is built (with its
/// library directory); true for one that cannot be read, which is Lake's to report. `answers` keeps what
/// was found of each.
fn one_of(
    modules: &LArray<Obj>,
    answers: &Answers,
    in_source: impl Fn(&str) -> bool,
    built: impl Fn(&[(PathBuf, slean_ir::name::Name)]) -> Result<bool, String>,
) -> bool {
    let path =
        |f: lean_types::init::system::file_path::FilePath| PathBuf::from(f.to_string().as_str());
    let known = || answers.lock().unwrap_or_else(|e| e.into_inner());
    modules.iter().any(|m| {
        let source = path(crate::config::module::lean_file(m.clone()));
        if let Some(&answer) = known().get(&source) {
            return answer;
        }
        let of_source = || std::fs::read_to_string(&source).map_or(true, |text| in_source(&text));
        let of_built = || {
            let dir = crate::config::package::lean_lib_dir(crate::config::module::module_pkg(m));
            let name = Name::cast_ref(m.ctor().expect("a Module").field(1));
            let module = (path(dir), crate::build::module_imports::ir_name(name));
            built(&[module]).unwrap_or(true)
        };
        let answer = of_source() || of_built();
        known().insert(source, answer);
        answer
    })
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
}
