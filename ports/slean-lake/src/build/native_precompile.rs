//! spec 015 FR21, DEC-3 (in slean-lake, the one Lake: spec 031 FR84): a pure-Lean library Lake
//! precompiles (`precompileModules`, `precompileLibrary`, an importer's `precompileImports`) runs
//! on slean's Cranelift JIT, with no `clang` and no shared library: `lean` loads it in memory
//! ([`crate::build::in_memory`]). `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation with
//! clang, stock Lake's `.so` files and traces (the oracle's Lake parity, spec 040 FR50).

use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi;
use slean_base::sync::{LazyLock, Mutex};
use std::collections::HashMap;

/// Whether `SLEAN_TUNE=precompile=clang` asks for Lake's precompilation with clang.
pub fn clang_wanted() -> bool {
    clang_wanted_by(slean_base::tune::<String>("precompile").as_deref())
}

/// [`clang_wanted`] for `SLEAN_TUNE`'s `precompile` value: `clang` asks.
fn clang_wanted_by(value: Option<&str>) -> bool {
    value == Some("clang")
}

/// [`needs_c`]'s answers, by the library's shared library's path.
static NEEDS_C: LazyLock<Mutex<HashMap<String, bool>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// Whether the `LeanLib` `lib`, which Lake precompiles, needs a C compiler: clang is asked for
/// ([`clang_wanted`]), its package declares an `extern_lib` (Lake links that native code into its
/// shared libraries), it or its package links native code (`moreLinkObjs`, `moreLinkLibs`,
/// `moreLinkArgs`), or one of its modules has an extern whose C function slean does not run
/// (perf-jit's detector, over the modules' sources and the IR of those built).
pub fn needs_c(lib: &Obj) -> bool {
    if clang_wanted() {
        return true;
    }
    let key = crate::config::lean_lib::shared_lib_file(lib.clone())
        .to_string()
        .as_str()
        .to_string();
    let known = || NEEDS_C.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(&needs) = known().get(&key) {
        return needs;
    }
    let needs = has_c(lib);
    known().insert(key, needs);
    needs
}

fn has_c(lib: &Obj) -> bool {
    let pkg = crate::config::lean_lib::lib_package(lib);
    if !crate::config::config_target::extern_libs(pkg).is_empty()
        || crate::config::lean_lib::links_native_code(lib)
    {
        return true;
    }
    let Ok(mods) = crate::config::module::lean_lib_get_module_array(lib.clone()) else {
        return true;
    };
    let path = |f: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(f.to_string().as_str())
    };
    let module = |m: &Obj| {
        let dir = crate::config::package::lean_lib_dir(crate::config::module::module_pkg(m));
        let name = Name::cast_ref(m.ctor().expect("a Module").field(1));
        (path(dir), crate::build::module_imports::ir_name(name))
    };
    let modules: Vec<_> = mods.iter().map(module).collect();
    // (one that cannot be read is Lake's to report)
    let in_source = |m: &Obj| {
        let text = std::fs::read_to_string(path(crate::config::module::lean_file(m.clone())));
        text.map_or(true, |text| {
            !slean_ir::custom_externs_in_source(&text).is_empty()
        })
    };
    mods.iter().any(in_source)
        || slean_ir::custom_externs(&modules).map_or(true, |externs| !externs.is_empty())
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
