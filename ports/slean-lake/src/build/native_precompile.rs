//! spec 015 FR21, DEC-3 (in slean-lake, the one Lake: spec 031 FR84): a pure-Lean library Lake
//! precompiles (`precompileModules`, `precompileLibrary`, an importer's `precompileImports`) runs
//! on slean's Cranelift JIT/AOT, with no `clang` and no shared library: `lean` loads it in memory
//! ([`crate::build::in_memory`]). `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation with
//! clang, stock Lake's `.so` files and traces (the oracle's Lake parity, spec 040 FR50).

use lean_obj::Obj;
use lean_types::init::system::file_path::FilePathApi;
use slean_base::sync::{Arc, LazyLock, Mutex};
use std::collections::{BTreeSet, HashMap};

/// Whether `SLEAN_TUNE=precompile=clang` asks for Lake's precompilation with clang.
pub fn clang_wanted() -> bool {
    clang_wanted_by(slean_base::tune::<String>("precompile").as_deref())
}

/// [`clang_wanted`] for `SLEAN_TUNE`'s `precompile` value: `clang` asks.
fn clang_wanted_by(value: Option<&str>) -> bool {
    value == Some("clang")
}

/// Which C code a library needs, and has.
#[derive(Default)]
pub struct InC {
    /// Whether it needs some whatever it is loaded with: clang is asked for ([`clang_wanted`]), its
    /// package declares an `extern_lib` (Lake links that native code into its shared libraries), it or
    /// its package links native code (`moreLinkObjs`, `moreLinkLibs`, `moreLinkArgs`), or one of its
    /// externs is C code of no name.
    pub always: bool,
    /// The C functions its modules' externs name that slean cannot call (perf-jit's detector, over the
    /// modules' sources and the IR of those built).
    pub functions: BTreeSet<String>,
    /// The C names its own definitions have (`@[export]`).
    pub exports: BTreeSet<String>,
}

/// [`in_c`]'s answers, by the library's shared library's path.
static IN_C: LazyLock<Mutex<HashMap<String, Arc<InC>>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// Which C code the `LeanLib` `lib`, which Lake precompiles, needs and has.
pub fn in_c(lib: &Obj) -> Arc<InC> {
    let key = crate::config::lean_lib::shared_lib_file(lib.clone())
        .to_string()
        .as_str()
        .to_string();
    let known = || IN_C.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(known) = known().get(&key) {
        return known.clone();
    }
    let found = Arc::new(look_for_c(lib));
    known().insert(key, found.clone());
    found
}

fn look_for_c(lib: &Obj) -> InC {
    let always = InC {
        always: true,
        ..InC::default()
    };
    let pkg = crate::config::lean_lib::lib_package(lib);
    if clang_wanted()
        || !crate::config::config_target::extern_libs(pkg).is_empty()
        || crate::config::lean_lib::links_native_code(lib)
    {
        return always;
    }
    let Ok(mods) = crate::config::module::lean_lib_get_module_array(lib.clone()) else {
        return always;
    };
    let path = |f: lean_types::init::system::file_path::FilePath| {
        std::path::PathBuf::from(f.to_string().as_str())
    };
    let mut sources = Vec::new();
    let mut built = Vec::new();
    for m in mods.iter() {
        sources.push(path(crate::config::module::lean_file(m.clone())));
        let ir = path(crate::config::module::ir_file(m.clone()));
        let olean = path(crate::config::module::olean_file(m.clone()));
        built.extend([ir, olean].into_iter().find(|f| f.is_file()));
    }
    let needs = || {
        let mut needs = slean_ir::custom_externs_in_sources(&sources)?;
        let more = slean_ir::custom_externs(&built)?;
        needs.functions.extend(more.functions);
        needs.code.extend(more.code);
        Ok::<_, String>(InC {
            always: !needs.code.is_empty(),
            functions: needs.functions,
            exports: slean_ir::exports_in_sources(&sources)?,
        })
    };
    needs().unwrap_or(always)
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
