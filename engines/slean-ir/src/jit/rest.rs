//! spec 035 FR50: the rest of Lean's `Init` and `Std` for slean's `libleanshared`. In Rust that has what slean itself needs of them, and
//! stock Lean's library has them whole: a program that is linked against it, by whichever tool, finds any function there.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::JitEnv;
use super::aot::compile_rest_of_module;
use crate::code::FxSet;
use crate::fileenv::{FileEnv, ModuleInfo};
use crate::name::Name;

/// The object files, in `dir`, of what Rust lacks of `Init` and `Std`, one for each of their modules, from their IR on `search_path`. `there`:
/// the symbols that Rust defines.
pub fn objects(
    there: &FxSet<String>,
    search_path: &[PathBuf],
    dir: &Path,
) -> Result<Vec<PathBuf>, String> {
    // (literals such as `Float`s are computed by this process's runtime)
    crate::abi::load_process()?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let roots = ["Init", "Std"].map(Name::from_dotted);
    let env = FileEnv::open_modules(&roots, search_path)?;
    let mods: Vec<Arc<ModuleInfo>> = env.module_infos()?.into_iter().map(Arc::new).collect();
    let env: Arc<dyn JitEnv> = Arc::new(env);
    let made = slean_base::concurrency::par_map(mods.len(), |i| {
        let out = dir.join(format!("{}.o", mods[i].name));
        let made = compile_rest_of_module(env.clone(), mods[i].clone(), &out, there);
        made.map(|_| out)
            .map_err(|e| format!("{}: {e}", mods[i].name))
    });
    made.into_iter().collect()
}
