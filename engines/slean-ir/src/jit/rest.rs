//! spec 035 FR50: the rest of Lean's `Init` and `Std` for slean's `libleanshared`. In Rust that has what slean itself needs of them, and
//! stock Lean's library has them whole: a program that is linked against it, by whichever tool, finds any function there ([`objects`]). And the constants of `Lean` and `Lake`
//! that Rust lacks, so that every constant is one variable for all that a process has loaded ([`constants`]).

use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::JitEnv;
use super::aot::compile_rest_of_module;
use super::leans::{self, Is};
use super::shim;
use crate::code::FxSet;
use crate::fileenv::{FileEnv, ModuleInfo};
use crate::name::Name;

/// The object files, in `dir`, of what Rust lacks of `Init` and `Std`, one for each of their modules, from their IR on `search_path`. `there`: the symbols that Rust defines.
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
    let made = slean_base::desks::each(mods.len(), |i| {
        let out = dir.join(format!("{}.o", mods[i].name));
        let made = compile_rest_of_module(env.clone(), mods[i].clone(), &out, there);
        made.map(|_| out)
            .map_err(|e| format!("{}: {e}", mods[i].name))
    });
    made.into_iter().collect()
}

/// The object files, in `dir`, of the constants of `Lean` and `Lake` that Rust lacks, with the functions that these are made of and that it lacks, too: as [`objects`].
pub fn constants(
    there: &FxSet<String>,
    search_path: &[PathBuf],
    dir: &Path,
) -> Result<Vec<PathBuf>, String> {
    crate::abi::load_process()?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let all = leans::exported(search_path)?;
    let is_constant = |e: &&leans::Exported| matches!(e.is, Is::Constant(_));
    // (what Rust lacks of `Init` and `Std` is in the objects of their modules)
    let of_init = all.iter().filter(|e| e.library == leans::INIT);
    let of_init: FxSet<&str> = of_init.map(|e| &*e.symbol).collect();
    let has = |s: &str| there.contains(s) || of_init.contains(s);
    let lacked = all.iter().filter(is_constant).filter(|e| !has(&e.symbol));
    let mut lacked: Vec<String> = lacked.map(|e| e.symbol.clone()).collect();
    lacked.dedup();
    if lacked.is_empty() {
        return Ok(Vec::new());
    }
    let name = Name::anonymous().str("SleanLibraryConstants");
    shim::compile_objects(&lacked, "slean's library", search_path, &has, &name, dir)
}
