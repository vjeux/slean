//! spec 017 DEC-10: an executable's module compiled from its IR to a native object file by the
//! Cranelift AOT compiler ([`crate::jit::aot`]), which `lean_exe` links in place of the object
//! its C file compiled to: no C file, no C compiler. The module's references to the program's
//! other modules are the linker's to bind, and the module defining Lean's `main` defines C's, as
//! Lean's C backend does.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::fileenv::FileEnv;
use crate::jit::aot::{Stats, compile_executable_module_with_inits};
use crate::name::Name;

/// Compiles the IR of `module` (read with its imports' from `search_path`: their `.ir`/`.olean`
/// files, or the packs holding them) to the object file `out` of an executable. A declaration
/// this compiler emits no code for (an `@[extern]` with no C implementation it knows) is an
/// error: the module's C file is compiled instead.
pub fn module_object(module: &Name, search_path: &[PathBuf], out: &Path) -> Result<Stats, String> {
    // The running process's runtime: which externs are its C functions, and the values of the
    // scalar literals the code computes.
    crate::abi::load_process()?;
    let env = FileEnv::open_executable(module, search_path)?;
    let mut infos = env.module_infos()?;
    let info = infos
        .pop()
        .ok_or_else(|| format!("module {module} not found in the search path"))?;
    let mut extra_inits = Vec::new();
    for imp in &infos {
        for (decl, init, _) in &imp.inits {
            extra_inits.push(decl.clone());
            extra_inits.push(init.clone());
        }
    }
    compile_executable_module_with_inits(Arc::new(env), Arc::new(info), &extra_inits, out)
}
