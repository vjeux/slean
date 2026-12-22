//! spec 017 DEC-10: an executable's module compiled from its IR to a native object file by the
//! Cranelift AOT compiler ([`crate::jit::aot`]), which `lean_exe` links in place of the object
//! its C file compiled to: no C file, no C compiler. The module's references to the program's
//! other modules are the linker's to bind, and the module defining Lean's `main` defines C's, as
//! Lean's C backend does.

use std::path::Path;
use std::sync::Arc;

use crate::fileenv::{FileEnv, ModuleDirs};
use crate::jit::aot::{Order, Stats, compile_executable_module};
use crate::name::Name;

/// Compiles the IR of `module` (read with its imports', each where `dirs` says: their `.ir`/`.olean`
/// files, or the packs holding them) to the object file `out` of an executable. A declaration
/// this compiler emits no code for (an `@[extern]` with no C implementation it knows) is an
/// error: the module's C file is compiled instead. So is a name that two modules of these declare
/// (spec 015 FR81): the C file has the symbols Lean's compiler gave each when the module was built. `c`:
/// the module's C, for the order of its initializers, which without it is an error too where the module's
/// files do not say it (spec 015 FR82).
pub fn module_object(
    module: &Name,
    dirs: &(impl ModuleDirs + ?Sized),
    out: &Path,
    c: Option<&str>,
) -> Result<Stats, String> {
    // The running process's runtime: which externs are its C functions, and the values of the
    // scalar literals the code computes.
    crate::abi::load_process()?;
    let env = FileEnv::open_executable(module, dirs)?;
    if let Some((f, by)) = env.declared_twice()?.first() {
        let by: Vec<String> = by.iter().map(Name::to_string).collect();
        return Err(format!("{f} is declared by {}", by.join(" and ")));
    }
    let own = std::iter::once(module.clone()).collect();
    let info = env
        .module_infos_of(&own, &|_| true)?
        .pop()
        .ok_or_else(|| format!("module {module} not found"))?;
    let order = c.map_or(Order::Files, Order::C);
    compile_executable_module(Arc::new(env), Arc::new(info), out, order)
}
