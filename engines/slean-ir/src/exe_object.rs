//! spec 017 DEC-10: an executable's module compiled from its IR to a native object file by the
//! Cranelift AOT compiler ([`crate::jit::aot`]), which `lean_exe` links in place of the object
//! its C file compiled to: no C file, no C compiler. The module's references to the program's
//! other modules are the linker's to bind, and the module defining Lean's `main` defines C's, as
//! Lean's C backend does.

use std::path::Path;
use std::sync::Arc;

use crate::fileenv::{FileEnv, ModuleDirs, Modules};
use crate::jit::aot::{Order, Stats, compile_executable_module};
use crate::name::Name;

/// Compiles the IR of `module` (read with its imports', each where `dirs` says: their `.ir`/`.olean`
/// files, or the packs holding them) to the object file `out` of an executable. A declaration
/// this compiler emits no code for (an `@[extern]` with no C implementation it knows) is an
/// error: the module's C file is compiled instead. So is a name that two modules of these declare, or one of them twice
/// (spec 015 FR81): the C file has the symbols Lean's compiler gave each when the module was built, and defines a function
/// twice in the second case, which the C compiler refuses. So is
/// one that is exported as a C function which any code calls (`lean.h`'s, the mathematical ones, those a
/// compiler calls), and a symbol that means one of Lean's functions here and a declaration of the user's
/// too (FR80): what C has then, the C compiler says. `c`: the module's C, for the order of its
/// initializers, which without it is an error too where the module's files do not say it (FR82).
pub fn module_object(
    module: &Name,
    dirs: &(impl ModuleDirs + ?Sized),
    out: &Path,
    c: Option<&str>,
) -> Result<Stats, String> {
    module_object_among(&Arc::default(), module, dirs, out, c)
}

/// [`module_object`], which takes of `table` what others have read there (spec 015 FR107): the same object.
pub fn module_object_among(
    table: &Arc<Modules>,
    module: &Name,
    dirs: &(impl ModuleDirs + ?Sized),
    out: &Path,
    c: Option<&str>,
) -> Result<Stats, String> {
    // The running process's runtime: which externs are its C functions, and the values of the
    // scalar literals the code computes.
    crate::abi::load_process()?;
    if let Ok(env) = FileEnv::among(table).executable(module, dirs) {
        let env = Arc::new(env);
        let made = object_of(&env, module, out, c);
        if env.is_as_its_files() {
            return made;
        }
    }
    // (somebody has written a module's file since it was read there, or one isn't there)
    let env = FileEnv::among_as_they_are(table).executable(module, dirs)?;
    object_of(&Arc::new(env), module, out, c)
}

/// [`module_object`] of what `env` has read.
fn object_of(
    env: &Arc<FileEnv>,
    module: &Name,
    out: &Path,
    c: Option<&str>,
) -> Result<Stats, String> {
    if let Some((f, by)) = env.declared_twice()?.first() {
        let by: Vec<String> = by.iter().map(Name::to_string).collect();
        return Err(format!("{f} is declared by {}", by.join(" and ")));
    }
    let own = std::iter::once(module.clone()).collect();
    let info = env
        .module_infos_of(&own, &|_| true)?
        .pop()
        .ok_or_else(|| format!("module {module} not found"))?;
    use crate::interp::Env as _;
    let of_c = |f: &Name| {
        let exported = env
            .export_name(f)
            .filter(|e| crate::abi::is_called_anywhere(e))?;
        (!env.stock_links(f)).then(|| format!("{f} is exported as the C function `{exported}`"))
    };
    if let Some(why) = info.decls.iter().find_map(of_c) {
        return Err(why);
    }
    let order = c.map_or(Order::Files, Order::C);
    compile_executable_module(env.clone(), Arc::new(info), out, order)
}
