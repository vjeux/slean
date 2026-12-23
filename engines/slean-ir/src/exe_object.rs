//! spec 017 DEC-10: an executable's module compiled from its IR to a native object file by the
//! Cranelift AOT compiler ([`crate::jit::aot`]), which `lean_exe` links in place of the object
//! its C file compiled to: no C file, no C compiler. The module's references to the program's
//! other modules are the linker's to bind, and the module defining Lean's `main` defines C's, as
//! Lean's C backend does.

use std::path::Path;
use std::sync::Arc;

use crate::code::FxSet;
use crate::fileenv::{FileEnv, ModuleDirs};
use crate::jit::aot::{Order, Stats, compile_executable_module};
use crate::name::Name;

/// Compiles the IR of `module` (read with its imports', each where `dirs` says: their `.ir`/`.olean`
/// files, or the packs holding them) to the object file `out` of an executable. A declaration
/// this compiler emits no code for (an `@[extern]` with no C implementation it knows) is an
/// error: the module's C file is compiled instead. So is a name that two modules of these declare
/// (spec 015 FR81): the C file has the symbols Lean's compiler gave each when the module was built. So is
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
    compile_executable_module(Arc::new(env), Arc::new(info), out, order)
}

/// spec 015 FR80: what a C compiler is told of the C of a module that names the C library's functions `named`
/// ([`c_librarys_functions`]): which of them are ones that modules of `env`, its imports and itself, export
/// (`-fno-builtin-floor`). It computes a call of `floor` itself otherwise, in the file that defines another
/// one too. Any of them may be where there is no `env`.
pub fn c_args(env: Option<&FileEnv>, named: &FxSet<&str>) -> Result<Vec<String>, String> {
    let mut names: Vec<String> = match env {
        Some(env) => env.users_exports()?,
        None => named.iter().map(|f| f.to_string()).collect(),
    };
    names.retain(|e| named.contains(e.as_str()));
    names.sort();
    names.dedup();
    Ok(names.iter().map(|e| format!("-fno-builtin-{e}")).collect())
}

/// The names that `c`, a module's C, has before a `(` and that this process has a function of, but for those
/// Lean's compiler and runtime give.
pub fn c_librarys_functions(c: &str) -> FxSet<&str> {
    const LEANS: [&str; 5] = ["l_", "lp_", "lean_", "initialize_", "runtime_initialize_"];
    let mut named = FxSet::default();
    for (end, _) in c.match_indices('(') {
        let part = |b: &u8| b.is_ascii_alphanumeric() || *b == b'_';
        let start = c.as_bytes()[..end].iter().rposition(|b| !part(b));
        let name = &c[start.map_or(0, |i| i + 1)..end];
        if !name.is_empty() && !LEANS.iter().any(|p| name.starts_with(p)) {
            named.insert(name);
        }
    }
    // (a program's `main` is its own)
    named.retain(|f| *f != "main" && !crate::abi::lookup_symbol(f).is_null());
    named
}
