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

/// Why no object is made of a module's IR.
#[derive(Debug, PartialEq, Eq)]
pub enum NoObject {
    /// One is made of its C file instead, for this reason.
    ButOfC(String),
    /// None can be made (spec 015 FR92).
    Error(String),
}

impl std::fmt::Display for NoObject {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (NoObject::ButOfC(why) | NoObject::Error(why)) = self;
        f.write_str(why)
    }
}

impl From<String> for NoObject {
    fn from(why: String) -> NoObject {
        NoObject::ButOfC(why)
    }
}

/// Compiles the IR of `module` (read with its imports', each where `dirs` says: their `.ir`/`.olean`
/// files, or the packs holding them) to the object file `out` of an executable. Where it has a declaration
/// this compiler emits no code for (an `@[extern]` with no C implementation it knows), the module's C file
/// is compiled instead. So it is where two modules of these declare one name
/// (spec 015 FR81): the C file has the symbols Lean's compiler gave each when the module was built. So it is
/// for one that is exported as a C function which any code calls (`lean.h`'s, the mathematical ones, those a
/// compiler calls), and a symbol that means one of Lean's functions here and a declaration of the user's
/// too (FR80): what C has then, the C compiler says. `c`: the module's C, for the order of its
/// initializers, without which it is so too where the module's files do not say it (FR82). A module with two
/// functions of one name has one symbol for both, in C too: that is an error.
pub fn module_object(
    module: &Name,
    dirs: &(impl ModuleDirs + ?Sized),
    out: &Path,
    c: Option<&str>,
) -> Result<Stats, NoObject> {
    // The running process's runtime: which externs are its C functions, and the values of the
    // scalar literals the code computes.
    crate::abi::load_process()?;
    let env = FileEnv::open_executable(module, dirs)?;
    if let Some(f) = env.two_functions(module)? {
        let f = f.display_cpp();
        return Err(NoObject::Error(crate::code::two_of(
            &f,
            &module.display_cpp(),
        )));
    }
    if let Some((f, by)) = env.declared_twice()?.first() {
        let by: Vec<String> = by.iter().map(Name::to_string).collect();
        return Err(format!("{f} is declared by {}", by.join(" and ")).into());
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
        return Err(why.into());
    }
    let order = c.map_or(Order::Files, Order::C);
    Ok(compile_executable_module(
        Arc::new(env),
        Arc::new(info),
        out,
        order,
    )?)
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
