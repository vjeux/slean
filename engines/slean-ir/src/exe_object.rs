//! spec 017 DEC-10: an executable's module compiled from its IR to a native object file by the
//! Cranelift AOT compiler ([`crate::jit::aot`]), which `lean_exe` links in place of the object
//! its C file compiled to: no C file, no C compiler. The module's references to the program's
//! other modules are the linker's to bind, and the module defining Lean's `main` defines C's, as
//! Lean's C backend does.

use std::path::Path;
use std::sync::Arc;

use crate::c_types::OfPackages;
use crate::fileenv::{FileEnv, ModuleDirs, ModuleInfo, Modules};
use crate::init_order::Init;
use crate::jit::JitEnv;
use crate::jit::aot::{Order, Stats, compile_executable_module};
use crate::name::Name;
use crate::types::Decl;

/// Who asks a C compiler, as it compiles the module's C, whether the names of packages' C functions are free there
/// ([`OfPackages::question`]); an error says why they aren't, or that nobody could be asked.
pub type Asks<'a> = dyn Fn(&OfPackages) -> Result<(), String> + 'a;

/// Compiles the IR of `module` (read with its imports', each where `dirs` says: their `.ir`/`.olean`
/// files, or the packs holding them) to the object file `out` of an executable. A declaration
/// this compiler emits no code for (an `@[extern]` with no C implementation it knows) is an
/// error: the module's C file is compiled instead. So is a name that two modules of these declare, or one of them twice
/// (spec 015 FR81): the C file has the symbols Lean's compiler gave each when the module was built, and defines a function
/// twice in the second case, which the C compiler refuses. So is
/// one that is exported as a C function which any code calls (`lean.h`'s, the mathematical ones, those a
/// compiler calls), and a symbol that means one of Lean's functions here and a declaration of the user's
/// too (FR80): what C has then, the C compiler says. So is C code of a package's that the module calls, whose names nobody asks a
/// C compiler about here ([`module_object_among`] has somebody who does). `c`: the module's C, for the order of its
/// initializers, which without it is an error too where the module's files do not say it (FR82).
pub fn module_object(
    module: &Name,
    dirs: &(impl ModuleDirs + ?Sized),
    out: &Path,
    c: Option<&str>,
) -> Result<Stats, String> {
    let nobody = |_: &OfPackages| Err("it calls C code, and no C compiler was asked".to_string());
    module_object_among(&Arc::default(), module, dirs, out, c, &nobody)
}

/// [`module_object`], which takes of `table` what others have read there (spec 015 FR107): the same object. It calls a package's C
/// functions by their names, if that's all that the module's C does with them and `asks` finds the names free there (spec 003 FR26).
pub fn module_object_among(
    table: &Arc<Modules>,
    module: &Name,
    dirs: &(impl ModuleDirs + ?Sized),
    out: &Path,
    c: Option<&str>,
    asks: &Asks<'_>,
) -> Result<Stats, String> {
    // The running process's runtime: which externs are its C functions, and the values of the
    // scalar literals the code computes.
    crate::abi::load_process()?;
    if let Ok(env) = FileEnv::among(table).executable(module, dirs) {
        let env = Arc::new(env);
        let made = object_of(&env, module, out, c, asks);
        if env.is_as_its_files() {
            return made;
        }
    }
    // (somebody has written a module's file since it was read there, or one isn't there)
    let env = FileEnv::among_as_they_are(table).executable(module, dirs)?;
    object_of(&Arc::new(env), module, out, c, asks)
}

/// [`module_object`] of what `env` has read.
fn object_of(
    env: &Arc<FileEnv>,
    module: &Name,
    out: &Path,
    c: Option<&str>,
    asks: &Asks<'_>,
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
    let of_packages = c_of_packages(&**env, &info)?;
    if !of_packages.is_empty() {
        asks(&of_packages)?;
    }
    let order = c.map_or(Order::Files, Order::C);
    compile_executable_module(env.clone(), Arc::new(info), out, order, of_packages)
}

/// spec 003 FR26: the C functions of packages that the C of the module `info` declares: those that its own externs name, and those of
/// others' externs that it calls. An error where only a C compiler can say what the module's C does with one.
fn c_of_packages(env: &dyn JitEnv, info: &ModuleInfo) -> Result<OfPackages, String> {
    let mut used: Vec<Name> = Vec::new();
    for n in &info.decls {
        if let Some(d) = env.body(n)
            && let Decl::Fdecl { body, .. } = &*d
        {
            body.callees(&mut used);
        }
    }
    used.extend(info.decls.iter().cloned());
    used.sort_unstable();
    used.dedup();
    let mut all = OfPackages::default();
    for d in used.iter().filter_map(|f| env.signature(f)) {
        if d.is_a_packages_c() {
            all.add(&d)?;
        }
    }
    // (an initializer that's C code is called by the name that a definition of Lean's would have: no C says that one)
    let action = |(decl, by, _): &Init| if by.is_anonymous() { decl } else { by }.clone();
    let is_c = |f: &Name| env.signature(f).is_some_and(|d| d.is_a_packages_c());
    if let Some(f) = info.inits.iter().map(action).find(is_c) {
        return Err(format!("the initializer {f} is C code"));
    }
    // (one symbol for a definition and for an extern: the C compiler holds the one's type against the other's; and an import that is
    // there with its signature alone looks like an extern of that name)
    let exported = |f: &&Name| env.export_name(f).is_some_and(|e| all.has(&e));
    match used.iter().find(exported) {
        Some(f) => Err(format!(
            "{f} is exported under the name of a C function that an extern has"
        )),
        None => Ok(all),
    }
}
