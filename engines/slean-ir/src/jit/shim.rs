//! spec 035 FR10: what a program that a user's code was compiled to needs of Lean's own library and slean's shared library
//! lacks: functions that Lean's modules have and slean's ports never call (specializations that the user's code
//! uses again, boxed versions), and initializers of modules. They're compiled from their IR (the toolchain's), closed
//! over what they call and the library lacks too, into the program's shim, a shared library beside it.
//! (A shared library that this process loads gets them another way: [`super::plugin`].)

use crate::code::{FxMap, FxSet};
use slean_base::toolchain::Toolchain;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::fileenv::{FileEnv, ModuleInfo, code_identity};
use crate::interp::Env;
use crate::jit::JitEnv;
use crate::name::{IrPhases, Name, initialized_by};
use crate::types::{Callable, Decl};

/// The symbols a shared object or executable `path` imports, by their C names: an ELF file's
/// undefined dynamic symbols, a Mach-O file's undefined symbols without the leading underscore
/// (spec 035 FR7, FR10). The file is mapped rather than read: its symbol tables are a small part
/// of it.
pub fn undefined_symbols(path: &Path) -> Result<Vec<String>, String> {
    use cranelift_object::object::BinaryFormat;
    use cranelift_object::object::read::{Object, ObjectSymbol};
    let data = slean_olean::archive::map_readonly(path)
        .ok_or_else(|| format!("{}: cannot be mapped", path.display()))?;
    let file = cranelift_object::object::File::parse(&*data)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if file.format() == BinaryFormat::MachO {
        return Ok(file
            .symbols()
            .filter(|s| s.is_undefined())
            .filter_map(|s| s.name().ok())
            .map(|n| n.strip_prefix('_').unwrap_or(n).to_string())
            .collect());
    }
    Ok(file
        .dynamic_symbols()
        .filter(|s| s.is_undefined())
        .filter_map(|s| s.name().ok().map(str::to_string))
        .collect())
}

/// The names in C, those that `wanted` is true of, under which others find something in the shared library `path`.
pub fn defined_symbols(path: &Path, wanted: impl Fn(&str) -> bool) -> Result<Vec<String>, String> {
    use cranelift_object::object::BinaryFormat;
    use cranelift_object::object::read::{NameOrOrdinal, Object};
    let of = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let data = slean_olean::archive::map_readonly(path).ok_or_else(|| of(&"cannot be mapped"))?;
    let file = cranelift_object::object::File::parse(&*data).map_err(|e| of(&e))?;
    let format = file.format();
    if format == BinaryFormat::Elf && file.dynamic_symbol_table().is_none() {
        // (the dynamic linker needs no section's header, and this does)
        return Err(of(&"nothing says which names it has"));
    }
    let mut names = Vec::new();
    for e in file.exports().map_err(|e| of(&e))? {
        let e = e.map_err(|e| of(&e))?;
        if let NameOrOrdinal::Name(name) = e.name()
            && let Ok(name) = std::str::from_utf8(name)
        {
            let name = match format {
                BinaryFormat::MachO => name.strip_prefix('_').unwrap_or(name),
                _ => name,
            };
            if wanted(name) {
                names.push(name.to_string());
            }
        }
    }
    Ok(names)
}

/// The modules a plugin's code comes from, read from the module initializers it calls
/// (`initialize_<module>`), where the search path has them: as files, or held in a
/// directory's package pack (a release's Lean core, spec 017 FR56). One that calls another
/// library's gets any of Lean's modules through it, which nothing in it names: all of them then.
fn imported_modules(undefined: &[String], search_path: &[PathBuf]) -> Vec<Name> {
    let has = |m: &Name| FileEnv::has_module(search_path, m);
    let inits = undefined.iter().filter(|s| s.starts_with("initialize_"));
    let (lean, others): (Vec<_>, Vec<_>) = inits
        .map(|s| initialized_by(s))
        .partition(|m| m.as_ref().is_some_and(has));
    let mut lean = lean.into_iter().flatten().collect();
    if !others.is_empty() {
        and_all_of_leans(&mut lean, search_path);
    }
    lean
}

fn and_all_of_leans(modules: &mut Vec<Name>, search_path: &[PathBuf]) {
    let there = crate::name::LEANS.map(Name::from).into_iter();
    modules.extend(there.filter(|m| FileEnv::has_module(search_path, m)));
    modules.sort_by_cached_key(Name::to_string);
    modules.dedup();
}

/// The modules that what a shim holds is looked for in: a plugin's [`imported_modules`], and all of Lean's when it
/// needs functions (`wanted`) and not initializers alone: C code calls a function of Lean's by its symbol, as
/// stock Lean's binary has them all, and says nowhere which module it is of.
fn searched_modules(
    undefined: &[String],
    wanted: &BTreeSet<String>,
    search_path: &[PathBuf],
) -> Vec<Name> {
    let mut modules = imported_modules(undefined, search_path);
    if !wanted.is_empty() {
        and_all_of_leans(&mut modules, search_path);
    }
    modules
}

/// The C symbol of declaration `f`: its `@[export]` name, else its mangled name.
fn symbol(env: &FileEnv, f: &Name) -> String {
    env.export_name(f).unwrap_or_else(|| env.symbol_stem(f))
}

/// The declaration of `env` whose symbol is `s`. A function's symbol is its name mangled (`l_` and
/// `Name.mangle`) unless an `@[export]` names it otherwise, so a symbol demangled is the declaration's name, looked
/// up by its hash (spec 015 FR34): no other declaration is decoded.
fn of_symbol(env: &FileEnv, s: &str) -> Option<Name> {
    let n = s.strip_prefix("l_").and_then(Name::demangle)?;
    (env.decl(&n).is_some() && symbol(env, &n) == s).then_some(n)
}

/// Those of the symbols `asked` that are functions and initializers of Lean's modules, found on `search_path`.
pub fn of_leans(
    asked: &BTreeSet<String>,
    search_path: &[PathBuf],
) -> Result<BTreeSet<String>, String> {
    let is_module =
        |s: &str| initialized_by(s).is_some_and(|m| FileEnv::has_module(search_path, &m));
    let (functions, others): (BTreeSet<&String>, BTreeSet<&String>) =
        asked.iter().partition(|s| s.starts_with("l_"));
    let mut leans: BTreeSet<String> = others
        .into_iter()
        .filter(|s| is_module(s))
        .cloned()
        .collect();
    if !functions.is_empty() {
        let mut modules = Vec::new();
        and_all_of_leans(&mut modules, search_path);
        let env = FileEnv::open_modules(&modules, search_path)?;
        let functions = functions.into_iter();
        leans.extend(functions.filter(|s| of_symbol(&env, s).is_some()).cloned());
    }
    Ok(leans)
}

/// spec 015 FR81: the functions of the toolchain's modules that a program imports (the modules whose
/// initializers its objects need, `undefined`) and that its own objects define too, under the same
/// symbol (one of `defined`): each symbol with the toolchain's module. A link with Lean's static
/// libraries fails on them; one with the shared library would take the program's for both. (Not a closed
/// term, which each object keeps to itself.)
pub fn defined_twice<'a>(
    undefined: &[String],
    defined: impl Iterator<Item = &'a String>,
    search_path: &[PathBuf],
) -> Result<Vec<(String, Name)>, String> {
    let own: BTreeSet<(&String, Name)> = defined
        .filter_map(|s| Some((s, s.strip_prefix("l_").and_then(Name::demangle)?)))
        .collect();
    let roots = imported_modules(undefined, search_path);
    if own.is_empty() || roots.is_empty() {
        return Ok(Vec::new());
    }
    let env = FileEnv::open_modules(&roots, search_path)?;
    let mut twice = Vec::new();
    for (s, f) in own {
        if let Some(d) = JitEnv::signature(&env, &f)
            && d.ext().is_none()
            && !JitEnv::is_closed_term(&env, &f)
            && symbol(&env, &f) == *s
            && let Some(m) = env.declared_by(&f)
        {
            twice.push((s.clone(), m.clone()));
        }
    }
    Ok(twice)
}

/// The declarations of `env` defining the symbols `wanted` (but those of `whole`, the
/// declarations of the modules compiled whole), closed over the callees — theirs and those of
/// `whole` — that neither `whole` nor this process (`has`) has. Externs, the runtime's, are
/// never added.
pub fn shim_decls(
    env: &FileEnv,
    wanted: &BTreeSet<String>,
    whole: &BTreeSet<Name>,
    has: &dyn Fn(&str) -> bool,
) -> Result<Vec<Name>, String> {
    // (A symbol that no declaration has isn't of Lean's library: it stays missing, and the link fails naming it, as with
    // stock Lean.)
    let found = wanted.iter().filter_map(|s| of_symbol(env, s));
    // (declaration, whether the shim's own module compiles it); the whole modules' declarations
    // are only scanned for callees.
    let mut queue: Vec<(Name, bool)> = found
        .filter(|f| !whole.contains(f))
        .map(|f| (f, true))
        .chain(whole.iter().map(|f| (f.clone(), false)))
        .collect();
    let mut seen: FxSet<Name> = FxSet::default();
    let mut set: BTreeSet<Name> = BTreeSet::new();
    while let Some((f, own)) = queue.pop() {
        if !seen.insert(f.clone()) {
            continue;
        }
        let decl = JitEnv::body(env, &f).ok_or_else(|| format!("{f}: no IR"))?;
        let Decl::Fdecl { body, .. } = &*decl else {
            if own {
                return Err(format!("{f}: an extern this process lacks"));
            }
            continue;
        };
        if own {
            set.insert(f.clone());
            // its boxed wrapper too, when it has one (a scalar or borrowed
            // parameter, a scalar result): callers through the boxed ABI (the interpreter's
            // `call_native`, closures) then stay native instead of being interpreted.
            if f.last_str() != Some("_boxed") {
                let b = f.str("_boxed");
                if !seen.contains(&b)
                    && !whole.contains(&b)
                    && JitEnv::signature(env, &b).is_some_and(|d| d.ext().is_none())
                    && !has(&symbol(env, &b))
                {
                    queue.push((b, true));
                }
            }
        }
        let mut callees = vec![];
        body.callees(&mut callees);
        for c in callees {
            if seen.contains(&c) || whole.contains(&c) {
                continue;
            }
            let has_body = match JitEnv::signature(env, &c) {
                Some(d) => d.ext().is_none(),
                None => return Err(format!("{c}, called by {f}: no IR")),
            };
            if has_body && !has(&symbol(env, &c)) {
                queue.push((c, true));
            }
        }
    }
    Ok(set.into_iter().collect())
}

/// The infos of the modules whose initializers the shim defines (spec 035 FR10),
/// in import order: those whose initializers `inits` names and, closed over their imports, every
/// one whose initializer this process (`has`) lacks too. A module with `[init]` or
/// `[builtin_init]` declarations is compiled whole, its initializer running them; another's
/// initializer only initializes its imports, so it lists only its `@[export]` declarations (a
/// function of it the program calls is compiled with the shim's own, its constants with it).
/// Compiling every such module whole, 136 of `Init` and `Std` for a program that imports
/// `Std.Data.HashMap`, decoded every name of `Lean`'s 180,000 declarations and compiled 4,300
/// functions per executable: seconds and gigabytes of each link.
fn initialized_modules(
    env: &FileEnv,
    inits: &BTreeSet<String>,
    has: &dyn Fn(&str) -> bool,
) -> Result<Vec<ModuleInfo>, String> {
    let init_of =
        |m: &Name, pkg: Option<&str>| crate::name::module_init_fn_name(m, pkg, IrPhases::All);
    let headers: FxMap<&Name, (Option<&str>, &[(Name, [bool; 3])])> = env
        .module_headers()
        .map(|(m, pkg, imports)| (m, (pkg, imports)))
        .collect();
    let mut work: Vec<&Name> = vec![];
    for s in inits {
        // (one of no module of the toolchain's stays missing)
        work.extend(
            headers
                .iter()
                .find(|(m, (pkg, _))| init_of(m, *pkg) == *s)
                .map(|(m, _)| *m),
        );
    }
    let mut names: FxSet<Name> = FxSet::default();
    while let Some(m) = work.pop() {
        if !names.insert(m.clone()) {
            continue;
        }
        for (i, _) in headers[m].1 {
            if let Some((im, (pkg, _))) = headers.get_key_value(i)
                && !has(&init_of(im, *pkg))
            {
                work.push(im);
            }
        }
    }
    env.module_infos_of(&names, &|m| !m.inits.is_empty())
}

/// What the name of an executable's shim starts with (its key follows, [`shim_name`]).
pub const EXE_SHIM: &str = "SleanExeShim";

/// The name an executable's shim gives its module initializer, which slean's `lean_initialize`
/// runs once Lean is initialized (spec 035 FR10).
pub const EXE_SHIM_INIT: &str = "slean_exe_shim_initialize";

/// The table of an executable's shim of the constants it defines of the library's modules
/// (spec 035 FR10), which each of the library's module initializers reads once its imports'
/// have run (slean-leanobj's `port::run_shim_constants`, which names it too): a program on
/// `Init` and `Std` never calls `lean_initialize`, so the shim's own initializer never runs and
/// the program's code would read those constants unset.
pub const EXE_SHIM_CONSTANTS: &str = "slean_exe_shim_module_constants";

/// The linker arguments of an executable's shim library `file` whose module initializer is
/// `init`: its SONAME (ELF) or install name (Mach-O, `@rpath/<file>`) the file's name, which the
/// executable needs beside it, and the initializer also exported as [`EXE_SHIM_INIT`] (spec 035
/// FR7, FR10).
pub fn exe_shim_link_args(file: &str, init: &str) -> Vec<String> {
    if cfg!(target_vendor = "apple") {
        vec![
            format!("-Wl,-install_name,@rpath/{file}"),
            format!("-Wl,-alias,_{init},_{EXE_SHIM_INIT}"),
        ]
    } else {
        vec![
            format!("-Wl,-soname,{file}"),
            format!("-Wl,--defsym,{EXE_SHIM_INIT}={init}"),
        ]
    }
}

/// spec 035 FR10 on Windows: the linker arguments of an executable's shim DLL `file`, linked in the directory `dir`,
/// whose module initializer is `init`: a module definition naming the DLL (whose link writes a
/// temporary file) and exporting the initializer also as [`EXE_SHIM_INIT`] (lld's MinGW driver has
/// no `--defsym`), and its import library, written beside it ([`import_library`]), which the
/// executable links. No time is written into it: made again it has the same bytes.
pub fn exe_shim_windows_args(dir: &Path, file: &str, init: &str) -> Result<Vec<String>, String> {
    let def = dir.join(format!("{file}.def"));
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    std::fs::write(
        &def,
        format!("LIBRARY {file}\nEXPORTS\n  {EXE_SHIM_INIT} = {init}\n"),
    )
    .map_err(|e| format!("{}: {e}", def.display()))?;
    Ok(vec![
        def.display().to_string(),
        format!(
            "-Wl,--out-implib,{}",
            import_library(&dir.join(file)).display()
        ),
        "-Wl,--no-insert-timestamp".to_string(),
    ])
}

/// The import library of the DLL `dll` (spec 035 FR10 on Windows): `<dll>.a` beside it.
pub fn import_library(dll: &Path) -> PathBuf {
    let mut name = dll.file_name().unwrap_or_default().to_os_string();
    name.push(".a");
    dll.with_file_name(name)
}

/// spec 035 FR10: makes the shim of an executable whose objects import the symbols `undefined` (`what`
/// names it in errors) in the directory `beside`, where the executable will be: linked against slean's `libleanshared`
/// (whose symbols `has` accepts; on Windows through the import libraries `link` names), its SONAME its file
/// name (the executable needs it by that name) and its module initializer also exported as
/// [`EXE_SHIM_INIT`], the name slean's `lean_initialize` looks up. `None` when the executable needs none. A module
/// initializer that the library lacks has its module compiled whole, with every import whose initializer it lacks too.
/// (It's made for each link, in 0.2 s, and never kept elsewhere: another file of slean's own that holds code would have to
/// be believed.)
pub fn build_exe_shim(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    beside: &Path,
    has: &dyn Fn(&str) -> bool,
    link: &[String],
) -> Result<Option<PathBuf>, String> {
    let Some(name) = shim_name(undefined, search_path, has, EXE_SHIM)? else {
        return Ok(None);
    };
    let init = crate::name::module_init_fn_name(&name, None, IrPhases::All);
    let file = format!("{name}{}", std::env::consts::DLL_SUFFIX);
    let lib = beside.join(&file);
    slean_base::observe::mutate("write", &lib);
    let work = slean_olean::archive::PrivateDir::new();
    let work = work.map_err(|e| format!("a directory for {what}'s objects: {e}"))?;
    let mut extra = if cfg!(windows) {
        exe_shim_windows_args(work.path(), &file, &init)?
    } else {
        exe_shim_link_args(&file, &init)
    };
    extra.extend(link.iter().cloned());
    let of = Place::BesideAProgram;
    let objects = compile_objects(undefined, what, search_path, has, &name, work.path(), of)?;
    // Linked there, and put beside the program where it's another one than stands there: a program that runs has its shim open, and
    // Windows lets nobody replace that.
    let made = work.path().join(&file);
    crate::jit::aot::link_as(&objects, &made, &extra)?;
    let its_import_library = cfg!(windows).then(|| (import_library(&made), import_library(&lib)));
    for (made, lib) in its_import_library.iter().chain([&(made, lib.clone())]) {
        let put = slean_base::replace::replace_other(made, lib);
        put.map_err(|e| format!("{}: {e}", lib.display()))?;
    }
    Ok(Some(lib))
}

/// What the IR a shim is compiled from is, for its name: the identity of the pack that holds the
/// toolchain's modules (it changes with any of them), or, in a toolchain of loose files, the hash of
/// the IR of every module `roots` import, directly or not. Without it, a shim compiled from one
/// version of a module served the next.
fn ir_identity(roots: &[Name], search_path: &[PathBuf]) -> Result<String, String> {
    let of = |m: &Name| code_identity(m, search_path);
    let mut hashes = roots.iter().map(of).collect::<Result<Vec<_>, _>>()?;
    if hashes.iter().any(|h| !h.starts_with("pk")) {
        let env = FileEnv::open_modules(roots, search_path)?;
        for (m, _, _) in env.module_headers() {
            hashes.push(format!("{m} {}", of(m)?));
        }
    }
    Ok(hashes.join("\n"))
}

/// The module name of the shim of the imports `undefined` for a process that has the symbols
/// `has` accepts, compiled from the IR on `search_path` (`<prefix>_<hash of the compiler, that IR
/// and the symbols lacked>`); `None` when nothing is lacked.
pub fn shim_name(
    undefined: &[String],
    search_path: &[PathBuf],
    has: &dyn Fn(&str) -> bool,
    prefix: &str,
) -> Result<Option<Name>, String> {
    let (wanted, inits) = lacked(undefined, has);
    if wanted.is_empty() && inits.is_empty() {
        return Ok(None);
    }
    let compiler = crate::jit::aot::compiler_key();
    let modules = searched_modules(undefined, &wanted, search_path);
    let ir = ir_identity(&modules, search_path)?;
    // (each ends with what none of them has)
    let parts = [&compiler, &ir].into_iter().chain(&wanted).chain(&inits);
    let parts: String = parts.flat_map(|part| [part, "\0"]).collect();
    let digest = slean_base::hash::digest(parts.as_bytes());
    let name = format!("{prefix}_{}", slean_base::hash::hex(&digest));
    Ok(Some(Name::anonymous().str(&name)))
}

/// The functions (`l_…`) and module initializers (`initialize_…`) of `undefined` that the
/// process lacks.
fn lacked(
    undefined: &[String],
    has: &dyn Fn(&str) -> bool,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let of = |prefix: &str| -> BTreeSet<String> {
        undefined
            .iter()
            .filter(|s| s.starts_with(prefix) && !has(s))
            .cloned()
            .collect()
    };
    (of("l_"), of("initialize_"))
}

/// Where a shim's code is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    /// In slean's `libleanshared`: the toolchain's bundled programs'.
    InTheLibrary,
    /// In a library that the program needs beside it.
    BesideAProgram,
    /// In the program, which tells `libleanshared` of it as it starts (`slean_note_shim`).
    WithinAProgram,
}

/// The object files, in `dir`, of the shim module `name` of the imports `undefined` that a process
/// with the symbols `has` accepts lacks: each lacked function and its callees the process lacks
/// compiled from the IR on `search_path`, and each module whose initializer it lacks compiled
/// whole (spec 035 FR10, which links them into slean's `libleanshared` too for the toolchain's
/// bundled programs). An executable's (`exe`) also exports the table of the constants it defines
/// of the process's modules, by module ([`EXE_SHIM_CONSTANTS`]).
pub fn compile_objects(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    has: &dyn Fn(&str) -> bool,
    name: &Name,
    dir: &Path,
    place: Place,
) -> Result<Vec<PathBuf>, String> {
    let (wanted, inits) = lacked(undefined, has);
    let roots = searched_modules(undefined, &wanted, search_path);
    if roots.is_empty() {
        return Err(format!(
            "{what}: imports {wanted:?}, but no module the search path has"
        ));
    }
    let env = FileEnv::open_modules(&roots, search_path)?;
    // The modules whose initializers the process lacks, with the declarations they compile.
    let initialized = if inits.is_empty() {
        Vec::new()
    } else {
        initialized_modules(&env, &inits, has)?
    };
    let whole_decls: BTreeSet<Name> = initialized
        .iter()
        .flat_map(|m| m.decls.iter().cloned())
        .collect();
    let decls = shim_decls(&env, &wanted, &whole_decls, has)?;
    if decls.is_empty() && initialized.is_empty() {
        return Err(format!(
            "{what}: imports {wanted:?}, none of them the toolchain's"
        ));
    }
    let constants_of = match place {
        Place::BesideAProgram => constants_by_module(&env, &decls)?,
        _ => Vec::new(),
    };
    let within = place == Place::WithinAProgram;
    let early = within.then(|| early_constants(&env, &decls));
    let mut mods: Vec<Arc<ModuleInfo>> = initialized.into_iter().map(Arc::new).collect();
    mods.push(Arc::new(ModuleInfo {
        name: name.clone(),
        package: None,
        is_module: false,
        imports: vec![],
        decls,
        inits: vec![],
        meta: FxSet::default(),
        uses_lean: false,
        constants_of,
        beside: Vec::new(),
    }));
    let env: Arc<dyn JitEnv> = Arc::new(env);
    let jobs = slean_base::concurrency::budget();
    let compiled = super::aot::compile_modules(env, &mods, dir, jobs, early.as_deref());
    compiled.map(|(objs, _)| objs)
}

/// Those of a shim's declarations `decls` that are constants of a module of `Init` or `Std`. (A program that imports nothing of `Lean`
/// initializes these two alone. A closed term is computed where it's used first.)
fn early_constants(env: &FileEnv, decls: &[Name]) -> Vec<Name> {
    let of_init_or_std = |f: &Name| {
        let module = env.declared_by(f);
        let package = module.and_then(|m| m.parts().next()?.as_str().map(str::to_string));
        package.is_some_and(|p| p == "Init" || p == "Std")
    };
    let is_constant = |f: &Name| {
        let d = JitEnv::signature(env, f);
        d.is_some_and(|d| d.params().is_empty()) && !JitEnv::is_closed_term(env, f)
    };
    let early = decls.iter().filter(|f| is_constant(f) && of_init_or_std(f));
    early.cloned().collect()
}

/// spec 035 FR10, on Linux: the object files, in `dir`, of the shim of a program whose objects import the symbols `undefined` (`what`
/// names it in errors): the program is linked with them. (`has`: what slean's `libleanshared` and the program have.) Its module's name
/// has a number in it, which none of a file has: so its initializer has a symbol of its own.
pub fn within_a_program(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    has: &dyn Fn(&str) -> bool,
    dir: &Path,
) -> Result<Vec<PathBuf>, String> {
    let name = Name::anonymous().str(EXE_SHIM).num(0);
    let within = Place::WithinAProgram;
    compile_objects(undefined, what, search_path, has, &name, dir, within)
}

/// The constants among a shim's declarations `decls` (those without parameters, closed terms
/// aside: computed on first use), by the module declaring each and whether they are `meta` there,
/// sorted (spec 035 FR10). The module's initializer in the process computes them: Lean's computes
/// a module's constants once its imports are initialized, and the program reads them after.
fn constants_by_module(
    env: &FileEnv,
    decls: &[Name],
) -> Result<Vec<(Name, bool, Vec<Name>)>, String> {
    let mut groups: std::collections::BTreeMap<(String, bool), (Name, Vec<Name>)> =
        Default::default();
    for d in decls {
        let is_constant = (env.body(d))
            .is_some_and(|decl| matches!(&*decl, Decl::Fdecl { .. }) && decl.params().is_empty());
        if !is_constant || JitEnv::is_closed_term(env, d) {
            continue;
        }
        let Some((module, meta)) = env.declaring_module(d)? else {
            continue;
        };
        groups
            .entry((module.to_string(), meta))
            .or_insert_with(|| (module, Vec::new()))
            .1
            .push(d.clone());
    }
    Ok(groups
        .into_iter()
        .map(|((_, meta), (module, ds))| (module, meta, ds))
        .collect())
}

/// Where the IR of a shim comes from: the `lib/lean` of the toolchain whose library this process has
/// ([`Toolchain::loaded`]) alone, whose modules are files or held in its package pack (a release, spec 035 FR8), which [`FileEnv`] reads
/// module by module. Never `$LEAN_PATH`: Lean's binary has the functions of its own modules, not of
/// the user's, and a library that lacks those does not load there.
pub fn search_path() -> Vec<PathBuf> {
    let loaded = Toolchain::loaded();
    loaded.iter().map(Toolchain::lib_dir).collect()
}

/// The shared libraries of Lean's binary, which what was linked against it needs by name; what the system's names of
/// libraries end with is left out.
pub const LEANS_LIBRARIES: [&str; 6] = [
    "libleanshared",
    "libleanshared_1",
    "libleanshared_2",
    "libleanshared_3",
    "libInit_shared",
    "libLake_shared",
];

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR10 on Windows: an executable's shim DLL is named by its module definition (its
    /// link writes a temporary file), exports its initializer also as `slean_exe_shim_initialize`
    /// (lld's MinGW driver has no `--defsym`), and writes its import library beside it for the
    /// executable's link.
    #[test]
    fn windows_exe_shims_export_their_initializer_and_write_an_import_library() {
        let d = std::env::temp_dir().join(format!("slean-exe-shim-win-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let args =
            exe_shim_windows_args(&d, "SleanExeShim_ab.dll", "initialize_SleanExeShim_ab").unwrap();
        let def = std::fs::read_to_string(&args[0]).unwrap();
        assert_eq!(
            def,
            "LIBRARY SleanExeShim_ab.dll\nEXPORTS\n  slean_exe_shim_initialize = \
             initialize_SleanExeShim_ab\n"
        );
        let implib = import_library(&d.join("SleanExeShim_ab.dll"));
        assert_eq!(implib, d.join("SleanExeShim_ab.dll.a"));
        assert_eq!(args[1], format!("-Wl,--out-implib,{}", implib.display()));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 035 FR10: a program's imported modules are read from the initializers it calls; one that
    /// calls another library's may have any of Lean's modules through it.
    #[test]
    fn imported_modules_from_initializers() {
        let dir = std::env::temp_dir().join(format!("slean-shim-test-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("Lake/Util")).unwrap();
        std::fs::create_dir_all(dir.join("My_Mod")).unwrap();
        for m in ["Init", "Std", "Lean", "Lake/Util/NativeLib", "My_Mod/1"] {
            for part in ["olean", "ir"] {
                std::fs::write(dir.join(format!("{m}.{part}")), b"").unwrap();
            }
        }
        let of = |undefined: &[&str]| -> Vec<String> {
            let undefined: Vec<String> = undefined.iter().map(|s| s.to_string()).collect();
            let of = imported_modules(&undefined, std::slice::from_ref(&dir));
            of.iter().map(|m| m.to_string()).collect()
        };
        let lake = "initialize_Lake_Util_NativeLib";
        assert_eq!(
            of(&["initialize_Init", lake, "l_Lean_foo"]),
            ["Init", "Lake.Util.NativeLib"]
        );
        // (`_` and a part that begins with a digit are written so in a symbol)
        let mine = "initialize_My__Mod_001";
        let named = Name::anonymous()
            .str("My_Mod")
            .str("1")
            .mangle("initialize_");
        assert_eq!(
            (of(&[mine]), named.as_str()),
            (vec!["My_Mod.«1»".to_string()], mine)
        );
        let all = ["Init", "Lake.Util.NativeLib", "Lean", "Std"];
        assert_eq!(of(&["initialize_Init", lake, "initialize_p_Other"]), all);
        // (a function that is lacked is looked for in all of Lean's: C may call it by its symbol)
        let searched = |wanted: &[&str]| -> Vec<String> {
            let undefined = ["initialize_Init", lake].map(String::from);
            let wanted = wanted.iter().map(|s| s.to_string()).collect();
            let of = searched_modules(&undefined, &wanted, std::slice::from_ref(&dir));
            of.iter().map(|m| m.to_string()).collect()
        };
        assert_eq!(searched(&[]), ["Init", "Lake.Util.NativeLib"]);
        assert_eq!(searched(&["l_Lean_foo"]), all);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR10: the shim defines each module initializer the process lacks, closed over the
    /// imports whose initializers it lacks too; a module with `[init]` declarations
    /// (`Init.Data.Random`'s `IO.stdGenRef`) is compiled whole, another (`Std.Data.HashMap` and
    /// the hash-map modules under it) only initializes its imports and lists no declaration but
    /// its `@[export]` ones.
    #[test]
    fn only_modules_with_initializers_are_compiled_whole() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let search = vec![sysroot.join("lib").join("lean")];
        let hash_map = Name::from_dotted("Std.Data.HashMap");
        let random = Name::from_dotted("Init.Data.Random");
        let lacked = |s: &str| {
            [
                "initialize_Std_Data_HashMap",
                "initialize_Std_Data_DHashMap",
            ]
            .iter()
            .any(|p| s.starts_with(p))
                || s == "initialize_Init_Data_Random"
        };
        let has = |s: &str| !lacked(s);
        let env = FileEnv::open_modules(&[hash_map.clone(), random.clone()], &search)
            .expect("the toolchain's modules");
        let inits: BTreeSet<String> =
            ["initialize_Std_Data_HashMap", "initialize_Init_Data_Random"]
                .iter()
                .map(|s| s.to_string())
                .collect();
        let mods = initialized_modules(&env, &inits, &has).unwrap();
        let init_of = |m: &ModuleInfo| {
            crate::name::module_init_fn_name(&m.name, m.package.as_deref(), IrPhases::All)
        };
        assert!(mods.iter().all(|m| lacked(&init_of(m))));
        let by = |n: &Name| mods.iter().find(|m| m.name == *n).expect("listed");
        assert!(!by(&random).inits.is_empty());
        assert!(by(&random).decls.len() > 10, "{:?}", by(&random).decls);
        // Std.Data.HashMap's hash-map imports, whose initializers are lacked too.
        assert!(mods.len() > 5, "{} modules", mods.len());
        for m in mods.iter().filter(|m| m.name != random) {
            assert!(m.inits.is_empty(), "{}", m.name);
            assert!(m.decls.is_empty(), "{}: {:?}", m.name, m.decls);
        }
    }

    /// spec 035 FR10: an executable's shim lists the constants it defines by the module declaring
    /// each, for that module's initializer to compute: `Std.Http.Response.ok` with
    /// `Std.Http.Data.Response`'s, `Std.Net.instInhabitedIPv4Addr` with `Std.Net.Addr`'s, neither
    /// a function nor a closed term (computed on first use).
    #[test]
    fn an_exe_shims_constants_are_listed_by_module() {
        let Ok(toolchain) = Toolchain::loaded() else {
            return;
        };
        let search = vec![toolchain.lib_dir()];
        let response = Name::from_dotted("Std.Http.Data.Response");
        let addr = Name::from_dotted("Std.Net.Addr");
        let env = FileEnv::open_modules(&[response.clone(), addr.clone()], &search)
            .expect("the toolchain's modules");
        let decls: Vec<Name> = [
            "Std.Http.Response.ok",
            "Std.Http.Response.ok._closed_0",
            "Std.Http.Response.Builder.status",
            "Std.Http.Response.Builder.new",
            "Std.Net.instInhabitedIPv4Addr",
        ]
        .iter()
        .map(|s| Name::from_dotted(s))
        .collect();
        let groups = constants_by_module(&env, &decls).unwrap();
        let names =
            |ss: &[&str]| -> Vec<Name> { ss.iter().map(|s| Name::from_dotted(s)).collect() };
        assert_eq!(
            groups,
            vec![
                (
                    response,
                    false,
                    names(&["Std.Http.Response.ok", "Std.Http.Response.Builder.new"])
                ),
                (addr, false, names(&["Std.Net.instInhabitedIPv4Addr"])),
            ]
        );
    }
}
