//! spec 015 FR18: native plugins on a binary without Lean's compiled code. A plugin (`--plugin`,
//! `Lean.loadDynlib`) compiled against Lean's binary calls Lean's compiled functions by symbol,
//! among them specializations (`_spec_`) that Lean's own modules created and the plugin's
//! compilation reused (the specializer's cache), which the all-Rust binary does not define.
//! Before the plugin is loaded, the functions it imports that this process lacks are compiled
//! ahead of time from their IR (the toolchain's `.ir` files), closed over their callees the
//! process lacks too, into a shared library loaded globally first, so that the plugin's
//! references resolve to it. The library is cached, by the symbols it defines, the
//! compiler and the IR it was compiled from.

use crate::code::{FxMap, FxSet};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::fileenv::{FileEnv, ModuleInfo};
use crate::interp::Env;
use crate::jit::JitEnv;
use crate::name::{IrPhases, Name};
use crate::types::{Callable, Decl};

/// The symbols a shared object or executable `path` imports, by their C names: an ELF file's
/// undefined dynamic symbols, a Mach-O file's undefined symbols without the leading underscore
/// (spec 035 FR7, FR10). The file is mapped rather than read: its symbol tables are a small part
/// of it, and every process loading an ahead-of-time library reads them (spec 015 FR18), a
/// Mathlib-scale library's hundreds of megabytes included.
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

/// The modules a plugin's code comes from, read from the module initializers it calls
/// (`initialize_<module>`, each `_` a `.`), where the search path has them: as files, or held in a
/// directory's package pack (a release's Lean core, spec 017 FR56). One that calls another
/// library's gets any of Lean's modules through it, which nothing in it names: all of them then.
fn imported_modules(undefined: &[String], search_path: &[PathBuf]) -> Vec<Name> {
    let has = |m: &Name| FileEnv::has_module(search_path, m);
    let (mut lean, others): (Vec<Name>, Vec<Name>) = undefined
        .iter()
        .filter_map(|s| s.strip_prefix("initialize_"))
        .map(|m| Name::from_dotted(&m.replace('_', ".")))
        .partition(has);
    if !others.is_empty() {
        let all = ["Init", "Std", "Lean", "Lake"].map(Name::from_dotted);
        lean.extend(all.into_iter().filter(has));
        lean.sort_by_cached_key(Name::to_string);
        lean.dedup();
    }
    lean
}

/// The C symbol of declaration `f`: its `@[export]` name, else its mangled name.
fn symbol(env: &FileEnv, f: &Name) -> String {
    env.export_name(f).unwrap_or_else(|| env.symbol_stem(f))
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
            && !crate::jit::aot::is_closed_term(&f)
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
    let mut found: FxMap<String, Name> = FxMap::default();
    // A function's symbol is its name mangled (`l_` and `Name.mangle`) unless an `@[export]`
    // names it otherwise, so a wanted symbol demangled is the declaration's name, looked up by its
    // hash (spec 015 FR34): no other declaration is decoded.
    for s in wanted {
        if let Some(n) = s.strip_prefix("l_").and_then(Name::demangle)
            && env.decl(&n).is_some()
            && symbol(env, &n) == *s
        {
            found.insert(s.clone(), n);
        }
    }
    // An `@[export]` name or a package's symbol: every declaration's symbol.
    if found.len() < wanted.len() {
        for f in env.decl_names()? {
            let s = symbol(env, &f);
            if wanted.contains(&s) && !found.contains_key(&s) {
                found.insert(s, f);
            }
        }
    }
    // A symbol no declaration defines is not one of the toolchain's: it stays missing, and the load
    // fails naming it, as in Lean's binary.
    // (declaration, whether the shim's own module compiles it); the whole modules' declarations
    // are only scanned for callees.
    let mut queue: Vec<(Name, bool)> = found
        .into_values()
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
            // spec 015 FR18: its boxed wrapper too, when it has one (a scalar or borrowed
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

/// The infos of the modules whose initializers the shim defines (spec 015 FR18, spec 035 FR10),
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
    let headers: FxMap<&Name, (Option<&str>, &[(Name, bool)])> = env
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

/// The shim's cache key: the first 16 bytes of BLAKE3 over `parts`, each followed by a NUL, in
/// hex. A shim library is found by this name alone (its seal says who wrote it, not for which
/// symbols), so the key is collision-resistant, not a 64-bit table hash.
fn shim_key(parts: &[&str]) -> String {
    let mut h = blake3::Hasher::new();
    for p in parts {
        h.update(p.as_bytes());
        h.update(&[0]);
    }
    h.finalize().as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The shim of `plugin` for a process that has the symbols `has` accepts, in `cache` (built
/// there unless it is already): its library and module name; `None` when the process has every
/// function and module initializer the plugin imports. A module initializer it lacks has its
/// module compiled whole, with every import whose initializer it lacks too.
pub fn build(
    plugin: &Path,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
) -> Result<Option<(PathBuf, Name)>, String> {
    let undefined = undefined_symbols(plugin)?;
    let what = plugin.display().to_string();
    build_for(&undefined, &what, search_path, cache, has, key, None)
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

/// spec 035 FR10 on Windows: the linker arguments of an executable's shim DLL `file` (in `cache`)
/// whose module initializer is `init`: a module definition naming the DLL (whose link writes a
/// temporary file) and exporting the initializer also as [`EXE_SHIM_INIT`] (lld's MinGW driver has
/// no `--defsym`), and its import library, written beside it ([`import_library`]), which the
/// executable links.
pub fn exe_shim_windows_args(cache: &Path, file: &str, init: &str) -> Result<Vec<String>, String> {
    let def = cache.join(format!("{file}.def"));
    std::fs::create_dir_all(cache).map_err(|e| format!("{}: {e}", cache.display()))?;
    std::fs::write(
        &def,
        format!("LIBRARY {file}\nEXPORTS\n  {EXE_SHIM_INIT} = {init}\n"),
    )
    .map_err(|e| format!("{}: {e}", def.display()))?;
    Ok(vec![
        def.display().to_string(),
        format!(
            "-Wl,--out-implib,{}",
            import_library(&cache.join(file)).display()
        ),
    ])
}

/// The import library of the DLL `dll` (spec 035 FR10 on Windows): `<dll>.a` beside it.
pub fn import_library(dll: &Path) -> PathBuf {
    let mut name = dll.file_name().unwrap_or_default().to_os_string();
    name.push(".a");
    dll.with_file_name(name)
}

/// spec 035 FR10: the shim of an executable whose objects import the symbols `undefined` (`what`
/// names it in errors), linked against slean's `libleanshared` (whose symbols `has` accepts; on
/// Windows through the import libraries `link` names): as [`build`]'s, but its SONAME its file
/// name (the executable needs it by that name, beside it) and its module initializer also exported
/// as [`EXE_SHIM_INIT`].
pub fn build_exe_shim(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
    link: &[String],
) -> Result<Option<(PathBuf, Name)>, String> {
    build_for(undefined, what, search_path, cache, has, key, Some(link))
}

/// [`build`] and [`build_exe_shim`] (`exe`: an executable's, with these linker arguments): the shim
/// of the imports `undefined`.
fn build_for(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
    exe: Option<&[String]>,
) -> Result<Option<(PathBuf, Name)>, String> {
    let prefix = if exe.is_some() {
        EXE_SHIM
    } else {
        "SleanPluginShim"
    };
    let Some(name) = shim_name(undefined, search_path, has, prefix)? else {
        return Ok(None);
    };
    let lib = cache.join(format!("{name}{}", std::env::consts::DLL_SUFFIX));
    // spec 003 FR14: a cached shim is used only when its seal holds; anything else in its place is
    // rebuilt over. An executable's on Windows also needs its import library.
    if lib.exists()
        && crate::jit::seal::verify_with(key, &lib).is_ok()
        && (exe.is_none() || !cfg!(windows) || import_library(&lib).is_file())
    {
        return Ok(Some((lib, name)));
    }
    // spec 035 FR10: its own directory, as another thread of this process may build the same shim
    let tag = crate::jit::aot::unique_tag();
    let dir = cache.join(format!("{name}.{tag}.d"));
    // An executable's shim (spec 035 FR10): needed by its file name, and its initializer under the
    // name slean's `lean_initialize` looks up.
    let extra: Vec<String> = match exe {
        Some(link) => {
            let init = crate::name::module_init_fn_name(&name, None, IrPhases::All);
            let file = format!("{name}{}", std::env::consts::DLL_SUFFIX);
            let mut v = if cfg!(windows) {
                exe_shim_windows_args(cache, &file, &init)?
            } else {
                exe_shim_link_args(&file, &init)
            };
            v.extend(link.iter().cloned());
            v
        }
        None => vec![],
    };
    // Linked into place, sealed under `key` (spec 003 FR14).
    let built = compile_objects(
        undefined,
        what,
        search_path,
        has,
        &name,
        &dir,
        exe.is_some(),
    )
    .and_then(|objs| crate::jit::aot::link_shared_sealed_with(&objs, &lib, key, &extra));
    let _ = std::fs::remove_dir_all(&dir);
    built?;
    Ok(Some((lib, name)))
}

/// What the IR a shim is compiled from is, for its name: the identity of the pack that holds the
/// toolchain's modules (it changes with any of them), or, in a toolchain of loose files, the hash of
/// the IR of every module `roots` import, directly or not. Without it, a shim compiled from one
/// version of a module served the next.
fn ir_identity(roots: &[Name], search_path: &[PathBuf]) -> Result<String, String> {
    let of = |m: &Name, ext: &str| {
        let files = search_path
            .iter()
            .map(|d| crate::load::module_file(d, m, ext));
        files
            .map(|p| crate::jit::aot::ir_hash(&p))
            .find(Result::is_ok)
    };
    let ir = |m: &Name| {
        of(m, "ir")
            .or_else(|| of(m, "olean"))
            .unwrap_or_else(|| Err(format!("{m}: no IR on {search_path:?}")))
    };
    let mut hashes = roots.iter().map(&ir).collect::<Result<Vec<_>, _>>()?;
    if hashes.iter().any(|h| !h.starts_with("pk")) {
        let env = FileEnv::open_modules(roots, search_path)?;
        for (m, _, _) in env.module_headers() {
            // (its signatures are a file of their own, read too)
            let sig = of(m, "ir.sig").transpose()?.unwrap_or_default();
            hashes.push(format!("{m} {} {sig}", ir(m)?));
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
    let ir = ir_identity(&imported_modules(undefined, search_path), search_path)?;
    let mut parts = vec![compiler.as_str(), ir.as_str()];
    parts.extend(wanted.iter().chain(&inits).map(String::as_str));
    let name = &format!("{prefix}_{}", shim_key(&parts));
    Ok(Some(Name::from_dotted(name)))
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

/// The object files, in `dir`, of the shim module `name` of the imports `undefined` that a process
/// with the symbols `has` accepts lacks: each lacked function and its callees the process lacks
/// compiled from the IR on `search_path`, and each module whose initializer it lacks compiled
/// whole (spec 015 FR18; spec 035 FR10 links them into slean's `libleanshared` for the toolchain's
/// bundled programs). An executable's (`exe`) also exports the table of the constants it defines
/// of the process's modules, by module ([`EXE_SHIM_CONSTANTS`]).
pub fn compile_objects(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    has: &dyn Fn(&str) -> bool,
    name: &Name,
    dir: &Path,
    exe: bool,
) -> Result<Vec<PathBuf>, String> {
    let (wanted, inits) = lacked(undefined, has);
    let roots = imported_modules(undefined, search_path);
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
<<<<<<< branch
    let constants_of = if exe {
        constants_by_module(&env, &decls)?
    } else {
        Vec::new()
    };
||||||| base
=======
    if decls.is_empty() && initialized.is_empty() {
        return Err(format!(
            "{what}: imports {wanted:?}, none of them the toolchain's"
        ));
    }
>>>>>>> main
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
    }));
    let env: Arc<dyn JitEnv> = Arc::new(env);
    let jobs = slean_base::concurrency::budget();
    crate::jit::aot::compile_modules(env, &mods, dir, jobs).map(|(objs, _)| objs)
}

<<<<<<< branch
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
        let is_constant = JitEnv::decl(env, d)
            .is_some_and(|decl| matches!(&*decl, Decl::Fdecl { .. }) && decl.params().is_empty());
        if !is_constant || crate::jit::aot::is_closed_term(d) {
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

/// The search path for the toolchain's IR: `$LEAN_PATH`, then the toolchain's `lib/lean`
/// (`$LEAN_SYSROOT`'s, else that of the toolchain this binary runs from: `slean-ir aot` and its
/// tests run outside one), whose modules are files or held in its package pack (a release, spec 035
/// FR8), which [`FileEnv`] reads module by module.
||||||| base
/// The search path for the toolchain's IR: `$LEAN_PATH`, then the toolchain's `lib/lean`
/// (`$LEAN_SYSROOT`'s, else that of the toolchain this binary runs from: `slean-ir aot` and its
/// tests run outside one), whose modules are files or held in its package pack (a release, spec 035
/// FR8), which [`FileEnv`] reads module by module.
=======
/// Where the IR of a shim comes from: the toolchain's `lib/lean` alone (`$LEAN_SYSROOT`'s, else that
/// of the toolchain this binary runs from: `slean-ir aot` and its tests run outside one), whose
/// modules are files or held in its package pack (a release, spec 035 FR8), which [`FileEnv`] reads
/// module by module. Never `$LEAN_PATH`: Lean's binary has the functions of its own modules, not of
/// the user's, and a library that lacks those does not load there.
>>>>>>> main
pub(crate) fn search_path() -> Vec<PathBuf> {
    let root = crate::abi::toolchain_dir_known();
    root.map(|r| r.join("lib").join("lean"))
        .into_iter()
        .collect()
}

/// Where shims are cached: slean-config's cache `plugin-shims` (spec 007 FR1).
pub fn cache_dir() -> Option<PathBuf> {
    slean_base::cache_dir("plugin-shims")
}

/// The shared libraries of Lean's binary that a plugin built against it needs by name (v4.37's
/// link adds `libleanshared_3`).
#[cfg(target_os = "linux")]
pub const LEAN_SONAMES: &[&str] = &[
    "libleanshared.so",
    "libleanshared_1.so",
    "libleanshared_2.so",
    "libleanshared_3.so",
    "libInit_shared.so",
    "libLake_shared.so",
];
/// The shared libraries of Lean's binary that a plugin built against it needs by name (Lean's
/// macOS toolchain ships them as `.dylib`).
#[cfg(target_os = "macos")]
pub const LEAN_SONAMES: &[&str] = &[
    "libleanshared.dylib",
    "libleanshared_1.dylib",
    "libleanshared_2.dylib",
    "libleanshared_3.dylib",
    "libInit_shared.dylib",
    "libLake_shared.dylib",
];
/// The shared libraries of Lean's binary on Windows (spec 035 FR11).
#[cfg(target_os = "windows")]
pub const LEAN_SONAMES: &[&str] = &[
    "libleanshared.dll",
    "libleanshared_1.dll",
    "libleanshared_2.dll",
    "libleanshared_3.dll",
    "libInit_shared.dll",
    "libLake_shared.dll",
];

/// The SONAME-only stub `name` in `dir` (built there unless it is already, sealed): a shared
/// library with that SONAME, no needs and no symbols, linked from an empty object.
pub fn soname_stub(dir: &Path, name: &str, key: &crate::jit::seal::Key) -> Result<PathBuf, String> {
    let lib = dir.join(name);
    if lib.exists() && crate::jit::seal::verify_with(key, &lib).is_ok() {
        return Ok(lib);
    }
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let tag = crate::jit::aot::unique_tag();
    let obj = dir.join(format!("{name}.{tag}.o"));
    let tmp = dir.join(format!("{name}.{tag}.tmp"));
    let isa = super::host_isa(true)?;
    let builder = cranelift_object::ObjectBuilder::new(
        isa,
        "soname_stub",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| e.to_string())?;
    let bytes = cranelift_object::ObjectModule::new(builder)
        .finish()
        .emit()
        .map_err(|e| e.to_string())?;
    std::fs::write(&obj, bytes).map_err(|e| format!("{}: {e}", obj.display()))?;
    let st = std::process::Command::new("cc")
        .args(["-shared", "-nostdlib"])
        .arg(format!("-Wl,-soname,{name}"))
        .arg("-o")
        .arg(&tmp)
        .arg(&obj)
        .status();
    let _ = std::fs::remove_file(&obj);
    match st {
        Ok(s) if s.success() => {}
        _ => return Err(format!("linking the SONAME stub {name} failed")),
    }
    crate::jit::seal::seal_as_with(key, &tmp, &lib)?;
    std::fs::rename(&tmp, &lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    Ok(lib)
}

/// Loads the SONAME-only stub of each of Lean's shared libraries that is not loaded already.
fn load_soname_stubs(cache: &Path, key: &crate::jit::seal::Key) -> Result<(), String> {
    for name in LEAN_SONAMES {
        if !crate::abi::is_loaded(name) {
            crate::jit::seal::open_with(key, &soname_stub(&cache.join("sonames"), name, key)?)?;
        }
    }
    Ok(())
}

/// The note next to the ahead-of-time library `lib` naming the shim it needs: `<lib>.shim`.
pub fn library_note(lib: &Path) -> PathBuf {
    let mut p = lib.as_os_str().to_owned();
    p.push(".shim");
    PathBuf::from(p)
}

/// spec 015 FR13 with FR18: when the ahead-of-time library `lib`, just linked, calls functions or
/// module initializers of Lean's own libraries that this process (`has`, the slean that will load
/// it) lacks natively, as it does those slean has ported to Rust and dropped from its binary, the
/// library would not load: their shim is built in `cache` (from their IR in `search_path`, sealed
/// under `key`) and the library's note names it. Otherwise the note is removed. Returns the shim.
pub fn note_library_shim(
    lib: &Path,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
) -> Result<Option<PathBuf>, String> {
    let note = library_note(lib);
    let _ = std::fs::remove_file(&note);
    let Some((shim, name)) = build(lib, search_path, cache, has, key)? else {
        return Ok(None);
    };
    std::fs::write(&note, format!("{name}\n")).map_err(|e| format!("{}: {e}", note.display()))?;
    Ok(Some(shim))
}

/// This process's search path for the toolchain's IR ([`note_library_shim`], [`load_library_shim`]).
pub fn library_search_path() -> Vec<PathBuf> {
    search_path()
}

/// [`note_library_shim`] for this process, with the plugin shims' cache and search path.
pub fn note_shim_for_library(lib: &Path, key: &crate::jit::seal::Key) -> Result<(), String> {
    let cache = cache_dir().ok_or("no cache directory for shims")?;
    // What the library can bind: not the functions the JIT compiled and registered here, which
    // no symbol table holds (the shim compiles them again for it).
    let has = |s: &str| crate::abi::bindable(s);
    note_library_shim(lib, &search_path(), &cache, &has, key).map(|_| ())
}

/// Before the ahead-of-time library `lib` is loaded: the shim of what this process lacks of what
/// the library imports, loaded from `cache` and initialized; nothing when it lacks nothing. What
/// it lacks (`has`, of the functions and module initializers the library imports) names the shim
/// ([`shim_name`]): the one the library's note names serves when it is that one and its seal
/// holds (spec 003 FR14); otherwise it is built now (or found in `cache`, from the IR in
/// `search_path`) and the note names it. What the process that linked the library lacked decided
/// its note, and a process can lack more (bsd-further's library, noted without a shim, failed to
/// load in `lean`: `undefined symbol: l_System_SearchPath_toString`). The library's symbol table is
/// read once: a note checked by parsing the shim for every symbol the process could not bind,
/// those the shim never defines among them (`__gmon_start__`), was never taken, and each `lean`
/// built the shim's name again, reading the table twice (25 M instructions of a Mathlib-scale
/// library's 31 M load).
pub fn load_library_shim(
    lib: &Path,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
) -> Result<(), String> {
    // spec 003 FR14: what the library imports is read only from a library sealed under this user's
    // key; one that is not is refused here, before any of it is read.
    crate::jit::seal::verify_with(key, lib)?;
    // The runtime functions its initializer's run needs, bound to this process's (the first native
    // code of a process may be this library's).
    crate::abi::load_process()?;
    let undefined = undefined_symbols(lib)?;
    let Some(name) = shim_name(&undefined, search_path, has, "SleanPluginShim")? else {
        return Ok(());
    };
    let note = library_note(lib);
    let mut shim = cache.join(format!("{name}{}", std::env::consts::DLL_SUFFIX));
    let noted = std::fs::read_to_string(&note).is_ok_and(|t| t.trim() == name.to_string());
    if !noted || crate::jit::seal::verify_with(key, &shim).is_err() {
        let what = lib.display().to_string();
        let Some((built, _)) = build_for(&undefined, &what, search_path, cache, has, key, None)?
        else {
            return Ok(());
        };
        std::fs::write(&note, format!("{name}\n"))
            .map_err(|e| format!("{}: {e}", note.display()))?;
        shim = built;
    }
    crate::jit::seal::load_with(key, &shim)?;
    let init = crate::name::module_init_fn_name(&name, None, IrPhases::All);
    match crate::abi::run_initializer(&init, true) {
        None => Err(format!("{}: no {init}", shim.display())),
        Some(false) => Err(format!("{}: its initializer failed", shim.display())),
        Some(true) => Ok(()),
    }
}

/// Before `plugin` is loaded: the SONAME-only stubs of Lean's shared libraries loaded, so that the
/// plugin's needs (`DT_NEEDED`) bind to them and Lean's own libraries, a second runtime, never
/// enter the process; then its shim, built (or found) for this process and loaded globally, its
/// initializer run. Returns the shim's path, `None` when the process has every function the
/// plugin imports.
pub fn prepare(plugin: &Path) -> Result<Option<PathBuf>, String> {
    // spec 003 FR14: the user named this library, so its functions may implement declarations.
    crate::abi::allow_native_object(plugin);
    // The runtime functions slean-ir calls, bound to this process's (the frontend's `Dynlib.load`
    // may run before anything else of slean-ir).
    crate::abi::load_process()?;
    // What the library can bind: not the functions the JIT compiled and registered here, which
    // no symbol table holds (the shim compiles them again for it).
    let has = |s: &str| crate::abi::bindable(s);
    let cache = cache_dir().ok_or("no cache directory for plugin shims")?;
    // spec 003 FR14: every library loaded from the cache is sealed under this user's key.
    let key = crate::jit::seal::key()?;
    load_soname_stubs(&cache, &key)?;
    let Some((lib, name)) = build(plugin, &search_path(), &cache, &has, &key)? else {
        return Ok(None);
    };
    // spec 007 FR9: the shims kept under `SLEAN_TUNE=plugin-shims-max-bytes` (default 1 GiB), least
    // recently used first; one that goes is built again when a plugin asks for it.
    slean_base::evict_lru(
        &cache,
        slean_base::tune("plugin-shims-max-bytes")
            .unwrap_or_else(|| slean_base::lru::budget("plugin-shims")),
        &[&lib],
    );
    crate::jit::seal::load_with(&key, &lib)?;
    let init = crate::name::module_init_fn_name(&name, None, IrPhases::All);
    match crate::abi::run_initializer(&init, true) {
        None => Err(format!("{}: no {init}", lib.display())),
        Some(false) => Err(format!("{}: its initializer failed", lib.display())),
        Some(true) => Ok(Some(lib)),
    }
}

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

    /// spec 015 FR18: a plugin's imported modules are read from the initializers it calls; one that
    /// calls another library's may have any of Lean's modules through it.
    #[test]
    fn imported_modules_from_initializers() {
        let dir = std::env::temp_dir().join(format!("slean-shim-test-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("Lake/Util")).unwrap();
        for m in ["Init", "Std", "Lean", "Lake/Util/NativeLib"] {
            std::fs::write(dir.join(format!("{m}.ir")), b"").unwrap();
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
        assert_eq!(
            of(&["initialize_Init", lake, "initialize_p_Other"]),
            ["Init", "Lake.Util.NativeLib", "Lean", "Std"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 003 FR14: the shim's cache key changes with any symbol (a cached shim is found by it).
    #[test]
    fn shim_keys_separate_parts() {
        assert_ne!(shim_key(&["ab", "c"]), shim_key(&["a", "bc"]));
        assert_eq!(shim_key(&["x"]), shim_key(&["x"]));
        assert_eq!(shim_key(&["x"]).len(), 32);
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
        let Ok(sysroot) = crate::abi::toolchain_dir() else {
            return;
        };
        let search = vec![sysroot.join("lib").join("lean")];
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

// ELF stub libraries and their `SONAME`s: Linux only.
#[cfg(all(test, target_os = "linux"))]
mod soname_tests {
    use super::*;

    /// A seal key of the tests (never the user's).
    const TEST_KEY: crate::jit::seal::Key = [0x5e; 32];

    /// spec 015 FR18: asking whether a library is loaded answers for one that is not, also when
    /// its file exists, so that the `RTLD_NOLOAD` miss sets no `dlerror` (reading it crashed
    /// `Dynlib.load` under `lake env`, whose library path holds Lean's libraries), and for one
    /// that is.
    #[test]
    fn is_loaded_answers_without_a_pending_error() {
        let dir = std::env::temp_dir().join(format!("slean-isloaded-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let lib = soname_stub(&dir, "libslean_isloaded_probe.so", &TEST_KEY).expect("a library");
        let name = lib.to_string_lossy().to_string();
        for _ in 0..3 {
            assert!(!crate::abi::is_loaded(&name));
        }
        crate::abi::open_library(&lib).expect("it loads");
        assert!(crate::abi::is_loaded(&name));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 015 FR18: a SONAME stub is a shared library with that SONAME, no needs and no
    /// defined symbols, built once.
    #[test]
    fn soname_stub_is_an_empty_library_with_its_name() {
        use cranelift_object::object;
        use object::read::elf::{Dyn, FileHeader};
        use object::read::{Object, ObjectSymbol};
        let dir = std::env::temp_dir().join(format!("slean-soname-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let lib = soname_stub(&dir, "libLake_shared.so", &TEST_KEY).expect("the stub");
        let data = std::fs::read(&lib).unwrap();
        let header = object::elf::FileHeader64::<object::Endianness>::parse(&*data).unwrap();
        let endian = header.endian().unwrap();
        let sections = header.sections(endian, &*data).unwrap();
        // The dynamic section and the index of its string table.
        let (dynamic, strtab) = sections.dynamic(endian, &*data).unwrap().expect("dynamic");
        let strings = sections.strings(endian, &*data, strtab).unwrap();
        let (mut soname, mut needed) = (None, vec![]);
        for d in dynamic {
            match d.tag(endian) {
                object::elf::DT_SONAME => soname = Some(d.string(endian, strings).unwrap()),
                object::elf::DT_NEEDED => needed.push(d.string(endian, strings).unwrap()),
                _ => {}
            }
        }
        assert_eq!(soname, Some(&b"libLake_shared.so"[..]));
        assert!(needed.is_empty(), "{needed:?}");
        let file = object::File::parse(&*data).unwrap();
        let defined: Vec<String> = file
            .dynamic_symbols()
            .filter(|s| s.is_definition())
            .filter_map(|s| s.name().ok().map(str::to_string))
            .collect();
        assert!(defined.is_empty(), "{defined:?}");
        let modified = std::fs::metadata(&lib).unwrap().modified().unwrap();
        assert_eq!(
            soname_stub(&dir, "libLake_shared.so", &TEST_KEY).unwrap(),
            lib
        );
        assert_eq!(
            std::fs::metadata(&lib).unwrap().modified().unwrap(),
            modified
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR10: one process building the same shim or stub on several threads at once (lake
    /// building two executables of a package, `inspect:exe` and `benchmark:exe`, whose shims are
    /// the same library) gives each build its own temporary files: every build succeeds and none
    /// is left behind. With temporary names of the process id alone, one build's object was
    /// overwritten or removed under another's link (gruszka-verify, Dec 17:
    /// "SleanExeShim_*.o: No such file or directory").
    #[test]
    fn concurrent_builds_in_one_process_share_no_temporary_file() {
        let dir = std::env::temp_dir().join(format!("slean-shim-race-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let results: Vec<Result<std::path::PathBuf, String>> = slean_base::sync::scope(|s| {
            let hs: Vec<_> = (0..16)
                .map(|_| s.spawn(|| soname_stub(&dir, "libslean_race_probe.so", &TEST_KEY)))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for r in &results {
            assert!(r.is_ok(), "{r:?}");
        }
        let leftovers: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .filter(|n| n != "libslean_race_probe.so" && n != "libslean_race_probe.so.seal")
            .collect();
        assert!(leftovers.is_empty(), "{leftovers:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
