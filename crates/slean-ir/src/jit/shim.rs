//! spec 015 FR18: native plugins on a binary without Lean's compiled code. A plugin (`--plugin`,
//! `Lean.loadDynlib`) compiled against Lean's binary calls Lean's compiled functions by symbol,
//! among them specializations (`_spec_`) that Lean's own modules created and the plugin's
//! compilation reused (the specializer's cache), which the all-Rust binary does not define.
//! Before the plugin is loaded, the functions it imports that this process lacks are compiled
//! ahead of time from their IR (the toolchain's `.ir` files), closed over their callees the
//! process lacks too, into a shared library loaded globally first, so that the plugin's
//! references resolve to it. The library is cached, by the symbols it defines and the compiler.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::fileenv::{FileEnv, ModuleInfo};
use crate::interp::Env;
use crate::jit::JitEnv;
use crate::name::{IrPhases, Name};
use crate::types::Decl;

/// The symbols a shared object or executable `path` imports, by their C names: an ELF file's
/// undefined dynamic symbols, a Mach-O file's undefined symbols without the leading underscore
/// (spec 035 FR7, FR10).
pub fn undefined_symbols(path: &Path) -> Result<Vec<String>, String> {
    use cranelift_object::object::BinaryFormat;
    use cranelift_object::object::read::{Object, ObjectSymbol};
    let data = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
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

/// The modules a plugin imports, read from the module initializers it calls
/// (`initialize_<module>`, each `_` a `.`), where the search path has their IR.
fn imported_modules(undefined: &[String], search_path: &[PathBuf]) -> Vec<Name> {
    let mut out = vec![];
    for s in undefined {
        let Some(m) = s.strip_prefix("initialize_") else {
            continue;
        };
        let rel: PathBuf = m.split('_').collect();
        if search_path
            .iter()
            .any(|d| d.join(&rel).with_extension("ir").exists())
        {
            out.push(Name::from_dotted(&m.replace('_', ".")));
        }
    }
    out
}

/// The C symbol of declaration `f`: its `@[export]` name, else its mangled name.
fn symbol(env: &FileEnv, f: &Name) -> String {
    env.export_name(f).unwrap_or_else(|| env.symbol_stem(f))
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
    let mut found: HashMap<String, Name> = HashMap::new();
    for f in env.decl_names() {
        let s = symbol(env, f);
        if wanted.contains(&s) {
            found.insert(s, f.clone());
        }
    }
    let unknown: Vec<&String> = wanted.iter().filter(|s| !found.contains_key(*s)).collect();
    if !unknown.is_empty() {
        return Err(format!("no IR declaration defines {unknown:?}"));
    }
    // (declaration, whether the shim's own module compiles it); the whole modules' declarations
    // are only scanned for callees.
    let mut queue: Vec<(Name, bool)> = found
        .into_values()
        .filter(|f| !whole.contains(f))
        .map(|f| (f, true))
        .chain(whole.iter().map(|f| (f.clone(), false)))
        .collect();
    let mut seen: HashSet<Name> = HashSet::new();
    let mut set: BTreeSet<Name> = BTreeSet::new();
    while let Some((f, own)) = queue.pop() {
        if !seen.insert(f.clone()) {
            continue;
        }
        let decl = JitEnv::decl(env, &f).ok_or_else(|| format!("{f}: no IR"))?;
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
                    && matches!(JitEnv::decl(env, &b).as_deref(), Some(Decl::Fdecl { .. }))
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
            match JitEnv::decl(env, &c).as_deref() {
                Some(Decl::Fdecl { .. }) if !has(&symbol(env, &c)) => queue.push((c, true)),
                Some(_) => {}
                None => return Err(format!("{c}, called by {f}: no IR")),
            }
        }
    }
    Ok(set.into_iter().collect())
}

/// The modules of `infos` (in import order) to compile whole: those whose initializers
/// `inits` names, with every import whose initializer this process (`has`) lacks.
fn whole_modules<'a>(
    infos: &'a [ModuleInfo],
    inits: &BTreeSet<String>,
    has: &dyn Fn(&str) -> bool,
) -> Result<Vec<&'a ModuleInfo>, String> {
    let init_of = |m: &ModuleInfo| {
        crate::name::module_init_fn_name(&m.name, m.package.as_deref(), IrPhases::All)
    };
    let by_name: HashMap<&Name, &ModuleInfo> = infos.iter().map(|m| (&m.name, m)).collect();
    let mut work: Vec<&Name> = vec![];
    for s in inits {
        let m = infos
            .iter()
            .find(|m| init_of(m) == *s)
            .ok_or_else(|| format!("{s}: the initializer of no module the search path has"))?;
        work.push(&m.name);
    }
    let mut names: HashSet<&Name> = HashSet::new();
    while let Some(m) = work.pop() {
        if !names.insert(m) {
            continue;
        }
        for (i, _, _) in &by_name[m].imports {
            if let Some(im) = by_name.get(i)
                && !has(&init_of(im))
            {
                work.push(&im.name);
            }
        }
    }
    Ok(infos.iter().filter(|m| names.contains(&m.name)).collect())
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
    build_for(&undefined, &what, search_path, cache, has, key, false)
}

/// The name an executable's shim gives its module initializer, which slean's `lean_initialize`
/// runs once Lean is initialized (spec 035 FR10).
pub const EXE_SHIM_INIT: &str = "slean_exe_shim_initialize";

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

/// spec 035 FR10: the shim of an executable whose objects import the symbols `undefined` (`what`
/// names it in errors), linked against slean's `libleanshared` (whose symbols `has` accepts): as
/// [`build`]'s, but its SONAME its file name (the executable needs it by that name, beside it) and
/// its module initializer also exported as [`EXE_SHIM_INIT`].
pub fn build_exe_shim(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
) -> Result<Option<(PathBuf, Name)>, String> {
    build_for(undefined, what, search_path, cache, has, key, true)
}

/// [`build`] and [`build_exe_shim`]: the shim of the imports `undefined`.
fn build_for(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
    exe: bool,
) -> Result<Option<(PathBuf, Name)>, String> {
    let prefix = if exe {
        "SleanExeShim"
    } else {
        "SleanPluginShim"
    };
    let Some(name) = shim_name(undefined, has, prefix) else {
        return Ok(None);
    };
    let lib = cache.join(format!("{name}{}", std::env::consts::DLL_SUFFIX));
    // spec 003 FR14: a cached shim is used only when its seal holds; anything else in its place is
    // rebuilt over.
    if lib.exists() && crate::jit::seal::verify_with(key, &lib).is_ok() {
        return Ok(Some((lib, name)));
    }
    let pid = std::process::id();
    let dir = cache.join(format!("{name}.{pid}.d"));
    // An executable's shim (spec 035 FR10): needed by its file name, and its initializer under the
    // name slean's `lean_initialize` looks up.
    let extra: Vec<String> = if exe {
        let init = crate::name::module_init_fn_name(&name, None, IrPhases::All);
        exe_shim_link_args(&format!("{name}{}", std::env::consts::DLL_SUFFIX), &init)
    } else {
        vec![]
    };
    // Linked into place, sealed under `key` (spec 003 FR14).
    let built = compile_objects(undefined, what, search_path, has, &name, &dir)
        .and_then(|objs| crate::jit::aot::link_shared_sealed_with(&objs, &lib, key, &extra));
    let _ = std::fs::remove_dir_all(&dir);
    built?;
    Ok(Some((lib, name)))
}

/// The module name of the shim of the imports `undefined` for a process that has the symbols
/// `has` accepts (`<prefix>_<hash of the compiler and the symbols lacked>`); `None` when nothing
/// is lacked.
pub fn shim_name(undefined: &[String], has: &dyn Fn(&str) -> bool, prefix: &str) -> Option<Name> {
    let (wanted, inits) = lacked(undefined, has);
    if wanted.is_empty() && inits.is_empty() {
        return None;
    }
    let compiler = crate::jit::aot::compiler_key();
    let mut parts = vec![compiler.as_str()];
    parts.extend(wanted.iter().chain(&inits).map(String::as_str));
    Some(Name::from_dotted(&format!("{prefix}_{}", shim_key(&parts))))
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
/// bundled programs).
pub fn compile_objects(
    undefined: &[String],
    what: &str,
    search_path: &[PathBuf],
    has: &dyn Fn(&str) -> bool,
    name: &Name,
    dir: &Path,
) -> Result<Vec<PathBuf>, String> {
    let (wanted, inits) = lacked(undefined, has);
    let roots = imported_modules(undefined, search_path);
    if roots.is_empty() {
        return Err(format!(
            "{what}: imports {wanted:?}, but no module the search path has"
        ));
    }
    let env = FileEnv::open_modules(&roots, search_path)?;
    let infos = env.module_infos();
    let whole = whole_modules(&infos, &inits, has)?;
    let whole_decls: BTreeSet<Name> = whole.iter().flat_map(|m| m.decls.iter().cloned()).collect();
    let decls = shim_decls(&env, &wanted, &whole_decls, has)?;
    let mut mods: Vec<Arc<ModuleInfo>> = whole.into_iter().cloned().map(Arc::new).collect();
    mods.push(Arc::new(ModuleInfo {
        name: name.clone(),
        package: None,
        is_module: false,
        imports: vec![],
        decls,
        inits: vec![],
        meta: HashSet::new(),
        uses_lean: false,
    }));
    let env: Arc<dyn JitEnv> = Arc::new(env);
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get().min(16));
    crate::jit::aot::compile_modules(env, &mods, dir, jobs).map(|(objs, _)| objs)
}

/// The search path for the toolchain's IR: `$LEAN_PATH`, then the `lib/lean` of the toolchain
/// this binary runs from (`<toolchain>/bin/lean`), and when that holds a core store rather than
/// `.ir` files (a release, spec 035 FR8), the store's IR written out ([`store_ir_dir`]).
pub(crate) fn search_path() -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = std::env::var_os("LEAN_PATH")
        .map(|p| std::env::split_paths(&p).collect())
        .unwrap_or_default();
    if let Ok(exe) = std::env::current_exe()
        && let Some(root) = exe.parent().and_then(Path::parent)
    {
        let lib = root.join("lib").join("lean");
        if let Some(ir) = store_ir_dir(&lib) {
            out.push(ir);
        }
        out.push(lib);
    }
    out
}

/// spec 015 FR18: the IR of a toolchain whose `lib/lean` holds its modules as a core store
/// (`.store.slean`, spec 035 FR8: a release carries no `.ir` files), written once into
/// slean-config's cache `ir/<store id>` (every module's `.ir.sig` and `.ir`, moved into place
/// whole) for the shims to compile from. `None` when `lib_lean` has no store, still has its `.ir`
/// files (`Init.ir`), or the IR cannot be written.
pub fn store_ir_dir(lib_lean: &Path) -> Option<PathBuf> {
    store_ir_dir_in(lib_lean, &slean_config::cache_dir("ir")?)
}

/// [`store_ir_dir`] with the IR cache at `cache`.
fn store_ir_dir_in(lib_lean: &Path, cache: &Path) -> Option<PathBuf> {
    const COMPLETE: &str = ".slean-ir-complete";
    let store = lib_lean.join(slean_db::native::STORE_FILE);
    if !store.is_file() || lib_lean.join("Init.ir").is_file() {
        return None;
    }
    let id = slean_db::values::store_id_of_path(&store).ok()??;
    let hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
    let dir = cache.join(hex);
    if dir.join(COMPLETE).is_file() {
        return Some(dir);
    }
    let tmp = dir.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let written = (|| -> Result<(), String> {
        let reader =
            slean_db::values::StoreReader::open(&store, |_| None).map_err(|e| e.to_string())?;
        for name in reader.names() {
            let Some(files) = reader.module_files(&name).map_err(|e| e.to_string())? else {
                continue;
            };
            let rel: PathBuf = name.split('.').collect();
            for (suffix, bytes) in files {
                if !slean_db::values::IR_SUFFIXES.contains(&suffix) {
                    continue;
                }
                let mut path = tmp.join(&rel).into_os_string();
                path.push(suffix);
                let path = PathBuf::from(path);
                if let Some(parent) = path.parent() {
                    std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                std::fs::write(&path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
            }
        }
        std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
        std::fs::write(tmp.join(COMPLETE), b"").map_err(|e| e.to_string())
    })();
    // Whole or not at all: another process may have put its copy in place first.
    if written.is_err() || std::fs::rename(&tmp, &dir).is_err() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    dir.join(COMPLETE).is_file().then_some(dir)
}

/// spec 002 FR30: the IR of `modules` (dotted names) as slean holds them on the search path `search`:
/// each module's part files (`.ir.sig`, `.ir`, `.olean`, ...) taken from its own `.slean` or its directory's store
/// (`slean_db::native::find`), written once into slean-config's cache `ir/slean-<content ids>`
/// (moved into place whole), for compiling a library that has no `.ir` files (`xtask bootstrap`'s
/// builds: a module file is a `.slean`). `Err` names a module held nowhere or without IR.
pub fn slean_ir_dir(search: &[PathBuf], modules: &[String]) -> Result<PathBuf, String> {
    slean_ir_dir_with_cache(
        search,
        modules,
        &slean_config::cache_dir("ir").ok_or("no cache directory")?,
    )
}

/// [`slean_ir_dir`] with the IR cache at `cache`.
pub fn slean_ir_dir_with_cache(
    search: &[PathBuf],
    modules: &[String],
    cache: &Path,
) -> Result<PathBuf, String> {
    const COMPLETE: &str = ".slean-ir-complete";
    let roots = || search.to_vec();
    let mut held = Vec::with_capacity(modules.len());
    let mut key = std::collections::hash_map::DefaultHasher::new();
    for m in modules {
        let h = search
            .iter()
            .find_map(|d| slean_db::native::find(d, m, &roots))
            .ok_or_else(|| format!("{m}: no .slean holds it on the search path"))?;
        let id = slean_db::native::module_id(&h, m, &roots)
            .ok_or_else(|| format!("{m}: no content id"))?;
        std::hash::Hash::hash(&(m, id), &mut key);
        held.push((m, h));
    }
    let dir = cache.join(format!("slean-{:016x}", std::hash::Hasher::finish(&key)));
    if dir.join(COMPLETE).is_file() {
        return Ok(dir);
    }
    let tmp = dir.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let written = (|| -> Result<(), String> {
        for (m, h) in &held {
            let files = slean_db::native::module_files(h, m, &roots).map_err(|e| e.to_string())?;
            let rel: PathBuf = m.split('.').collect();
            let mut any = false;
            for (suffix, bytes) in files.iter() {
                // The `.olean` parts too: the IR reader takes `[export]` names and imports there.
                if slean_db::values::IR_SUFFIXES.contains(suffix) {
                    any = true;
                }
                let mut path = tmp.join(&rel).into_os_string();
                path.push(suffix);
                let path = PathBuf::from(path);
                if let Some(parent) = path.parent() {
                    std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                }
                std::fs::write(&path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
            }
            if !any {
                return Err(format!("{m}: its .slean holds no IR"));
            }
        }
        std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
        std::fs::write(tmp.join(COMPLETE), b"").map_err(|e| e.to_string())
    })();
    if let Err(e) = written {
        let _ = std::fs::remove_dir_all(&tmp);
        return Err(e);
    }
    // Whole or not at all: another process may have put its copy in place first.
    if std::fs::rename(&tmp, &dir).is_err() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    if dir.join(COMPLETE).is_file() {
        Ok(dir)
    } else {
        Err(format!("{}: not written", dir.display()))
    }
}

/// Where shims are cached: slean-config's cache `plugin-shims` (spec 007 FR1).
pub fn cache_dir() -> Option<PathBuf> {
    slean_config::cache_dir("plugin-shims")
}

/// The shared libraries of Lean's binary that a plugin built against it needs by name.
#[cfg(target_os = "linux")]
pub const LEAN_SONAMES: &[&str] = &[
    "libleanshared.so",
    "libleanshared_1.so",
    "libleanshared_2.so",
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
    "libInit_shared.dylib",
    "libLake_shared.dylib",
];
/// The shared libraries of Lean's binary on Windows (spec 035 FR11).
#[cfg(target_os = "windows")]
pub const LEAN_SONAMES: &[&str] = &[
    "libleanshared.dll",
    "libleanshared_1.dll",
    "libleanshared_2.dll",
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
    let pid = std::process::id();
    let obj = dir.join(format!("{name}.{pid}.o"));
    let tmp = dir.join(format!("{name}.{pid}.tmp"));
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

/// Whether `s` is a shim's module name as [`build`] makes them (so that a note can only name a
/// library of the cache).
fn is_shim_name(s: &str) -> bool {
    s.strip_prefix("SleanPluginShim_")
        .is_some_and(|h| h.len() == 32 && h.bytes().all(|b| b.is_ascii_hexdigit()))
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

/// Before the ahead-of-time library `lib` is loaded: the shim its note names, if any, loaded from
/// `cache` and initialized. A shim the cache lost, or whose seal fails (spec 003 FR14), is never
/// loaded: it is built again for this process first (`has`, from the IR in `search_path`), and
/// nothing is loaded when the process lacks nothing the library imports.
pub fn load_library_shim(
    lib: &Path,
    search_path: &[PathBuf],
    cache: &Path,
    has: &dyn Fn(&str) -> bool,
    key: &crate::jit::seal::Key,
) -> Result<(), String> {
    let note = library_note(lib);
    let Ok(text) = std::fs::read_to_string(&note) else {
        return Ok(());
    };
    let mut name = text.trim().to_string();
    if !is_shim_name(&name) {
        return Err(format!("{}: not a shim's name", note.display()));
    }
    // The runtime functions its initializer's run needs, bound to this process's (the first native
    // code of a process may be this library's).
    crate::abi::load_process()?;
    let mut shim = cache.join(format!("{name}{}", std::env::consts::DLL_SUFFIX));
    if crate::jit::seal::verify_with(key, &shim).is_err() {
        let Some(rebuilt) = note_library_shim(lib, search_path, cache, has, key)? else {
            return Ok(());
        };
        shim = rebuilt;
        name = std::fs::read_to_string(&note)
            .map_err(|e| format!("{}: {e}", note.display()))?
            .trim()
            .to_string();
    }
    crate::jit::seal::load_with(key, &shim)?;
    let init = crate::name::module_init_fn_name(&Name::from_dotted(&name), None, IrPhases::All);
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
    slean_config::evict_lru(
        &cache,
        slean_config::tune("plugin-shims-max-bytes")
            .unwrap_or_else(|| slean_config::lru::budget("plugin-shims")),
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

    /// spec 015 FR18: a toolchain whose `lib/lean` holds a core store and no `.ir` files (a
    /// release, spec 035 FR8) has its modules' IR written once into the cache, byte for byte the
    /// files the store was made from; a `lib/lean` with its `.ir` files needs none.
    #[test]
    fn a_core_stores_ir_is_written_out_for_the_shims() {
        let Ok(sysroot) = crate::abi::toolchain_dir() else {
            return;
        };
        let stock = sysroot.join("lib").join("lean");
        let d = std::env::temp_dir().join(format!("slean-store-ir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("lib");
        std::fs::create_dir_all(&lib).unwrap();
        let search = slean_olean::closure::SearchPath::new(vec![stock.clone()]);
        let roots = [slean_olean::closure::mod_name("Init.Prelude")];
        let closure = slean_olean::closure::open_closure(&search, &roots).unwrap();
        let enc = slean_db::values::encode(&closure).unwrap();
        let packed = slean_db::values::to_file(enc).unwrap();
        std::fs::write(lib.join(slean_db::native::STORE_FILE), packed).unwrap();
        let cache = d.join("cache");
        let ir = store_ir_dir_in(&lib, &cache).expect("the store's IR");
        assert_eq!(
            std::fs::read(ir.join("Init").join("Prelude.ir")).unwrap(),
            std::fs::read(stock.join("Init").join("Prelude.ir")).unwrap()
        );
        assert_eq!(store_ir_dir_in(&lib, &cache), Some(ir));
        assert_eq!(store_ir_dir_in(&stock, &cache), None);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 015 FR18: a plugin's imported modules are read from the initializers it calls.
    #[test]
    fn imported_modules_from_initializers() {
        let dir = std::env::temp_dir().join(format!("slean-shim-test-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("Lake/Util")).unwrap();
        std::fs::write(dir.join("Lean.ir"), b"").unwrap();
        std::fs::write(dir.join("Lake/Util/NativeLib.ir"), b"").unwrap();
        let undefined: Vec<String> = [
            "initialize_Lean",
            "initialize_Lake_Util_NativeLib",
            "initialize_Missing",
            "l_Lean_foo",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(
            imported_modules(&undefined, std::slice::from_ref(&dir)),
            vec![
                Name::from_dotted("Lean"),
                Name::from_dotted("Lake.Util.NativeLib")
            ]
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
}

/// spec 002 FR30: the address of the Init/Std function whose C symbol is `symbol`, compiled just in
/// time with its whole module at the first request ([`crate::jit::resolve`]): what the link-time
/// stubs of a slean built with no Init/Std C call.
pub fn resolve_symbol(symbol: &str) -> Result<usize, String> {
    crate::jit::resolve::resolve_symbol(symbol)
}
