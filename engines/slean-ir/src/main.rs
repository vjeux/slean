//! `slean-ir`: development commands for the IR engine.
//!
//! - `slean-ir dump FILE...`: print the IR declarations of `.ir` or `.olean` files, one per
//!   declaration, exactly as Lean's `toString` prints them.
//! - `slean-ir aot ... ROOT_MODULE...`: compile packages to a shared library ([`slean_ir::jit::aot`]).

use slean_base::name;
use slean_base::toolchain::Toolchain;
use std::path::{Path, PathBuf};

use slean_ir::abi;
use slean_ir::fileenv::FileEnv;
use std::sync::Arc;

fn dump(files: &[String]) -> Result<(), String> {
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for f in files {
        let p = Path::new(f);
        let m = if slean_base::part::Part::Ir.is(p) {
            slean_ir::load::read_ir_file(p)
        } else {
            slean_ir::load::read_olean(p)
        }
        .map_err(|e| format!("{f}: {e}"))?;
        for d in &m.decls {
            writeln!(out, "{d}").map_err(|e| e.to_string())?;
        }
    }
    out.flush().map_err(|e| e.to_string())
}

fn exts(files: &[String]) -> Result<(), String> {
    for f in files {
        let img = slean_olean::Image::open_chain(&[f]).map_err(|e| format!("{f}: {e}"))?;
        let md =
            slean_olean::ModuleData::read(&img, img.root()).map_err(|e| format!("{f}: {e}"))?;
        for (name, arr) in &md.entries {
            let n = img.name_string(*name).map_err(|e| e.to_string())?;
            let len = img.array(*arr).map_err(|e| e.to_string())?.len();
            println!("{n} {len}");
        }
    }
    Ok(())
}

/// `slean-ir aot`: compiles the modules of packages (every module with a package, by default all
/// of the closure's but Lean's own) to object files and links them into one shared library.
/// `slean-ir shim PLUGIN [--lack SYMBOL]... [--out DIR]`: builds the shim of a plugin (spec 015
/// FR18) for this process, as if it lacked the `--lack` symbols too, into DIR.
fn shim(args: &[String]) -> Result<u32, String> {
    let mut plugin = None;
    let mut lack = slean_ir::code::FxSet::default();
    let mut out = slean_base::Cache::PluginShims
        .dir()
        .ok_or("no cache directory: --out DIR")?;
    // `--exports FILE`: the symbols the target process defines, one per line, instead of this
    // process's.
    let mut exports: Option<slean_ir::code::FxSet<String>> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lack" => {
                i += 1;
                lack.insert(args.get(i).ok_or("--lack needs a symbol")?.clone());
            }
            "--out" => {
                i += 1;
                out = PathBuf::from(args.get(i).ok_or("--out needs a directory")?);
            }
            "--exports" => {
                i += 1;
                let f = args.get(i).ok_or("--exports needs a file")?;
                let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
                exports = Some(
                    text.lines()
                        .map(str::to_string)
                        .collect::<slean_ir::code::FxSet<_>>(),
                );
            }
            p => plugin = Some(PathBuf::from(p)),
        }
        i += 1;
    }
    let plugin = plugin.ok_or("usage: slean-ir shim PLUGIN [--lack SYMBOL]... [--out DIR]")?;
    let lean = Toolchain::loaded()?;
    abi::load_toolchain(&lean)?;
    let search = slean_ir::jit::shim::search_path();
    let has = |s: &str| {
        !lack.contains(s)
            && match &exports {
                Some(e) => e.contains(s),
                None => !abi::lookup_symbol(s).is_null(),
            }
    };
    let t0 = std::time::Instant::now();
    let key = slean_base::Cache::PluginShims.key()?;
    match slean_ir::jit::shim::build(&plugin, &search, &out, &has, &key)? {
        Some((lib, name)) => eprintln!(
            "shim: {} ({name}) in {:.2} s",
            lib.display(),
            t0.elapsed().as_secs_f64()
        ),
        None => eprintln!("shim: none needed"),
    }
    Ok(0)
}

/// The module that an argument names.
fn module(arg: &str) -> Result<slean_ir::name::Name, String> {
    slean_ir::name::Name::read(arg).ok_or_else(|| format!("{arg} is no module's name"))
}

fn aot(args: &[String]) -> Result<u32, String> {
    const USAGE: &str = "usage: slean-ir aot [--lean-path DIR]... [--package NAME]... [--jobs N] --out DIR --lib LIB (ROOT_MODULE... | --file FILE)
  Compiles the IR of the modules of ROOT_MODULE's import closure that belong to a package (every
  package, or those named by --package), or of FILE's main module alone (an `.olean`, or a
  module's `.ir`), to DIR/<Module>.o with Cranelift, and links them into the shared library LIB
  (`lean --load-dynlib=LIB` runs them natively).
  The search path is --lean-path, else $LEAN_PATH, followed by the toolchain's library.";
    let mut search: Vec<PathBuf> = Vec::new();
    let mut packages: Vec<String> = Vec::new();
    let mut jobs = slean_base::concurrency::budget();
    let mut out = None;
    let mut lib = None;
    let mut roots = Vec::new();
    let mut file: Option<PathBuf> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .cloned()
                .ok_or_else(|| format!("{a} needs a value\n{USAGE}"))
        };
        match a.as_str() {
            "--lean-path" => search.push(PathBuf::from(val()?)),
            "--package" => packages.push(val()?),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            "--out" => out = Some(PathBuf::from(val()?)),
            "--lib" => lib = Some(PathBuf::from(val()?)),
            "--file" => file = Some(PathBuf::from(val()?)),
            _ if a.starts_with("--") => return Err(format!("unknown argument {a}\n{USAGE}")),
            _ => roots.push(module(a)?),
        }
    }
    let (Some(out), Some(lib)) = (out, lib) else {
        return Err(USAGE.to_string());
    };
    if roots.is_empty() && file.is_none() {
        return Err(USAGE.to_string());
    }
    if search.is_empty()
        && let Some(p) = slean_base::env::LEAN_PATH.get()
    {
        search.extend(std::env::split_paths(&p));
    }
    let lean = Toolchain::loaded()?;
    search.push(lean.lib_dir());
    // The runtime decides which externs are C symbols, and computes scalar literals.
    abi::load_toolchain(&lean)?;
    // SAFETY: initialization of the loaded runtime.
    unsafe { abi::lean_initialize_runtime_module() };
    let t0 = std::time::Instant::now();
    // With --file, the main module of FILE (a non-module `.olean` or a module's `.ir`); else
    // the package modules of the roots' closure. Either way with the Lake modules imported:
    // `lean` does not link Lake's library (`libLake_shared`), and loading it next to slean
    // would bring a second copy of the runtime.
    let lake = slean_ir::name::Name::from(name!("Lake"));
    let (env, mods) = if let Some(f) = &file {
        let env = FileEnv::open(f, &search)?;
        let mut infos = env.module_infos()?;
        let main = infos.pop().ok_or("no main module".to_string())?;
        let mut mods: Vec<_> = infos
            .into_iter()
            .filter(|m| m.package.is_none() && lake.is_prefix_of(&m.name))
            .map(Arc::new)
            .collect();
        mods.push(Arc::new(main));
        (env, mods)
    } else {
        let env = FileEnv::open_modules(&roots, &search)?;
        let mods = env
            .module_infos()?
            .into_iter()
            .filter(|m| match &m.package {
                Some(p) => packages.is_empty() || packages.contains(p),
                None => lake.is_prefix_of(&m.name),
            })
            .map(Arc::new)
            .collect();
        (env, mods)
    };
    eprintln!(
        "aot: {} declarations loaded, {} modules to compile ({:.1} s)",
        env.num_decls(),
        mods.len(),
        t0.elapsed().as_secs_f64()
    );
    let env: Arc<dyn slean_ir::jit::JitEnv> = Arc::new(env);
    let t1 = std::time::Instant::now();
    let (objs, stats) = slean_ir::jit::aot::compile_modules(env, &mods, &out, jobs)?;
    eprintln!(
        "aot: {} functions and {} constants compiled ({:.1} s)",
        stats.functions,
        stats.constants,
        t1.elapsed().as_secs_f64()
    );
    let t2 = std::time::Instant::now();
    slean_ir::jit::aot::link_shared(&objs, &lib)?;
    eprintln!(
        "aot: linked {} ({:.1} s)",
        lib.display(),
        t2.elapsed().as_secs_f64()
    );
    Ok(0)
}

/// `slean-ir lower exe|lib|jit|quick ROOT [DIR]`: compiles every module of the toolchain's library whose name
/// starts with ROOT, on one path; `quick` is the first of the two tiers just in time (spec 015 FR12). What
/// `SLEAN_LOG=ir-dump` writes meanwhile is the IR that path lowers (spec 048 FR1), and `code` what it makes of it. The
/// objects stay in DIR, if it is given.
fn lower(args: &[String]) -> Result<(), String> {
    let (path, root, keep) = match args {
        [path, root] => (path, root, None),
        [path, root, dir] => (path, root, Some(PathBuf::from(dir))),
        _ => return Err("usage: slean-ir lower exe|lib|jit|quick ROOT_MODULE [DIR]".into()),
    };
    let lean = Toolchain::loaded()?;
    abi::load_toolchain(&lean)?;
    // SAFETY: initialization of the loaded runtime.
    unsafe { abi::lean_initialize_runtime_module() };
    let name = module(root)?;
    let env = FileEnv::open_modules(std::slice::from_ref(&name), &[lean.lib_dir()])?.into_env();
    let mods: Vec<_> = (env.module_infos()?.into_iter())
        .filter(|m| name.is_prefix_of(&m.name))
        .map(Arc::new)
        .collect();
    if path == "jit" || path == "quick" {
        let mut n = 0;
        for m in &mods {
            for batch in m.decls.chunks(40) {
                let quick = path == "quick";
                let mut jit = slean_ir::jit::Jit::new_tier(env.clone(), env.clone(), quick)?;
                n += jit.compile_addresses_unregistered(batch)?.len();
            }
        }
        println!("lowered {} modules, {n} functions", mods.len());
        return Ok(());
    }
    use slean_ir::jit::aot::{Order, compile_executable_module, compile_modules};
    let tmp = slean_base::env::temp_dir().join(format!("slean-ir-lower-{}", std::process::id()));
    let dir = keep.as_ref().unwrap_or(&tmp);
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let done = match path.as_str() {
        "exe" => {
            let results = slean_base::concurrency::par_map(mods.len(), |i| {
                let out = dir.join(format!("{}.o", mods[i].name));
                let (env, info) = (env.clone(), mods[i].clone());
                compile_executable_module(env, info, &out, Order::Files)
                    .map(|s| s.functions)
                    .map_err(|e| format!("{}: {e}", mods[i].name))
            });
            results.into_iter().sum::<Result<usize, String>>()
        }
        "lib" => compile_modules(env, &mods, dir, slean_base::concurrency::budget())
            .map(|(_, stats)| stats.functions),
        _ => Err(format!("unknown path {path}")),
    };
    if keep.is_none() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    let done = done?;
    println!("lowered {} modules, {} functions", mods.len(), done);
    Ok(())
}

fn main() -> std::process::ExitCode {
    // Keep the symbols object code calls (exported by build.rs) in the binary.
    std::hint::black_box(slean_ir::interp::slean_ir_throw as *const ());
    std::hint::black_box(slean_ir::interp::slean_ir_rt_stack_escape as *const ());
    std::hint::black_box(slean_ir::interp::slean_ir_add_heartbeats as *const ());
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = match args.first().map(String::as_str) {
        Some("dump") => dump(&args[1..]).map(|()| 0),
        Some("exts") => exts(&args[1..]).map(|()| 0),
        Some("aot") => aot(&args[1..]),
        Some("shim") => shim(&args[1..]),
        Some("lower") => lower(&args[1..]).map(|()| 0),
        _ => Err(
            "usage: slean-ir dump FILE... | exts FILE... | aot ... | lower exe|lib|jit|quick ROOT_MODULE [DIR]"
                .to_string(),
        ),
    };
    // (whose end writes C's streams, where Lean's IO writes; fits: a program's code has eight bits)
    std::process::ExitCode::from(r.unwrap_or_else(|e| {
        eprintln!("slean-ir: {e}");
        1
    }) as u8)
}
