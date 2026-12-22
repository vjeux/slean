//! `slean-ir`: development commands for the IR engine.
//!
//! - `slean-ir dump FILE...`: print the IR declarations of `.ir` or `.olean` files, one per
//!   declaration, exactly as Lean's `toString` prints them.
//! - `slean-ir run FILE [ARGS...]`: run `main` of a compiled module (the `.olean` of a non-module
//!   file or a module's `.ir`) with slean-ir's interpreter, like `lean --run` does with Lean's;
//!   compiled code comes from the reference toolchain (`$LEAN_SYSROOT` or `lean --print-prefix`).
//! - `slean-ir aot ... ROOT_MODULE...`: compile packages to a shared library ([`slean_ir::jit::aot`]).
//! - `slean-ir custom-externs FILE...`: the externs of `.lean` sources or built `.ir`/`.olean` files
//!   that need C code (spec 015 FR21, [`slean_ir::custom_externs`]), one per line.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use slean_ir::abi;
use slean_ir::fileenv::FileEnv;
use slean_ir::interp;
use std::sync::Arc;

fn dump(files: &[String]) -> Result<(), String> {
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for f in files {
        let p = Path::new(f);
        let m = if p.extension().is_some_and(|e| e == "ir") {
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

/// `custom-externs`: the externs of the sources (`.lean`) and built modules (`.ir`, `.olean`) in
/// `files` that need C code, with the reference toolchain's runtime loaded as `run` has it.
fn custom_externs(files: &[String]) -> Result<(), String> {
    abi::load_toolchain(&abi::toolchain_dir()?)?;
    let (src, ir): (Vec<PathBuf>, Vec<PathBuf>) = files
        .iter()
        .map(PathBuf::from)
        .partition(|p| p.extension().is_some_and(|e| e == "lean"));
    let exported = slean_ir::exports_in_sources(&src)?;
    for needs in [
        slean_ir::custom_externs_in_sources(&src)?,
        slean_ir::custom_externs(&ir)?,
    ] {
        let functions = needs.functions.difference(&exported);
        functions
            .chain(&needs.code)
            .for_each(|need| println!("{need}"));
    }
    Ok(())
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

/// Lean's default thread stack size for running `main` (`LEAN_DEFAULT_THREAD_STACK_SIZE` plus
/// `LEAN_STACK_BUFFER_SPACE`), or `LEAN_STACK_SIZE_KB` (`set_thread_stack_size_from_env`).
fn stack_size() -> usize {
    let base = std::env::var("LEAN_STACK_SIZE_KB")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .map_or(1 << 30, |kb| kb * 1024);
    base + 128 * 1024
}

fn run(args: &[String]) -> Result<u32, String> {
    const USAGE: &str =
        "usage: slean-ir run [--no-native] [--jit] [--jit-range A:B] [--jit-verbose] [--dynlib LIB]... FILE [ARGS...]
  --no-native    native code only for externs and [init] declarations (prefer_native false)
  --jit          compile the main module's functions with Cranelift before running
  --jit-range    compile only functions A..B of the main module (sorted by name, each with its
                 _boxed version), for bisecting
  --jit-verbose  list the compiled functions on stderr
  --dynlib       load the shared library LIB (from `slean-ir aot`) and run the main module's
                 native initializer before `main`; several are loaded in order, so that an
                 earlier one's symbols interpose on a later one's (an overlay before its base)";
    let mut args = args;
    let mut prefer_native = true;
    let mut jit = false;
    let mut range = None;
    let mut verbose = false;
    let mut dynlibs: Vec<PathBuf> = Vec::new();
    loop {
        match args.first().map(String::as_str) {
            Some("--no-native") => prefer_native = false,
            Some("--jit") => jit = true,
            Some("--jit-verbose") => verbose = true,
            Some("--dynlib") => {
                dynlibs.push(PathBuf::from(args.get(1).ok_or(USAGE)?));
                args = &args[1..];
            }
            Some("--jit-range") => {
                let r = args.get(1).ok_or(USAGE)?;
                let (a, b) = r.split_once(':').ok_or(USAGE)?;
                let p = |s: &str| s.parse::<usize>().map_err(|e| format!("--jit-range: {e}"));
                range = Some((p(a)?, p(b)?));
                args = &args[1..];
            }
            _ => break,
        }
        args = &args[1..];
    }
    let Some(file) = args.first() else {
        return Err(USAGE.to_string());
    };
    let file = PathBuf::from(file);
    let dir = abi::toolchain_dir()?;
    abi::load_toolchain(&dir)?;
    // SAFETY: initialization of the loaded runtime, in Lean's order (`lean::initializer`, then
    // `io_mark_end_initialization`, then the task manager).
    unsafe {
        abi::lean_initialize_runtime_module();
        abi::lean_initialize();
        abi::lean_io_mark_end_initialization();
        abi::lean_init_task_manager();
    }
    let mut search = vec![dir.join("lib").join("lean")];
    if let Some(p) = file.parent() {
        search.push(p.to_path_buf());
    }
    let mut env = FileEnv::open(&file, &search)?;
    env.set_prefer_native(prefer_native);
    // The native initializer of the main module, from the libraries `slean-ir aot` made.
    let init_sym = if dynlibs.is_empty() {
        None
    } else {
        for lib in &dynlibs {
            // spec 015 FR18: the shim its note names first (the functions of Lean's own libraries
            // it calls that this process lacks: on the all-Rust binary, Lean's specializations), as
            // the loader of `lean` loads it.
            if let Some(cache) = slean_ir::jit::shim::cache_dir() {
                let key = slean_ir::jit::seal::key()?;
                let has = |s: &str| abi::bindable(s);
                let search = slean_ir::jit::shim::library_search_path();
                slean_ir::jit::shim::load_library_shim(lib, &search, &cache, &has, &key)?;
            }
            abi::load_library(lib)?;
        }
        let info = env
            .module_infos()?
            .pop()
            .ok_or("no main module".to_string())?;
        Some(slean_ir::name::module_init_fn_name(
            &info.name,
            info.package.as_deref(),
            slean_ir::name::IrPhases::All,
        ))
    };
    let env = env.into_env();
    // The compiled code lives as long as the process.
    let _jit = if jit {
        Some(compile_main_module(&env, range, verbose)?)
    } else {
        None
    };
    let main_args = args[1..].to_vec();
    // `run_main` passes `name("main")` to `with_interpreter`.
    let main_id = slean_ir::code::intern(&slean_ir::name::Name::from_dotted("main"));
    let r = std::thread::Builder::new()
        .stack_size(stack_size())
        .spawn(move || {
            // A thread Lean's runtime did not start: register it, or every allocation takes
            // mimalloc's slow path (`runtime/alloc_tls.h`).
            // SAFETY: the runtime is initialized.
            unsafe { abi::lean_initialize_thread() };
            let r = interp::catch(|| {
                if let Some(sym) = &init_sym {
                    run_module_init(sym);
                }
                interp::with_interpreter(env, Some(main_id), |i| i.run_main(&main_args))
            });
            // SAFETY: as above, at the end of the thread's Lean code.
            unsafe { abi::lean_finalize_thread() };
            r
        })
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "the interpreter thread panicked".to_string())?;
    match r {
        Ok(code) => {
            // Like Lean's `scoped_task_manager`: wait for dedicated tasks still running.
            // SAFETY: the task manager was initialized above.
            unsafe { abi::lean_finalize_task_manager() };
            Ok(code)
        }
        Err(msg) => {
            abi::print_error(&msg);
            Ok(1)
        }
    }
}

/// Runs the module initializer `sym` (`lean_object* sym(uint8_t builtin)`), as `runModInit`
/// does; an error result is an interpreter error.
fn run_module_init(sym: &str) {
    match abi::run_initializer(sym, false) {
        None => interp::throw(format!("module initializer {sym} not found")),
        Some(false) => interp::throw(format!("{sym} failed")),
        Some(true) => {}
    }
}

/// Compiles the functions of `env`'s main module to native code: all of them, or groups `a..b`
/// of them (a function with its `_boxed` version, sorted by name).
fn compile_main_module(
    env: &Arc<FileEnv>,
    range: Option<(usize, usize)>,
    verbose: bool,
) -> Result<slean_ir::jit::Jit, String> {
    let mut jit = slean_ir::jit::Jit::new(env.clone(), env.clone())?;
    let mut names = env.main_module_decls()?;
    if let Some((a, b)) = range {
        let base = |n: &slean_ir::Name| {
            if n.last_str() == Some("_boxed") {
                n.prefix()
            } else {
                n.clone()
            }
        };
        let mut groups: Vec<slean_ir::Name> = names.iter().map(base).collect();
        groups.sort_by_key(|n| n.to_string());
        groups.dedup();
        let keep: slean_ir::code::FxSet<_> = groups[a.min(groups.len())..b.min(groups.len())]
            .iter()
            .cloned()
            .collect();
        names.retain(|n| keep.contains(&base(n)));
    }
    let compiled = interp::catch(|| Ok(jit.compile(&names))).and_then(|r| r)?;
    if verbose {
        for n in &compiled {
            eprintln!("jit: {n}");
        }
        eprintln!("jit: {} functions compiled", compiled.len());
    }
    Ok(jit)
}

/// `slean-ir aot`: compiles the modules of packages (every module with a package, by default all
/// of the closure's but Lean's own) to object files and links them into one shared library.
/// `slean-ir shim PLUGIN [--lack SYMBOL]... [--out DIR]`: builds the shim of a plugin (spec 015
/// FR18) for this process, as if it lacked the `--lack` symbols too, into DIR.
fn shim(args: &[String]) -> Result<u32, String> {
    let mut plugin = None;
    let mut lack = slean_ir::code::FxSet::default();
    let mut out = std::env::temp_dir().join("slean-plugin-shims");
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
    let dir = abi::toolchain_dir()?;
    abi::load_toolchain(&dir)?;
    let search = slean_ir::jit::shim::library_search_path();
    let has = |s: &str| {
        !lack.contains(s)
            && match &exports {
                Some(e) => e.contains(s),
                None => !abi::lookup_symbol(s).is_null(),
            }
    };
    let t0 = std::time::Instant::now();
    let key = slean_ir::jit::seal::key()?;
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

fn aot(args: &[String]) -> Result<u32, String> {
    const USAGE: &str = "usage: slean-ir aot [--lean-path DIR]... [--package NAME]... [--jobs N] --out DIR --lib LIB (ROOT_MODULE... | --file FILE)
  Compiles the IR of the modules of ROOT_MODULE's import closure that belong to a package (every
  package, or those named by --package), or of FILE's main module alone (an `.olean`, or a
  module's `.ir`), to DIR/<Module>.o with Cranelift, and links them into the shared library LIB
  (`lean --load-dynlib=LIB` runs them natively; `slean-ir run --dynlib LIB FILE` for --file).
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
            _ => roots.push(slean_ir::name::Name::from_dotted(a)),
        }
    }
    let (Some(out), Some(lib)) = (out, lib) else {
        return Err(USAGE.to_string());
    };
    if roots.is_empty() && file.is_none() {
        return Err(USAGE.to_string());
    }
    if search.is_empty()
        && let Ok(p) = std::env::var("LEAN_PATH")
    {
        search.extend(std::env::split_paths(&p));
    }
    let dir = abi::toolchain_dir()?;
    search.push(dir.join("lib").join("lean"));
    // The runtime decides which externs are C symbols, and computes scalar literals.
    abi::load_toolchain(&dir)?;
    // SAFETY: initialization of the loaded runtime.
    unsafe { abi::lean_initialize_runtime_module() };
    let t0 = std::time::Instant::now();
    // With --file, the main module of FILE (a non-module `.olean` or a module's `.ir`); else
    // the package modules of the roots' closure. Either way with the Lake modules imported:
    // `lean` does not link Lake's library (`libLake_shared`), and loading it next to slean
    // would bring a second copy of the runtime.
    let lake = slean_ir::name::Name::from_dotted("Lake");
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

/// `slean-ir lower exe|lib|jit ROOT`: compiles every module of the toolchain's library whose name
/// starts with ROOT, on one path, and keeps nothing: what `SLEAN_LOG=ir-dump` writes meanwhile is the
/// IR that path lowers (spec 048 FR1).
fn lower(args: &[String]) -> Result<(), String> {
    let [path, root] = args else {
        return Err("usage: slean-ir lower exe|lib|jit ROOT_MODULE".into());
    };
    let dir = abi::toolchain_dir()?;
    abi::load_toolchain(&dir)?;
    // SAFETY: initialization of the loaded runtime.
    unsafe { abi::lean_initialize_runtime_module() };
    let name = slean_ir::name::Name::from_dotted(root);
    let env = Arc::new(FileEnv::open_modules(
        std::slice::from_ref(&name),
        &[dir.join("lib").join("lean")],
    )?);
    let mods: Vec<_> = (env.module_infos()?.into_iter())
        .filter(|m| name.is_prefix_of(&m.name))
        .map(Arc::new)
        .collect();
    if path == "jit" {
        let mut n = 0;
        for m in &mods {
            for batch in m.decls.chunks(40) {
                let mut jit = slean_ir::jit::Jit::new(env.clone(), env.clone())?;
                n += jit.compile_addresses_unregistered(batch)?.len();
            }
        }
        println!("lowered {} modules, {n} functions", mods.len());
        return Ok(());
    }
    use slean_ir::jit::aot::{Order, compile_executable_module, compile_module};
    let executable = match path.as_str() {
        "exe" => true,
        "lib" => false,
        _ => return Err(format!("unknown path {path}")),
    };
    let tmp = std::env::temp_dir().join(format!("slean-ir-lower-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let results = slean_base::concurrency::par_map(mods.len(), |i| {
        let (env, info, out) = (env.clone(), mods[i].clone(), tmp.join(format!("{i}.o")));
        let r = match executable {
            true => compile_executable_module(env, info, &out, Order::Files),
            false => compile_module(env, info, &out),
        };
        r.map(|s| s.functions)
            .map_err(|e| format!("{}: {e}", mods[i].name))
    });
    let _ = std::fs::remove_dir_all(&tmp);
    let done: usize = results.iter().flatten().sum();
    let failed: Vec<String> = results.into_iter().filter_map(Result::err).collect();
    if !failed.is_empty() {
        return Err(failed.join("\n"));
    }
    println!("lowered {} modules, {} functions", mods.len(), done);
    Ok(())
}

fn main() -> ExitCode {
    // Keep the symbols object code calls (exported by build.rs) in the binary.
    std::hint::black_box(slean_ir::interp::slean_ir_throw as *const ());
    std::hint::black_box(slean_ir::jit::aot::slean_aot_resolve as *const ());
    std::hint::black_box(slean_ir::interp::slean_ir_rt_stack_escape as *const ());
    std::hint::black_box(slean_ir::interp::slean_ir_add_heartbeats as *const ());
    std::hint::black_box(slean_ir::interp::slean_aot_session_const as *const ());
    std::hint::black_box(&raw const slean_ir::abi::slean_aot_sessions);
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = match args.first().map(String::as_str) {
        Some("dump") => dump(&args[1..]).map(|()| 0),
        Some("exts") => exts(&args[1..]).map(|()| 0),
        Some("run") => run(&args[1..]),
        Some("aot") => aot(&args[1..]),
        Some("shim") => shim(&args[1..]),
        Some("lower") => lower(&args[1..]).map(|()| 0),
        Some("custom-externs") => custom_externs(&args[1..]).map(|()| 0),
        _ => Err(
            "usage: slean-ir dump FILE... | exts FILE... | run [--no-native] [--jit] FILE [ARGS...] | aot ... | lower exe|lib|jit ROOT_MODULE | custom-externs FILE..."
                .to_string(),
        ),
    };
    match r {
        Ok(code) => {
            // Lean's `exit` flushes C stdio, where Lean's IO writes.
            std::process::exit(code as i32)
        }
        Err(e) => {
            eprintln!("slean-ir: {e}");
            ExitCode::FAILURE
        }
    }
}
