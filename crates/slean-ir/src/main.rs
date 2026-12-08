//! `slean-ir`: development commands for the IR engine.
//!
//! - `slean-ir dump FILE...`: print the IR declarations of `.ir` or `.olean` files, one per
//!   declaration, exactly as Lean's `toString` prints them.
//! - `slean-ir run FILE [ARGS...]`: run `main` of a compiled module (the `.olean` of a non-module
//!   file or a module's `.ir`) with slean-ir's interpreter, like `lean --run` does with Lean's;
//!   compiled code comes from the reference toolchain (`$LEAN_SYSROOT` or `lean --print-prefix`).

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
        "usage: slean-ir run [--no-native] [--jit] [--jit-range A:B] [--jit-verbose] FILE [ARGS...]
  --no-native    native code only for externs and [init] declarations (prefer_native false)
  --jit          compile the main module's functions with Cranelift before running
  --jit-range    compile only functions A..B of the main module (sorted by name, each with its
                 _boxed version), for bisecting
  --jit-verbose  list the compiled functions on stderr";
    let mut args = args;
    let mut prefer_native = true;
    let mut jit = false;
    let mut range = None;
    let mut verbose = false;
    loop {
        match args.first().map(String::as_str) {
            Some("--no-native") => prefer_native = false,
            Some("--jit") => jit = true,
            Some("--jit-verbose") => verbose = true,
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
    let env = env.into_env();
    // The compiled code lives as long as the process.
    let _jit = if jit {
        Some(compile_main_module(&env, range, verbose)?)
    } else {
        None
    };
    let main_args = args[1..].to_vec();
    let r = std::thread::Builder::new()
        .stack_size(stack_size())
        .spawn(move || {
            // A thread Lean's runtime did not start: register it, or every allocation takes
            // mimalloc's slow path (`runtime/alloc_tls.h`).
            // SAFETY: the runtime is initialized.
            unsafe { abi::lean_initialize_thread() };
            let r = interp::catch(|| interp::with_interpreter(env, |i| i.run_main(&main_args)));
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

/// Compiles the functions of `env`'s main module to native code.
/// Compiles the functions of `env`'s main module to native code: all of them, or groups `a..b`
/// of them (a function with its `_boxed` version, sorted by name).
fn compile_main_module(
    env: &Arc<FileEnv>,
    range: Option<(usize, usize)>,
    verbose: bool,
) -> Result<slean_ir::jit::Jit, String> {
    let mut jit = slean_ir::jit::Jit::new(env.clone(), env.clone())?;
    let mut names = env.main_module_decls();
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
        let keep: std::collections::HashSet<_> = groups[a.min(groups.len())..b.min(groups.len())]
            .iter()
            .cloned()
            .collect();
        names.retain(|n| keep.contains(&base(n)));
    }
    let compiled = interp::catch(|| jit.compile(&names)).and_then(|r| r)?;
    if verbose {
        for n in &compiled {
            eprintln!("jit: {n}");
        }
        eprintln!("jit: {} functions compiled", compiled.len());
    }
    Ok(jit)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = match args.first().map(String::as_str) {
        Some("dump") => dump(&args[1..]).map(|()| 0),
        Some("exts") => exts(&args[1..]).map(|()| 0),
        Some("run") => run(&args[1..]),
        _ => Err(
            "usage: slean-ir dump FILE... | exts FILE... | run [--no-native] [--jit] FILE [ARGS...]"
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
