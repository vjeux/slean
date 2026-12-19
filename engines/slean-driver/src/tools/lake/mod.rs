//! `lake`: Lean v4.36.0's Lake on slean's runtime.
//!
//! Lean's own Lake: its Lean code, compiled to C by Lean, linked with slean's runtime and IR
//! interpreter (`cargo xtask slean` builds it into the toolchain's `bin/lake`), its modules
//! replaced one by one by Rust (slean-lake's ports), with Lake's own test suite as the bar. Its
//! `main` (`LakeMain`) is Rust: [`slean_lake::lake_main`], run as Lean's generated C `main` runs
//! it. spec 031 FR84 (DEC-1): slean-lake is the one Lake: every command enters its `cli`.

use std::ffi::CString;

// slean's runtime and interpreter, which Lake's code runs on, come with the frontend crate.
use slean_frontend as _;
// The library this binary runs (its entry points are named only when Lake is linked).
use slean_lake as _;
use slean_leanexport as _;

/// Keeps the code Lake's compiled Lean calls in the link.
#[cfg(slean_lake_linked)]
fn keep_entry_points() {
    // Keep slean-ir's interpreter entry points in the link: Lake evaluates lakefiles.
    std::hint::black_box(slean_frontend::interpreter_entry_points());
    // And the ports of Lean's own code (Lake parses, elaborates and compiles lakefiles).
    std::hint::black_box(slean_frontend::lean_entry_points());
    // And the kernel the elaborator calls.
    std::hint::black_box(slean_frontend::kernel_entry_points());
    // And Lake's own ports.
    std::hint::black_box(slean_lake::entry_points());
    std::hint::black_box(slean_leanexport::entry_points());
}

#[cfg(slean_lake_linked)]
fn run(args: Vec<CString>) -> i32 {
    keep_entry_points();
    // spec 015 FR37: the workspace's ahead-of-time library update, which Lake's commands start in
    // the background once its imports are built or fetched.
    slean_lake::cli::main::set_aot_update(crate::aot::auto_update);
    // spec 044 DEC-8 / spec 017 DEC-13: run eligible module builds directly as in-process sessions
    // inside this multi-call `lake` binary (zero worker subprocesses, zero JSON pipes).
    #[cfg(all(target_os = "linux", feature = "slean-runtime"))]
    {
        slean_lake::lake_main::set_in_process_hooks(
            crate::lake_worker::prepare_in_process_sessions,
            crate::lake_worker::init_in_process_lean,
            crate::lake_worker::freeze_in_process_sessions,
        );
        slean_lake::build::lake_workers::set_in_process_runner(crate::lake_worker::run_in_process);
    }
    slean_lake::lake_main::run(args)
}

#[cfg(not(slean_lake_linked))]
fn run(_args: Vec<CString>) -> i32 {
    eprintln!("lake: built without Lake (build it with `cargo xtask slean`)");
    1
}

/// `lake`'s `main`: the multi-call `lean` runs it when started as `lake` (spec 004 FR26).
pub fn main() -> ! {
    slean_base::panic::install_hook();
    // `init!` steps compute some constants with the interpreter (spec 002 FR5); registered before
    // any of Lean's initializers runs.
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    let os_to_cstring = |a: &std::ffi::OsStr| -> Result<CString, std::ffi::NulError> {
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            CString::new(a.as_bytes())
        }
        #[cfg(not(unix))]
        {
            CString::new(a.to_string_lossy().as_bytes())
        }
    };
    // The oracle's convention (as `slean`'s): with `SLEAN_INTERNAL_TRACE` naming a file, every invocation
    // appends its arguments to it, so a test that ran slean's lake counts as exercising slean.
    if let Some(trace) = std::env::var_os("SLEAN_INTERNAL_TRACE")
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(trace)
    {
        use std::io::Write;
        let line: Vec<String> = std::env::args_os()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let _ = writeln!(f, "{}", line.join(" "));
    }
    // slean's own options (`--olean`, `--no-cdn`) are taken out; every command then enters
    // slean-lake's `cli` (spec 031 FR84).
    let utf8: Option<Vec<String>> = std::env::args_os()
        .skip(1)
        .map(|a| a.into_string().ok())
        .collect();
    let mut relayed = None;
    // spec 017 FR45: `lake --olean` is `SLEAN_PACK=0 lake`: `.olean` files, for Lean's own tools and
    // stock Lean interop, in this run and the `lean` runs it starts (run again with the variable).
    if let Some(utf8) = &utf8
        && utf8.iter().any(|a| a == "--olean")
        && !slean_base::packs_off(std::env::var_os("SLEAN_PACK").as_deref())
    {
        let rest: Vec<&String> = utf8.iter().filter(|a| *a != "--olean").collect();
        let arg0 = std::env::args_os().next().unwrap_or_default();
        let exe = std::env::current_exe().unwrap_or_else(|_| arg0.clone().into());
        // The same program under the same name (a multi-call binary dispatches on it).
        let mut cmd = std::process::Command::new(if cfg!(windows) && !arg0.is_empty() {
            std::path::PathBuf::from(&arg0)
        } else {
            exe
        });
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            cmd.arg0(&arg0);
        }
        let status = cmd.args(rest).env("SLEAN_PACK", "0").status();
        std::process::exit(status.ok().and_then(|s| s.code()).unwrap_or(1));
    }
    if let Some(mut utf8) = utf8 {
        // `--olean` with `SLEAN_PACK=0` already set: nothing more to do.
        let given = utf8.len();
        utf8.retain(|a| a != "--olean");
        // spec 035 FR16: `--no-cdn`, slean's own option, fetches nothing; Lean's Lake never sees it.
        slean_lake::cdn::take_no_cdn(&mut utf8);
        if utf8.len() != given {
            relayed = Some(utf8);
        }
    }
    let program = std::env::args_os().next().unwrap_or_default();
    let args: Vec<CString> = match relayed {
        Some(rest) => std::iter::once(os_to_cstring(&program))
            .chain(rest.into_iter().map(CString::new))
            .map(|a| a.expect("command-line argument contains a NUL byte"))
            .collect(),
        None => std::env::args_os()
            .map(|a| os_to_cstring(&a).expect("command-line argument contains a NUL byte"))
            .collect(),
    };
    slean_rt::io::process_exit(run(args));
}
