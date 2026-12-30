//! `lake`: Lean v4.37.0's Lake on slean's runtime.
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

#[cfg(slean_lake_linked)]
fn run(args: Vec<CString>) -> i32 {
    // Lake elaborates, compiles and evaluates lakefiles.
    slean_frontend::set_up();
    // A reference keeps Lake's own ports in the link.
    std::hint::black_box(slean_lake::entry_points());
    std::hint::black_box(slean_leanexport::entry_points());
    // spec 044 DEC-8: run eligible module builds directly as in-process sessions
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
pub fn main() -> i32 {
    slean_base::panic::install_hook();
    // spec 010 FR49, spec 031 FR149: for the files of the modules that will run in here. (The limit is raised with the first module of a build: what's started before that, `git` as the
    // workspace is loaded or the program of `lake env`, is started as by any process.)
    slean_os::while_many_may_be_open(|| {
        slean_rt::init::reserve_fd_table(4 * slean_rt::init::RESERVED_FDS);
    });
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
    // Every argument as it was given: slean's own options (`--olean`, `--no-cdn`) are read among Lake's own, where Lake
    // reads them, in slean-lake's `cli`, which every command enters (spec 031 FR84).
    let args: Vec<CString> = std::env::args_os()
        .map(|a| os_to_cstring(&a).expect("command-line argument contains a NUL byte"))
        .collect();
    let code = run(args);
    match slean_lake::slean_files::olean_asked() {
        true => again_with_olean(),
        false => code,
    }
}

/// spec 017 FR45: this command in this process's place under `SLEAN_PACK=0`: `.olean` files, for Lean's own tools and stock Lean interop, in it and in
/// the `lean` runs that it starts. The same program under the same name (a multi-call binary dispatches on it) with the same arguments, where an
/// `--olean` asks for nothing more. Its exit code.
fn again_with_olean() -> i32 {
    let arg0 = std::env::args_os().next().unwrap_or_default();
    let exe = std::env::current_exe().unwrap_or_else(|_| arg0.clone().into());
    let exe = match cfg!(windows) && !arg0.is_empty() {
        true => std::path::PathBuf::from(&arg0),
        false => exe,
    };
    let mut cmd = std::process::Command::new(&exe);
    #[cfg(unix)]
    std::os::unix::process::CommandExt::arg0(&mut cmd, &arg0);
    cmd.args(std::env::args_os().skip(1)).env("SLEAN_PACK", "0");
    slean_base::exit_code::in_place(cmd).unwrap_or_else(|e| {
        eprintln!("error: {}: {e}", exe.display());
        1
    })
}
