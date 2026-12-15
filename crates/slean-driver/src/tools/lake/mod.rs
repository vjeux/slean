//! `lake`: Lean v4.36.0's Lake on slean's runtime.
//!
//! Lean's own Lake: its Lean code, compiled to C by Lean, linked with slean's runtime and IR
//! interpreter (`cargo xtask slean` builds it into the toolchain's `bin/lake`), its modules
//! replaced one by one by Rust (slean-lake's ports; `slean-build`'s build engine for the
//! commands it covers natively), with Lake's own test suite as the bar. Its `main` (`LakeMain`)
//! is Rust: [`slean_lake::lake_main`], run as Lean's generated C `main` runs it.

use std::ffi::CString;

// slean's runtime and interpreter, which Lake's code runs on, come with the frontend crate.
use slean_frontend as _;
// The library this binary runs (its entry points are named only when Lake is linked).
use slean_lake as _;
use slean_leanexport as _;

slean_version::if_ge_4_35! {
    slean_version::if_lt_4_37! {
        mod daemon;
    }
}

/// Keeps the code Lake's compiled Lean calls in the link.
#[cfg(slean_lake_linked)]
fn keep_entry_points() {
    // Keep slean-ir's interpreter entry points in the link: Lake evaluates lakefiles.
    std::hint::black_box(slean_frontend::interpreter_entry_points());
    // And the elaborator core's ports, which the Lean code linked here calls.
    std::hint::black_box(slean_frontend::meta_entry_points());
    // And the kernel the elaborator calls.
    std::hint::black_box(slean_frontend::kernel_entry_points());
    // And the parser ports (Lake parses lakefiles).
    std::hint::black_box(slean_frontend::parser_entry_points());
    // And the tactics track's ports (Lake elaborates lakefiles, whose tactics they run).
    std::hint::black_box(slean_frontend::tactic_entry_points());
    // And the match compiler's ports (Lake elaborates lakefiles' `match`es).
    std::hint::black_box(slean_frontend::meta_match_entry_points());
    std::hint::black_box(slean_frontend::simp_entry_points());
    // And the compiler ports (Lake compiles lakefiles' definitions).
    std::hint::black_box(slean_frontend::compiler_entry_points());
    // And the declaration elaborators' ports (Lake elaborates lakefiles' structures).
    std::hint::black_box(slean_frontend::elab_decl_entry_points());
    // And Lake's own ports.
    std::hint::black_box(slean_lake::entry_points());
    std::hint::black_box(slean_leanexport::entry_points());
}

#[cfg(slean_lake_linked)]
fn run(args: Vec<CString>) -> i32 {
    keep_entry_points();
    // spec 031 FR25 (Step 2B): the offer's command line through slean-lake-runner's entry, which
    // loads with Lake's own exported loader and hands the rest to Lake's own CLI; behind
    // `SLEAN_DEBUG=lake-runner-entry` until slean-lake's CLI goes.
    let offer = |a: &CString| a.to_bytes().starts_with(b"--slean-describe");
    if slean_config::env::debug("lake-runner-entry") && args.iter().skip(1).any(offer) {
        return slean_lake::lake_main::run_with(args, slean_lake_runner::entry::main);
    }
    slean_lake::lake_main::run(args)
}

/// Lake's modules initialized as for `lake`, then `main` (the warm daemon's, spec 030 FR19).
#[cfg(slean_lake_linked)]
fn run_with(main: fn(lean_obj::Obj) -> Result<lean_obj::Obj, lean_obj::Obj>) -> i32 {
    keep_entry_points();
    let program = std::env::args_os().next().unwrap_or_default();
    #[cfg(unix)]
    let arg = {
        use std::os::unix::ffi::OsStrExt;
        CString::new(program.as_bytes()).expect("no NUL")
    };
    #[cfg(not(unix))]
    let arg = CString::new(program.to_string_lossy().as_bytes()).expect("no NUL");
    let args = vec![arg];
    slean_lake::lake_main::run_with(args, main)
}

#[cfg(not(slean_lake_linked))]
fn run(_args: Vec<CString>) -> i32 {
    eprintln!("lake: built without Lake (build it with `cargo xtask slean`)");
    1
}

#[cfg(not(slean_lake_linked))]
fn run_with(_main: fn(lean_obj::Obj) -> Result<lean_obj::Obj, lean_obj::Obj>) -> i32 {
    run(Vec::new())
}

// The coverage hooks Lean's instrumented C calls (`cargo xtask slean --coverage`); linked only
// when named.
#[cfg(feature = "coverage")]
use slean_coverage as _;

/// `lake`'s `main`: the multi-call `lean` runs it when started as `lake` (spec 004 FR26).
pub fn main() -> ! {
    slean_panic::install_hook();
    // `init!` steps compute some constants with the interpreter (spec 016 FR22); registered before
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
    // The warm daemon (spec 030 FR19), started by a client with its own environment (v4.35-v4.36;
    // on <= v4.34 and >= v4.37 Lake is Lean's compiled code).
    slean_version::if_ge_4_35! {
        slean_version::if_lt_4_37! {
            if std::env::args_os()
                .nth(1)
                .is_some_and(|a| a == daemon::OPTION)
            {
                let rest: Vec<String> = std::env::args_os()
                    .skip(2)
                    .map(|a| a.to_string_lossy().into_owned())
                    .collect();
                std::process::exit(daemon::serve(&rest));
            }
        }
    }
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
    // The commands the Rust Lake covers run natively (slean-build's `lake::native`;
    // `SLEAN_OFF=lake-native` turns that off); the rest go to Lean's Lake below, with the
    // arguments the native path hands over when it consumed input they now carry.
    let utf8: Option<Vec<String>> = std::env::args_os()
        .skip(1)
        .map(|a| a.into_string().ok())
        .collect();
    let mut relayed = None;
    // spec 038 FR2: `lake --olean` is `SLEAN_OLEAN=1 lake`: `.olean` files, for Lean's own tools and
    // stock Lean interop, in this run and the `lean` runs it starts (run again with the variable).
    if let Some(utf8) = &utf8
        && utf8.iter().any(|a| a == "--olean")
        && std::env::var_os("SLEAN_OLEAN").is_none_or(|v| v != "1")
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
        let status = cmd.args(rest).env("SLEAN_OLEAN", "1").status();
        std::process::exit(status.ok().and_then(|s| s.code()).unwrap_or(1));
    }
    // spec 037 FR4: `--no-cdn`, slean's own option, fetches nothing; Lean's Lake never sees it.
    let mut no_cdn = false;
    // v4.33 and v4.34: Lake is Lean's compiled code, with no native path (spec 036 FR4).
    if let Some(mut utf8) = utf8.filter(|_| slean_version::LEAN_MINOR >= 35) {
        // `--olean` with `SLEAN_OLEAN=1` already set: nothing more to do.
        let given = utf8.len();
        utf8.retain(|a| a != "--olean");
        no_cdn = slean_build::lake::cdn::take_no_cdn(&mut utf8);
        if utf8.len() != given {
            relayed = Some(utf8.clone());
        }
        // `lake build` through the warm daemon, when `SLEAN_DAEMON` asks (spec 030 FR19); not with
        // `--no-cdn`, which only this process knows.
        if !no_cdn && let Some(code) = slean_build::daemon::client::route_lake(&utf8) {
            std::process::exit(code);
        }
        match slean_build::lake::native::try_lake(&utf8) {
            slean_build::lake::native::Lake::Ran(code) => std::process::exit(code),
            // Without arguments of its own, Lean's Lake gets these (`--no-cdn`, `--olean` taken out).
            slean_build::lake::native::Lake::Delegate(args) => relayed = args.or(relayed),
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
    std::process::exit(run(args));
}
