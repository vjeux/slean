//! `lake`: Lean v4.36.0's Lake on slean's runtime.
//!
//! For now this is Lean's own Lake: its Lean code, compiled to C by Lean, linked with slean's
//! runtime and IR interpreter (`cargo xtask slean` builds it into the toolchain's `bin/lake`).
//! Lake's modules are then replaced one by one by Rust, starting from `slean-build`'s build
//! engine, with Lake's own test suite as the bar.

use std::ffi::{CString, c_char, c_int};

// slean's runtime and interpreter, which Lake's code runs on, come with the frontend crate.
use slean_frontend as _;
use slean_leanexport as _;

/// With slean-rt as the runtime, Rust allocations go to its heap (as `slean`'s).
#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;

#[cfg(slean_lake_linked)]
unsafe extern "C" {
    /// `main` of Lake's `LakeMain` module, renamed when `cargo xtask stdlib` compiles it.
    fn slean_lake_main(argc: c_int, argv: *mut *mut c_char) -> c_int;
}

#[cfg(slean_lake_linked)]
fn run(argc: c_int, argv: *mut *mut c_char) -> i32 {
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
    // SAFETY: `argv` holds `argc` valid NUL-terminated strings followed by a null pointer and
    // outlives the call, as `main`'s arguments would.
    unsafe { slean_lake_main(argc, argv) }
}

#[cfg(not(slean_lake_linked))]
fn run(_argc: c_int, _argv: *mut *mut c_char) -> i32 {
    eprintln!("lake: built without Lake (build it with `cargo xtask slean`)");
    1
}

// The coverage hooks Lean's instrumented C calls (`cargo xtask slean --coverage`); linked only
// when named.
#[cfg(feature = "coverage")]
use slean_coverage as _;

fn main() {
    slean_panic::install_hook();
    // `init!` steps compute some constants with the interpreter (spec 016 FR22); registered before
    // any of Lean's initializers runs.
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    use std::os::unix::ffi::OsStrExt;
    // The oracle's convention (as `slean`'s): with `SLEAN_TRACE` naming a file, every invocation
    // appends its arguments to it, so a test that ran slean's lake counts as exercising slean.
    if let Some(trace) = std::env::var_os("SLEAN_TRACE")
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
    // `SLEAN_LAKE_NATIVE=0` turns that off); the rest go to Lean's Lake below, with the
    // arguments the native path hands over when it consumed input they now carry.
    let utf8: Option<Vec<String>> = std::env::args_os()
        .skip(1)
        .map(|a| a.into_string().ok())
        .collect();
    let mut relayed = None;
    if let Some(utf8) = utf8 {
        match slean_build::lake::native::try_lake(&utf8) {
            slean_build::lake::native::Lake::Ran(code) => std::process::exit(code),
            slean_build::lake::native::Lake::Delegate(args) => relayed = args,
        }
    }
    let program = std::env::args_os().next().unwrap_or_default();
    let args: Vec<CString> = match relayed {
        Some(rest) => std::iter::once(CString::new(program.as_bytes()))
            .chain(rest.into_iter().map(CString::new))
            .map(|a| a.expect("command-line argument contains a NUL byte"))
            .collect(),
        None => std::env::args_os()
            .map(|a| CString::new(a.as_bytes()).expect("command-line argument contains a NUL byte"))
            .collect(),
    };
    let mut argv: Vec<*mut c_char> = args.iter().map(|a| a.as_ptr().cast_mut()).collect();
    argv.push(std::ptr::null_mut());
    let argc = c_int::try_from(args.len()).expect("too many arguments");
    std::process::exit(run(argc, argv.as_mut_ptr()));
}
