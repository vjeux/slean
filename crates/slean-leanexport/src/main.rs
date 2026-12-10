//! slean's `leanexport`: Lean's `leanexport` driver (lean4 `src/LeanExport.lean`, its C `main`
//! renamed `slean_leanexport_main` by `cargo xtask slean`) linked with slean's Rust ports, so the
//! exporter runs `slean-leanexport`'s LeanExport ports and the rest of slean's frontend, as
//! slean's `lake` does for Lake.

use std::ffi::{CString, c_char, c_int};

use slean_frontend as _;

#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;

#[cfg(slean_leanexport_linked)]
unsafe extern "C" {
    fn slean_leanexport_main(argc: c_int, argv: *mut *mut c_char) -> c_int;
}

#[cfg(slean_leanexport_linked)]
fn run(argc: c_int, argv: *mut *mut c_char) -> i32 {
    std::hint::black_box(slean_frontend::interpreter_entry_points());
    std::hint::black_box(slean_frontend::meta_entry_points());
    std::hint::black_box(slean_frontend::kernel_entry_points());
    std::hint::black_box(slean_frontend::parser_entry_points());
    std::hint::black_box(slean_frontend::tactic_entry_points());
    std::hint::black_box(slean_frontend::meta_match_entry_points());
    std::hint::black_box(slean_frontend::simp_entry_points());
    std::hint::black_box(slean_frontend::compiler_entry_points());
    std::hint::black_box(slean_frontend::elab_decl_entry_points());
    std::hint::black_box(slean_leanexport::entry_points());
    // SAFETY: `argv` holds `argc` NUL-terminated strings and a final null pointer, alive for the
    // whole call, as a C `main` expects.
    unsafe { slean_leanexport_main(argc, argv) }
}

#[cfg(not(slean_leanexport_linked))]
fn run(_argc: c_int, _argv: *mut *mut c_char) -> i32 {
    eprintln!("leanexport: built without LeanExport (build it with `cargo xtask slean`)");
    1
}

#[cfg(feature = "coverage")]
use slean_coverage as _;

fn main() {
    slean_panic::install_hook();
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    use std::os::unix::ffi::OsStrExt;
    let args: Vec<CString> = std::env::args_os()
        .map(|a| CString::new(a.as_bytes()).expect("command-line argument contains a NUL byte"))
        .collect();
    let mut argv: Vec<*mut c_char> = args.iter().map(|a| a.as_ptr().cast_mut()).collect();
    argv.push(std::ptr::null_mut());
    let argc = c_int::try_from(args.len()).expect("too many arguments");
    std::process::exit(run(argc, argv.as_mut_ptr()));
}
