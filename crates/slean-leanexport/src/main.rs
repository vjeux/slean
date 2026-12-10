//! slean's `leanexport`: lean4 `src/LeanExport.lean`'s executable, its driver (`main`) ported to
//! Rust (`slean_leanexport::driver`) and run by this Rust `main`, which initializes the Lean
//! modules and runtime as Lean's generated C `main` does (`initialize_LeanExport`, end of
//! initialization, the task manager, `lean_run_main`'s thread with Lean's stack size). The
//! compiled C of the `LeanExport` module (`cargo xtask slean` renames its C `main`
//! `slean_leanexport_main`) supplies the module initializer only.

use slean_frontend as _;

#[cfg(feature = "slean-runtime")]
#[global_allocator]
static GLOBAL: slean_rt::alloc::RustAlloc = slean_rt::alloc::RustAlloc;

#[cfg(feature = "coverage")]
use slean_coverage as _;

#[cfg(slean_leanexport_linked)]
mod linked {
    use lean_types::prelude::*;
    use slean_rt::lean::lean_object;
    use std::ffi::{CStr, CString, c_char, c_int};

    unsafe extern "C-unwind" {
        fn lean_setup_args(argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char;
        fn initialize_LeanExport(builtin: u8) -> *mut lean_object;
        fn lean_io_mark_end_initialization();
        fn lean_init_task_manager();
        fn lean_finalize_task_manager();
        fn lean_run_main(
            main_fn: unsafe extern "C-unwind" fn(c_int, *mut *mut c_char) -> *mut lean_object,
            argc: c_int,
            argv: *mut *mut c_char,
        ) -> *mut lean_object;
        fn lean_io_result_show_error(r: *mut lean_object);
    }

    /// `run_main`: the arguments after the program name as a `List String`, then `main`'s `IO`
    /// result, as the generated C passes them to `_lean_main`.
    unsafe extern "C-unwind" fn run_main(argc: c_int, argv: *mut *mut c_char) -> *mut lean_object {
        let args: Vec<lean_obj::LString> = (1..argc.max(1) as usize)
            .map(|i| {
                // SAFETY: `argv` holds `argc` NUL-terminated strings (lean_run_main passes `main`'s).
                let s = unsafe { CStr::from_ptr(*argv.add(i)) };
                lean_obj::LString::new(&s.to_string_lossy())
            })
            .collect();
        let list = args
            .into_iter()
            .rev()
            .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l));
        let r = slean_leanexport::driver::main(list).map_err(lean_obj::Value::into_obj);
        lean_obj::ffi::into_raw(lean_obj::closure::est_out(r))
    }

    pub fn run() -> i32 {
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
        use std::os::unix::ffi::OsStrExt;
        let args: Vec<CString> = std::env::args_os()
            .map(|a| CString::new(a.as_bytes()).expect("command-line argument contains a NUL byte"))
            .collect();
        let mut argv: Vec<*mut c_char> = args.iter().map(|a| a.as_ptr().cast_mut()).collect();
        argv.push(std::ptr::null_mut());
        let argc = c_int::try_from(args.len()).expect("too many arguments");
        // SAFETY: the calls are those of Lean's generated C `main`, in its order: `argv` holds
        // `argc` NUL-terminated strings and a final null pointer, alive until `run` returns; each
        // `IO` result is an owned object, taken back with `from_raw` exactly once.
        unsafe {
            let argv = lean_setup_args(argc, argv.as_mut_ptr());
            let init: lean_obj::Obj = lean_obj::ffi::from_raw(initialize_LeanExport(1));
            lean_io_mark_end_initialization();
            let res = match lean_obj::closure::decode_est_out(init) {
                Ok(_) => {
                    lean_init_task_manager();
                    lean_obj::ffi::from_raw(lean_run_main(run_main, argc, argv))
                }
                Err(e) => lean_obj::closure::est_out(Err(e)),
            };
            lean_finalize_task_manager();
            match lean_obj::closure::decode_est_out(res) {
                Ok(_) => 0,
                Err(e) => {
                    let r = lean_obj::closure::est_out(Err(e));
                    lean_io_result_show_error(lean_obj::ffi::as_raw(&r));
                    1
                }
            }
        }
    }
}

#[cfg(slean_leanexport_linked)]
use linked::run;

#[cfg(not(slean_leanexport_linked))]
fn run() -> i32 {
    eprintln!("leanexport: built without LeanExport (build it with `cargo xtask slean`)");
    1
}

fn main() {
    slean_panic::install_hook();
    slean_leanobj::port::set_constant_evaluator(slean_ir::interp::eval_constant_for_init);
    std::process::exit(run());
}
