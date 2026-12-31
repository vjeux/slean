//! The C `main` that Lean's compiler generates for a program's main module, for toolchain
//! binaries whose `main` is Rust (`leanir`, `leanexport`, later `lean` and `lake`):
//! [`run_lean_main`] does what the generated `main` does, line for line. It sets up the
//! arguments, initializes the program's modules, marks the end of initialization, starts the
//! task manager, and runs `main` on Lean's main thread with the argument list. Then it stops the
//! task manager and turns the `IO UInt32` result into the exit code (an error is shown and gives
//! 1).

use crate::obj::{Obj, Value};
use slean_base::sync::OnceLock;
use slean_rt::lean::lean_object;
use std::ffi::{CString, c_char, c_int};

unsafe extern "C-unwind" {
    fn lean_setup_args(argc: c_int, argv: *mut *mut c_char) -> *mut *mut c_char;
    fn lean_io_mark_end_initialization();
    fn lean_init_task_manager();
    fn lean_init_task_manager_using(num_workers: u32);
    fn lean_finalize_task_manager();
    fn lean_run_main(
        main: unsafe extern "C-unwind" fn(c_int, *mut *mut c_char) -> *mut lean_object,
        argc: c_int,
        argv: *mut *mut c_char,
    ) -> *mut lean_object;
    fn lean_io_result_show_error(r: *mut lean_object);
    #[link_name = "lean_initialize"]
    fn lean_initialize_c();
    fn lean_initialize_minimal();
}

/// `lean_initialize()`: the runtime and the `Init`, `Std` and `Lean` packages, which the module
/// initializer of a program's main module (`runtime_initialize_<Main>`) runs first. With
/// `minimal`, `lean_initialize_minimal()`: of `Lean`, only the modules the runtime calls into, the
/// rest left to the program's own imports (Lean's `leanir` gets it through `init_minimal_shim.c`).
/// Initialization is idempotent, so whichever runs first decides.
pub fn lean_initialize(minimal: bool) {
    // SAFETY: run before the modules' initializers, as the generated initializer does.
    unsafe {
        if minimal {
            lean_initialize_minimal()
        } else {
            lean_initialize_c()
        }
    }
}

/// The program's `main : List String → IO UInt32`, for [`run_main`] (one per process).
static MAIN: OnceLock<fn(Obj) -> Result<Obj, Obj>> = OnceLock::new();

/// The generated `_lean_main` wrapper: the arguments after the program name as a `List String`,
/// then `main` on them, as an `IO` result.
unsafe extern "C-unwind" fn run_main(argc: c_int, argv: *mut *mut c_char) -> *mut lean_object {
    let mut args: Vec<String> = Vec::new();
    for i in 1..usize::try_from(argc).unwrap_or(0) {
        // SAFETY: `argv` holds `argc` NUL-terminated strings (`lean_run_main` passes ours on).
        let s = unsafe { std::ffi::CStr::from_ptr(*argv.add(i)) };
        args.push(s.to_string_lossy().into_owned());
    }
    let list = args.into_iter().rev().fold(Obj::boxed(0), |tail, a| {
        Obj::new_ctor(1, [crate::LString::new(&a).into_obj(), tail], 0).finish()
    });
    let main = MAIN
        .get()
        .expect("run_lean_main sets the main function first");
    crate::ffi::into_raw(crate::closure::est_out(main(list)))
}

/// spec 002 FR30: a program's main module initializer, in Rust: its imports' initializers in order
/// (`builtin` passed on), as the generated `initialize_<Main>` runs them, stopping at the first
/// `IO` error, which it returns; the `IO` unit otherwise. A Rust driver whose `main` is Rust has
/// nothing of its own to initialize, so this is all of it (its compiled C or `.ir` is not linked).
pub fn initialize_imports(builtin: u8, imports: &[fn(u8) -> Obj]) -> Obj {
    for init in imports {
        if let Err(e) = crate::closure::decode_est_out(init(builtin)) {
            return crate::closure::est_out(Err(e));
        }
    }
    crate::closure::est_out(Ok(Obj::boxed(0)))
}

/// `main` of a Lean program whose main module is Rust: `init` initializes the modules the program
/// imports (`builtin` = 1, as the generated `main` passes) and returns their `IO` result; `main`
/// gets the arguments (a `List String`) and returns the exit code (a boxed `UInt32`) or the
/// `IO.Error`. Returns the process's exit code.
pub fn run_lean_main(init: impl FnOnce(u8) -> Obj, main: fn(Obj) -> Result<Obj, Obj>) -> i32 {
    let cargs: Vec<CString> = std::env::args_os()
        .map(|a| {
            #[cfg(unix)]
            {
                use std::os::unix::ffi::OsStrExt;
                CString::new(a.as_bytes()).expect("command-line argument contains a NUL byte")
            }
            #[cfg(not(unix))]
            {
                CString::new(a.to_string_lossy().as_bytes())
                    .expect("command-line argument contains a NUL byte")
            }
        })
        .collect();
    run_lean_main_with_args(cargs, None, init, main)
}

/// `main`'s `argv` for the arguments `args`, a null pointer last: its strings lie one after the other, as
/// the system lays them out, for the rest of the process. `lean_setup_args` takes the memory from the first
/// one's start to the last one's end for the process's title, which `setProcessTitle` writes over
/// (`Std.Internal.UV.System`, spec 044 FR8): of strings each allocated on its own, that was whatever lay
/// between them.
fn command_line(args: &[CString]) -> Vec<*mut c_char> {
    let mut strings: Vec<u8> = Vec::new();
    let starts: Vec<usize> = args
        .iter()
        .map(|a| {
            let start = strings.len();
            strings.extend_from_slice(a.as_bytes_with_nul());
            start
        })
        .collect();
    let strings = strings.leak();
    let mut argv: Vec<*mut c_char> = starts
        .into_iter()
        .map(|i| strings[i..].as_mut_ptr().cast())
        .collect();
    argv.push(std::ptr::null_mut());
    argv
}

/// [`run_lean_main`] over the given command line (the program name first), for a driver that
/// rewrote its own (`lake`, whose native path can hand over different arguments). With `threads`, if it was told a number, for its tasks.
pub fn run_lean_main_with_args(
    cargs: Vec<CString>,
    threads: Option<u32>,
    init: impl FnOnce(u8) -> Obj,
    main: fn(Obj) -> Result<Obj, Obj>,
) -> i32 {
    let argc = c_int::try_from(cargs.len()).expect("too many arguments");
    let mut argv = command_line(&cargs);
    // SAFETY: `argv` holds `argc` NUL-terminated strings, one after the other, and a null pointer,
    // alive for the whole run, as `main`'s arguments would be.
    let argv = unsafe { lean_setup_args(argc, argv.as_mut_ptr()) };
    let res = init(1);
    // SAFETY: initialization has run, as the generated `main` marks its end next.
    unsafe { lean_io_mark_end_initialization() };
    let res = match crate::closure::decode_est_out(res) {
        Ok(_) => {
            let _ = MAIN.set(main);
            // SAFETY: the runtime is initialized; `run_main` matches `lean_run_main`'s callback
            // and `argv` is what `lean_setup_args` returned.
            unsafe {
                match threads {
                    Some(n) => lean_init_task_manager_using(n),
                    None => lean_init_task_manager(),
                }
                crate::ffi::from_raw::<Obj>(lean_run_main(run_main, argc, argv))
            }
        }
        Err(e) => crate::closure::est_out(Err(e)),
    };
    // spec 044 FR53: the process ends with this function's caller
    slean_rt::ending::work_is_done();
    // SAFETY: the task manager was started (or never started, which finalizing allows).
    unsafe { lean_finalize_task_manager() };
    match crate::closure::decode_est_out(res) {
        Ok(v) => v.unbox().map_or(0, |c| c as i32),
        Err(e) => {
            let r = crate::closure::est_out(Err(e));
            let p = crate::ffi::into_raw(r);
            // SAFETY: `p` is an owned `IO` error result: shown (borrowed), then released.
            unsafe {
                lean_io_result_show_error(p);
                drop(crate::ffi::from_raw::<Obj>(p));
            }
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR8: the arguments a `main` in Rust gets lie one after the other, as a C `main`'s: what is
    /// between the first one's start and the last one's end, which a process's title is written over, is
    /// theirs alone (`lake` gave each argument's own allocation, and a title of any length wrote over
    /// what lay between).
    #[test]
    fn a_command_line_is_one_piece_of_memory() {
        let args = ["lake", "", "script", "run"].map(|a| CString::new(a).unwrap());
        let argv = command_line(&args);
        assert_eq!(argv.len(), args.len() + 1);
        assert!(argv[args.len()].is_null());
        let mut next = argv[0];
        for (a, &p) in args.iter().zip(&argv) {
            assert_eq!(p, next);
            // SAFETY: a NUL-terminated string of the leaked buffer; the next one begins past its NUL.
            unsafe {
                assert_eq!(std::ffi::CStr::from_ptr(p), a.as_c_str());
                next = p.add(a.as_bytes_with_nul().len());
            }
        }
    }
}
