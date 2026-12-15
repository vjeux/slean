//! The `lean` executable's startup (`lean_main`) and `lean_initialize`. Ported from Lean
//! v4.36.0's `src/util/shell.cpp` and `src/initialize/init.cpp` (Copyright Microsoft
//! Corporation, Apache 2.0).
//!
//! Lean's C++ module initializers (`initialize_util_module`, `initialize_kernel_module`,
//! `initialize_library_module`, ...) set up the C++ kernel and library, which slean implements in
//! Rust; the one thing they did that Lean code sees, registering the option
//! `interpreter.prefer_native` (`initialize_ir_interpreter`), is done here.

use crate::lean::*;
use core::ffi::{c_char, c_int};
use std::sync::atomic::{AtomicBool, Ordering};

unsafe extern "C-unwind" {
    // The generated module initializers.
    fn initialize_Init(builtin: u8) -> lean_obj_res;
    fn initialize_Std(builtin: u8) -> lean_obj_res;
    fn initialize_Lean(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_ExportAttr(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_IR_CompilerM(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_IR_EmitLLVM(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_IR_Format(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_InitAttr(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_ModPkgExt(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Compiler_NameMangling(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Data_KVMap(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Data_Options(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Declaration(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Environment(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Expr(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Level(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_LoadDynlib(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_LocalContext(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_MetavarContext(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Util_Profile(builtin: u8) -> lean_obj_res;
    fn initialize_Lean_Util_Trace(builtin: u8) -> lean_obj_res;
    // Exported Lean functions; arguments owned.
    fn lean_init_search_path() -> lean_obj_res;
    fn lean_enable_initializer_execution() -> lean_obj_res;
    fn lean_shell_options_mk(unit: lean_obj_arg) -> lean_obj_res;
    fn lean_shell_options_process(
        opts: lean_obj_arg,
        opt: u32,
        opt_arg: lean_obj_arg,
    ) -> lean_obj_res;
    fn lean_shell_options_get_run(opts: lean_obj_arg) -> u8;
    fn lean_shell_options_get_profiler(opts: lean_obj_arg) -> u8;
    fn lean_shell_options_get_num_threads(opts: lean_obj_arg) -> u32;
    fn lean_shell_main(args: lean_obj_arg, opts: lean_obj_arg) -> lean_obj_res;
    fn lean_register_option(name: lean_obj_arg, decl: lean_obj_arg) -> lean_obj_res;
    fn lean_mk_bool_data_value(b: u8) -> lean_obj_res;
    fn lean_name_mk_string(p: lean_obj_arg, s: lean_obj_arg) -> lean_obj_res;
    fn lean_io_error_to_string(err: lean_obj_arg) -> lean_obj_res;
    // glibc's `getopt_long` state
    #[cfg(unix)]
    static mut optarg: *mut c_char;
    #[cfg(unix)]
    static mut optind: c_int;
}

/// The message of the IO error result `r` (`lean_io_error_to_string`); consumes `r`.
unsafe fn io_error_message(r: lean_obj_arg) -> String {
    // SAFETY: `r` is an owned IO error result: its error takes its own reference before `r` is
    // released; the message string is valid UTF-8 bytes (with a NUL after them) until released.
    unsafe {
        let err = lean_io_result_get_error(r);
        lean_inc(err);
        lean_dec(r);
        let s = lean_io_error_to_string(err);
        let msg = String::from_utf8_lossy(std::slice::from_raw_parts(
            lean_string_cstr(s).cast::<u8>(),
            lean_string_size(s) - 1,
        ))
        .into_owned();
        lean_dec(s);
        msg
    }
}

/// `consume_io_result` where nothing catches its exception: an error ends the process the way
/// an uncaught C++ exception does.
unsafe fn consume_io_result(r: lean_obj_arg) {
    // SAFETY: `r` is an owned IO result, released here or by `io_error_message`.
    unsafe {
        if lean_io_result_is_ok(r) {
            lean_dec(r);
            return;
        }
        let msg = io_error_message(r);
        crate::object::raw_stderr(
            format!(
                "terminate called after throwing an instance of 'lean::exception'\n  what():  {msg}\n"
            )
            .as_bytes(),
        );
        libc::abort()
    }
}

/// `initialize_minimal_core`: the modules defining the Lean functions Lean's C++ called.
unsafe fn initialize_minimal_core(builtin: u8) {
    // SAFETY: the compiled module initializers, called once (under `initialize_impl`'s flag) in
    // the order Lean's C++ `initialize_minimal_core` calls them; each result is consumed.
    unsafe {
        consume_io_result(initialize_Lean_Compiler_ExportAttr(builtin));
        consume_io_result(initialize_Lean_Compiler_IR_CompilerM(builtin));
        consume_io_result(initialize_Lean_Compiler_IR_EmitLLVM(builtin));
        consume_io_result(initialize_Lean_Compiler_IR_Format(builtin));
        consume_io_result(initialize_Lean_Compiler_InitAttr(builtin));
        consume_io_result(initialize_Lean_Compiler_ModPkgExt(builtin));
        consume_io_result(initialize_Lean_Compiler_NameMangling(builtin));
        consume_io_result(initialize_Lean_Data_KVMap(builtin));
        consume_io_result(initialize_Lean_Data_Options(builtin));
        consume_io_result(initialize_Lean_Declaration(builtin));
        consume_io_result(initialize_Lean_Environment(builtin));
        consume_io_result(initialize_Lean_Expr(builtin));
        consume_io_result(initialize_Lean_Level(builtin));
        consume_io_result(initialize_Lean_LoadDynlib(builtin));
        consume_io_result(initialize_Lean_LocalContext(builtin));
        consume_io_result(initialize_Lean_MetavarContext(builtin));
        consume_io_result(initialize_Lean_Util_Profile(builtin));
        consume_io_result(initialize_Lean_Util_Trace(builtin));
    }
}

/// `register_bool_option(interpreter.prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE, ...)`
/// of `initialize_ir_interpreter` (`src/library/ir_interpreter.cpp`), through `register_option`
/// (`src/util/option_declarations.cpp`).
unsafe fn register_interpreter_prefer_native() {
    // SAFETY: fresh strings, name and `OptionDecl` (five object fields, all set), the name kept
    // alive as persistent; `lean_register_option` takes both owned.
    unsafe {
        let s = |t: &str| lean_mk_string_from_bytes(t.as_ptr().cast(), t.len());
        let n = lean_name_mk_string(
            lean_name_mk_string(lean_box(0), s("interpreter")),
            s("prefer_native"),
        );
        lean_mark_persistent(n);
        // `OptionDecl`: name, declName (anonymous), defValue, descr, deprecation? (none)
        let decl = lean_alloc_ctor(0, 5, 0);
        lean_inc(n);
        lean_ctor_set(decl, 0, n);
        lean_ctor_set(decl, 1, lean_box(0));
        lean_ctor_set(decl, 2, lean_mk_bool_data_value(1));
        lean_ctor_set(
            decl,
            3,
            s("(interpreter) whether to use precompiled code where available"),
        );
        lean_ctor_set(decl, 4, lean_box(0));
        lean_inc(n);
        consume_io_result(lean_register_option(n, decl));
    }
}

static INITIALIZED: AtomicBool = AtomicBool::new(false);

/// `initialize_impl`
unsafe fn initialize_impl(minimal: bool) {
    if INITIALIZED.swap(true, Ordering::SeqCst) {
        return;
    }
    // SAFETY: runs once (the flag above): the runtime module first, then the compiled package
    // initializers in Lean's order, each result consumed; the library setup and an executable's
    // shim initializer, found by their NUL-terminated names, have the types written (spec 035
    // FR10).
    unsafe {
        // spec 035 FR10: in a program linked against slean's libleanshared, the setup slean's
        // `main` does (module lookups of a store-held core, the interpreter for `init!` constants),
        // exported by the library as `slean_library_setup` (absent from every other process).
        let setup = crate::os::lookup_process_symbol(c"slean_library_setup");
        if !setup.is_null() {
            std::mem::transmute::<*mut core::ffi::c_void, extern "C" fn()>(setup)();
        }
        crate::init::lean_initialize_runtime_module();
        let builtin = 1;
        // The core libs are initialized explicitly because they are referenced other than via
        // `import`: C++ called exported Lean functions, and native code of the current module may
        // be called from a previous stage when `prefer_native` is set.
        consume_io_result(initialize_Init(builtin));
        consume_io_result(initialize_Std(builtin));
        if minimal {
            initialize_minimal_core(builtin);
        } else {
            // Initializing `Lean` registers the builtin elaborators and attributes, which live in
            // leaf modules nothing imports.
            consume_io_result(initialize_Lean(builtin));
            // spec 035 FR10: in a program linked against slean's libleanshared, the shims of the
            // Lean functions the library's Rust ports never define, compiled from IR: the stock
            // toolchain's bundled programs' (linked into the library, exported as
            // `slean_bundled_shim_initialize`) and the program's own (slean-ir's `exe_link`, beside
            // it, `slean_exe_shim_initialize`), initialized once Lean is (absent from every other
            // process).
            for name in [
                c"slean_bundled_shim_initialize",
                c"slean_exe_shim_initialize",
            ] {
                let shim = crate::os::lookup_process_symbol(name);
                if !shim.is_null() {
                    let init = std::mem::transmute::<
                        *mut core::ffi::c_void,
                        unsafe extern "C" fn(u8) -> lean_obj_res,
                    >(shim);
                    consume_io_result(init(builtin));
                }
            }
        }
        register_interpreter_prefer_native();
    }
}

/// Initializes the Lean runtime and the `Lean` package. Idempotent: the generated initializer
/// of every module using `Lean` calls it.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_initialize() {
    // SAFETY: `initialize_impl` is idempotent and has no other precondition.
    unsafe { initialize_impl(false) }
}

/// Like `lean_initialize`, but of the `Lean` package initializes only the modules the C++ code
/// called into.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_initialize_minimal() {
    // SAFETY: as `lean_initialize`.
    unsafe { initialize_impl(true) }
}

/// The `lean` executable's options (`g_long_options`, with `LEAN_MULTI_THREAD` and without
/// `LEAN_DEBUG`, as Lean's release builds).
const LONG_OPTIONS: &[(&core::ffi::CStr, c_int, u8)] = {
    const NO: c_int = 0;
    const REQ: c_int = 1;
    const OPT: c_int = 2;
    &[
        (c"version", NO, b'v'),
        (c"help", NO, b'h'),
        (c"githash", NO, b'g'),
        (c"short-version", NO, b'V'),
        (c"run", NO, b'r'),
        (c"o", OPT, b'o'),
        (c"i", OPT, b'i'),
        (c"stdin", NO, b'I'),
        (c"root", REQ, b'R'),
        (c"memory", REQ, b'M'),
        (c"trust", REQ, b't'),
        (c"profile", NO, b'P'),
        (c"stats", NO, b'a'),
        (c"quiet", NO, b'q'),
        (c"deps", NO, b'd'),
        (c"src-deps", NO, b'O'),
        (c"deps-json", NO, b'N'),
        (c"timeout", OPT, b'T'),
        (c"c", OPT, b'c'),
        (c"bc", OPT, b'b'),
        (c"features", NO, b'f'),
        (c"exitOnPanic", NO, b'e'),
        (c"threads", REQ, b'j'),
        (c"tstack", REQ, b's'),
        (c"server", NO, b'S'),
        (c"worker", NO, b'W'),
        (c"plugin", REQ, b'p'),
        (c"load-dynlib", REQ, b'l'),
        (c"setup", REQ, b'u'),
        (c"error", REQ, b'E'),
        (c"json", NO, b'J'),
        (c"print-prefix", NO, b'x'),
        (c"print-libdir", NO, b'L'),
        (c"incr-save", REQ, b'Y'),
        (c"incr-load", REQ, b'Z'),
        (c"incr-header-save", REQ, b'H'),
    ]
};
/// `g_opt_str` (with `LEAN_MULTI_THREAD`).
const OPT_STR: &core::ffi::CStr = c"PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:s:012";

struct SendPtr<T>(T);
// SAFETY: carries `lean_main`'s argv pointers and its shell options to the one thread that runs
// the shell, while `lean_main` only waits for that thread.
unsafe impl<T> Send for SendPtr<T> {}
impl<T> SendPtr<T> {
    fn into_inner(self) -> T {
        self.0
    }
}

/// `run_shell_main`: `lean_shell_main` on the remaining arguments; an IO error is printed and
/// gives exit code 1.
unsafe fn run_shell_main(argc: c_int, argv: *mut *mut c_char, shell_opts: lean_obj_arg) -> c_int {
    // SAFETY: `argv` holds `argc` C strings (the process's arguments left by getopt); the list
    // cells are fresh and fully set; `shell_opts` passes on owned; the result is consumed.
    unsafe {
        let mut args = lean_box(0);
        for i in (0..argc.max(0) as usize).rev() {
            let cons = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cons, 0, lean_mk_string(*argv.add(i)));
            lean_ctor_set(cons, 1, args);
            args = cons;
        }
        let r = lean_shell_main(args, shell_opts);
        if lean_io_result_is_ok(r) {
            let rc = lean_unbox(lean_io_result_get_value(r)) as u32 as c_int;
            lean_dec(r);
            rc
        } else {
            let msg = io_error_message(r);
            crate::object::raw_stderr(format!("{msg}\n").as_bytes());
            1
        }
    }
}

/// Pure-Rust `getopt_long` parser for Windows (where `libc` provides no `getopt_long`): walks
/// `args[1..]` matching `LONG_OPTIONS` and `OPT_STR`, permuting non-option positional arguments to
/// the end as GNU `getopt_long` does, and returns `(opt, optarg)` pairs until `--` or `--run`.
#[cfg(windows)]
struct WinGetopt {
    args: Vec<String>,
    idx: usize,
    short_pos: usize,
    positional: Vec<String>,
}

#[cfg(windows)]
impl WinGetopt {
    fn new(args: Vec<String>) -> Self {
        Self {
            args,
            idx: 1,
            short_pos: 0,
            positional: Vec::new(),
        }
    }

    fn short_spec(ch: u8) -> Option<c_int> {
        let bytes = OPT_STR.to_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == ch {
                let colons = bytes[i + 1..].iter().take_while(|&&b| b == b':').count();
                return Some(colons.min(2) as c_int);
            }
            i += 1;
        }
        None
    }

    fn next_opt(&mut self) -> Option<(c_int, Option<String>)> {
        loop {
            if self.idx >= self.args.len() {
                return None;
            }
            if self.short_pos > 0 {
                let tok = self.args[self.idx].as_bytes();
                if self.short_pos >= tok.len() {
                    self.idx += 1;
                    self.short_pos = 0;
                    continue;
                }
                let ch = tok[self.short_pos];
                self.short_pos += 1;
                let Some(has_arg) = Self::short_spec(ch) else {
                    return Some((b'?' as c_int, None));
                };
                if has_arg == 0 {
                    return Some((ch as c_int, None));
                }
                if self.short_pos < tok.len() {
                    let arg = self.args[self.idx][self.short_pos..].to_string();
                    self.idx += 1;
                    self.short_pos = 0;
                    return Some((ch as c_int, Some(arg)));
                }
                self.idx += 1;
                self.short_pos = 0;
                if has_arg == 1 {
                    if self.idx < self.args.len() {
                        let arg = self.args[self.idx].clone();
                        self.idx += 1;
                        return Some((ch as c_int, Some(arg)));
                    }
                    return Some((b'?' as c_int, None));
                }
                return Some((ch as c_int, None));
            }
            let tok = &self.args[self.idx];
            if tok == "--" {
                self.idx += 1;
                self.positional
                    .extend(self.args[self.idx..].iter().cloned());
                self.idx = self.args.len();
                return None;
            }
            if let Some(long) = tok.strip_prefix("--") {
                let (name, eq_val) = match long.split_once('=') {
                    Some((n, v)) => (n, Some(v.to_string())),
                    None => (long, None),
                };
                self.idx += 1;
                let found = LONG_OPTIONS
                    .iter()
                    .find(|(n, _, _)| n.to_str().ok() == Some(name));
                let Some(&(_, has_arg, val)) = found else {
                    return Some((b'?' as c_int, None));
                };
                return match (has_arg, eq_val) {
                    (0, None) => Some((val as c_int, None)),
                    (0, Some(_)) => Some((b'?' as c_int, None)),
                    (1, Some(v)) => Some((val as c_int, Some(v))),
                    (1, None) => {
                        if self.idx < self.args.len() {
                            let v = self.args[self.idx].clone();
                            self.idx += 1;
                            Some((val as c_int, Some(v)))
                        } else {
                            Some((b'?' as c_int, None))
                        }
                    }
                    (_, v) => Some((val as c_int, v)),
                };
            }
            if tok.starts_with('-') && tok.len() > 1 {
                self.short_pos = 1;
                continue;
            }
            self.positional.push(tok.clone());
            self.idx += 1;
        }
    }

    fn remaining(mut self) -> Vec<String> {
        if self.idx < self.args.len() {
            self.positional
                .extend(self.args[self.idx..].iter().cloned());
        }
        self.positional
    }
}

/// The `lean` executable's `main`.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_main(argc: c_int, argv: *mut *mut c_char) -> c_int {
    // SAFETY: the process's `main` arguments: `getopt_long` walks `argv` (and sets `optarg` and
    // `optind`, read right after each call on this thread); every Lean result is consumed and the
    // shell options' references balanced around each borrowing call.
    unsafe {
        let init_start = std::time::Instant::now();
        initialize_impl(false);
        let init_time = init_start.elapsed();
        // Remark: This currently runs under `IO.initializing = true`.
        let r = lean_init_search_path();
        if !lean_io_result_is_ok(r) {
            let msg = io_error_message(r);
            crate::object::raw_stderr(format!("error: {msg}\n").as_bytes());
            return 1;
        }
        lean_dec(r);
        lean_dec(lean_enable_initializer_execution());
        // Default the configured thread stack size from the environment as in `lean_run_main`;
        // `--tstack` below overrides it.
        crate::init::set_thread_stack_size_from_env();
        let mut shell_opts = lean_shell_options_mk(lean_box(0));
        // the language server or one of its file workers: long-lived (`init::batch_elaboration`)
        let mut server = false;
        #[cfg(unix)]
        let rest_args: (c_int, *mut *mut c_char) = {
            let options: Vec<libc::option> = LONG_OPTIONS
                .iter()
                .map(|(name, has_arg, val)| libc::option {
                    name: name.as_ptr(),
                    has_arg: *has_arg,
                    flag: std::ptr::null_mut(),
                    val: *val as c_int,
                })
                .chain(std::iter::once(libc::option {
                    name: std::ptr::null(),
                    has_arg: 0,
                    flag: std::ptr::null_mut(),
                    val: 0,
                }))
                .collect();
            loop {
                let c = libc::getopt_long(
                    argc,
                    argv,
                    OPT_STR.as_ptr(),
                    options.as_ptr(),
                    std::ptr::null_mut(),
                );
                if c == -1 {
                    break; // end of command line
                }
                server |= c == b'S' as c_int || c == b'W' as c_int;
                let arg = if optarg.is_null() {
                    lean_box(0)
                } else {
                    let some = lean_alloc_ctor(1, 1, 0);
                    lean_ctor_set(some, 0, lean_mk_string(optarg));
                    some
                };
                let r = lean_shell_options_process(shell_opts, c as u32, arg);
                if lean_io_result_is_ok(r) {
                    shell_opts = lean_io_result_get_value(r);
                    lean_inc(shell_opts);
                    lean_dec(r);
                } else {
                    // option processing triggered an early exit
                    let rc = lean_unbox(lean_io_result_get_error(r)) as u32 as c_int;
                    lean_dec(r);
                    return rc;
                }
                lean_inc(shell_opts);
                if lean_shell_options_get_run(shell_opts) != 0 {
                    break; // stop consuming arguments after `--run`
                }
            }
            (argc - optind, argv.add(optind as usize))
        };
        #[cfg(windows)]
        let win_rest_storage: (Vec<std::ffi::CString>, Vec<*mut c_char>) = {
            let mut raw_args = Vec::with_capacity(argc.max(0) as usize);
            for i in 0..argc.max(0) as usize {
                raw_args.push(
                    core::ffi::CStr::from_ptr(*argv.add(i))
                        .to_string_lossy()
                        .into_owned(),
                );
            }
            let mut parser = WinGetopt::new(raw_args);
            while let Some((c, opt_val)) = parser.next_opt() {
                server |= c == b'S' as c_int || c == b'W' as c_int;
                let arg = match opt_val {
                    None => lean_box(0),
                    Some(v) => {
                        let some = lean_alloc_ctor(1, 1, 0);
                        lean_ctor_set(some, 0, crate::string::mk_string(&v));
                        some
                    }
                };
                let r = lean_shell_options_process(shell_opts, c as u32, arg);
                if lean_io_result_is_ok(r) {
                    shell_opts = lean_io_result_get_value(r);
                    lean_inc(shell_opts);
                    lean_dec(r);
                } else {
                    let rc = lean_unbox(lean_io_result_get_error(r)) as u32 as c_int;
                    lean_dec(r);
                    return rc;
                }
                lean_inc(shell_opts);
                if lean_shell_options_get_run(shell_opts) != 0 {
                    break;
                }
            }
            let cstrings: Vec<std::ffi::CString> = parser
                .remaining()
                .into_iter()
                .map(|s| std::ffi::CString::new(s).unwrap_or_default())
                .collect();
            let ptrs: Vec<*mut c_char> =
                cstrings.iter().map(|s| s.as_ptr() as *mut c_char).collect();
            (cstrings, ptrs)
        };
        #[cfg(windows)]
        let rest_args: (c_int, *mut *mut c_char) = (
            win_rest_storage.1.len() as c_int,
            win_rest_storage.1.as_ptr() as *mut *mut c_char,
        );
        crate::io::lean_io_mark_end_initialization();
        lean_inc(shell_opts);
        let script = lean_shell_options_get_run(shell_opts) != 0;
        crate::init::set_batch_elaboration(!server && !script);
        lean_inc(shell_opts);
        if lean_shell_options_get_profiler(shell_opts) != 0 {
            crate::time_task::REPORT_TASK_GET_BLOCKED.store(true, Ordering::Relaxed);
            crate::time_task::report_profiling_time("initialization", init_time.as_secs_f64());
        }
        lean_inc(shell_opts);
        crate::task::lean_init_task_manager_using(lean_shell_options_get_num_threads(shell_opts));
        let rest = rest_args;
        // Do not rely on OS thread stack size, as for Lean executables
        let job = SendPtr((rest, shell_opts));
        let run = move || {
            let ((argc, argv), opts) = job.into_inner();
            lean_inc(opts);
            run_shell_main(argc, argv, opts)
        };
        let shell_rc = if std::env::var("LEAN_MAIN_USE_THREAD").as_deref() == Ok("0") {
            run()
        } else {
            crate::init::set_waiting_main_thread(true);
            let h = crate::init::spawn_lean_thread(None, move || {
                let _guard = crate::stack_overflow::StackGuard::new();
                run()
            })
            .expect("failed to create thread");
            match h.join() {
                Ok(rc) => rc,
                Err(e) => std::panic::resume_unwind(e),
            }
        };
        #[cfg(windows)]
        drop(win_rest_storage);
        crate::task::lean_finalize_task_manager();
        lean_dec(shell_opts);
        shell_rc
    }
}
