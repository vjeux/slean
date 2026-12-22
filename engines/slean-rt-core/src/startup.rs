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

/// spec 035 FR33: whether `lean_initialize` leaves the `Lean` package's modules but the core the
/// runtime calls to the program's initializer and its first use ([`defer_lean_package`]).
static LEAN_DEFERRED: AtomicBool = AtomicBool::new(false);

/// spec 035 FR33: makes `lean_initialize` initialize, of the `Lean` package, only the core the
/// runtime calls (a program's library setup, which runs first, asks it: the program's own
/// initializer runs its imports', and what initializes the rest on first use is the setup's).
pub fn defer_lean_package() {
    LEAN_DEFERRED.store(true, Ordering::SeqCst);
}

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
            // leaf modules nothing imports. spec 035 FR33: a program linked against slean's
            // `libleanshared` initializes the core the runtime calls here and its own imports from
            // its initializer, the rest of `Lean` when it first needs it.
            if LEAN_DEFERRED.load(Ordering::SeqCst) {
                initialize_minimal_core(builtin);
            } else {
                consume_io_result(initialize_Lean(builtin));
            }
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

#[cfg(windows)]
use crate::shell_args::{LONG_OPTIONS, OPT_STR};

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
            // spec 044 FR10: the error an exit ends a session's run with is no message (a process
            // prints nothing after its exit)
            if !crate::session::exited() {
                // the shell's `std::cerr`: after what the file printed (spec 010 FR15)
                crate::object::cerr(format!("{msg}\n").as_bytes());
            }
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

/// How long `initialize_impl` took in this process (the `initialization` line of `--profile`).
static INIT_TIME: slean_base::sync::OnceLock<std::time::Duration> =
    slean_base::sync::OnceLock::new();

/// spec 031 FR85: what [`init_runtime`] initializes the packages with in place of every module's
/// initializer ([`set_initializer`]).
static INITIALIZER: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// spec 031 FR85: makes [`init_runtime`] initialize the packages with `init` (which defers some
/// modules' initializers: the language server's watchdog defers Lean's frontend until it is first
/// needed) instead of running every module's initializer.
pub fn set_initializer(init: fn()) {
    let _ = INITIALIZER.set(init);
}

/// spec 010 FR33: `lean_main`'s first half, and the setup of a process running sessions (a lake
/// worker, the session server, `lake` itself, spec 044): the runtime and the packages initialized,
/// the search path read from `LEAN_PATH`, initializers' execution enabled and the thread stack
/// default read from the environment. No command line is read and no task manager starts (tasks
/// run where they are spawned until one does), and `IO.initializing` stays true: each session then
/// runs [`run_shell`]. The error is an IO error's message, when the search path cannot be read.
pub fn init_runtime() -> Result<(), String> {
    // SAFETY: a process linked with Lean's packages (this module's feature): `initialize_impl` is
    // idempotent; the Lean results are consumed.
    unsafe {
        let init_start = std::time::Instant::now();
        match INITIALIZER.get() {
            Some(init) => init(),
            None => initialize_impl(false),
        }
        let _ = INIT_TIME.set(init_start.elapsed());
        // Remark: This currently runs under `IO.initializing = true`.
        let r = lean_init_search_path();
        if !lean_io_result_is_ok(r) {
            return Err(io_error_message(r));
        }
        lean_dec(r);
        lean_dec(lean_enable_initializer_execution());
        // Default the configured thread stack size from the environment as in `lean_run_main`;
        // `--tstack` overrides it.
        crate::init::set_thread_stack_size_from_env();
        SET_UP.store(true, Ordering::SeqCst);
        Ok(())
    }
}

/// spec 044 FR8: initializes the bound session's `Lean.searchPathRef` from its own `LEAN_PATH` /
/// `LEAN_SYSROOT` overrides (after `Session::set_env` and before `run_shell`).
pub fn init_session_search_path() -> Result<(), String> {
    // SAFETY: `Lean.searchPathRef` is a global cell; calling `lean_init_search_path` while a
    // session is bound updates only that session's copy of `Lean.searchPathRef`.
    unsafe {
        let r = lean_init_search_path();
        if !lean_io_result_is_ok(r) {
            return Err(io_error_message(r));
        }
        lean_dec(r);
        Ok(())
    }
}

/// Whether [`init_runtime`] succeeded in this process.
static SET_UP: AtomicBool = AtomicBool::new(false);

/// spec 010 FR33: `lean_main`'s second half on `args` (the arguments after the program's name), in
/// a process [`init_runtime`] set up (a session's run, spec 044): the options parsed from the
/// first argument whatever the process parsed before, the end of initialization, the task
/// manager (one already running keeps running, with the shell's worker limit), and the shell run
/// on a thread with Lean's stack size (on this one with `LEAN_MAIN_USE_THREAD=0`).
/// Returns the shell's exit code, which the caller exits with (`std::process::exit`, so that the
/// process's exit handlers run as at the end of `lean`). A process not set up yet is set up first;
/// shells run one at a time (the C library's option parser is the process's).
pub fn run_shell(args: &[String]) -> i32 {
    if !SET_UP.load(Ordering::SeqCst)
        && let Err(msg) = init_runtime()
    {
        crate::object::raw_stderr(format!("error: {msg}\n").as_bytes());
        return 1;
    }
    let mut owned = Vec::with_capacity(args.len() + 1);
    for a in std::iter::once("lean").chain(args.iter().map(String::as_str)) {
        match std::ffi::CString::new(a) {
            Ok(c) => owned.push(c),
            Err(_) => {
                crate::object::raw_stderr(
                    format!("error: an argument holds a NUL byte: {a:?}\n").as_bytes(),
                );
                return 1;
            }
        }
    }
    let mut argv: Vec<*mut c_char> = owned.iter().map(|c| c.as_ptr() as *mut c_char).collect();
    argv.push(std::ptr::null_mut());
    // SAFETY: `argv` holds the NUL-terminated strings of `owned`, alive until `shell` returns;
    // the process is set up (above); `shell` parses its options under a lock of its own.
    // fits: a command line's arguments, which the system passed as a `c_int`
    unsafe { shell(owned.len() as c_int, argv.as_mut_ptr()) }
}

/// [`lean_main`] on `args` (the program's name first, as `main` receives them), for a Rust caller:
/// the runtime set up, then the shell (spec 003 FR1: slean-frontend's call, safe). An argument
/// holding a NUL byte is reported, with exit code 1.
pub fn lean_main_args(args: &[std::ffi::OsString]) -> c_int {
    let mut owned = Vec::with_capacity(args.len());
    for a in args {
        #[cfg(unix)]
        let bytes = std::os::unix::ffi::OsStrExt::as_bytes(a.as_os_str()).to_vec();
        #[cfg(not(unix))]
        let bytes = a.to_string_lossy().into_owned().into_bytes();
        match std::ffi::CString::new(bytes) {
            Ok(c) => owned.push(c),
            Err(_) => {
                crate::object::raw_stderr(
                    format!("error: an argument holds a NUL byte: {a:?}\n").as_bytes(),
                );
                return 1;
            }
        }
    }
    let mut argv: Vec<*mut c_char> = owned.iter().map(|c| c.as_ptr() as *mut c_char).collect();
    argv.push(std::ptr::null_mut());
    // SAFETY: `argv` holds the NUL-terminated strings of `owned`, alive until `lean_main`
    // returns, then a null pointer, as `main`'s arguments.
    // fits: a command line's arguments, which the system passed as a `c_int`
    unsafe { lean_main(owned.len() as c_int, argv.as_mut_ptr()) }
}

/// The `lean` executable's `main`.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_main(argc: c_int, argv: *mut *mut c_char) -> c_int {
    // SAFETY: the process's `main` arguments, which `shell` parses.
    unsafe {
        if let Err(msg) = init_runtime() {
            crate::object::raw_stderr(format!("error: {msg}\n").as_bytes());
            return 1;
        }
        shell(argc, argv)
    }
}

/// `lean_main` after `init_runtime` ([`shell_run`]), with what the run observes of the
/// workspace recorded when Lake asked (spec 031 FR105: `SLEAN_INTERNAL_OBSERVE`).
unsafe fn shell(argc: c_int, argv: *mut *mut c_char) -> c_int {
    // SAFETY: `argv` holds `argc` C strings, read before the option parser reorders them.
    let args: Vec<String> = (1..argc.max(1) as usize)
        .map(|i| {
            unsafe { core::ffi::CStr::from_ptr(*argv.add(i)) }
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    crate::observe::arm_from_env(&args);
    // SAFETY: as `shell_run` requires, passed through.
    let rc = unsafe { shell_run(argc, argv) };
    crate::observe::finish();
    rc
}

/// The options of `argv` parsed into the shell's options, the end of initialization, the task
/// manager, and the shell run on the remaining arguments.
unsafe fn shell_run(argc: c_int, argv: *mut *mut c_char) -> c_int {
    // SAFETY: `argv` holds `argc` C strings (the C library's option parser may reorder them);
    // every Lean result is consumed and the shell options' references balanced around each
    // borrowing call.
    unsafe {
        let init_time = INIT_TIME.get().copied().unwrap_or_default();
        // The C library's option parser is the process's: shells running at once (sessions, spec
        // 044 FR1) parse one at a time.
        static PARSING: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
        let parsing = PARSING.lock().unwrap_or_else(|e| e.into_inner());
        let mut shell_opts = lean_shell_options_mk(lean_box(0));
        // the language server or one of its file workers: long-lived (`init::batch_elaboration`)
        let mut server = false;
        #[cfg(unix)]
        let rest_args: (c_int, *mut *mut c_char) = {
            use crate::shell_args::Next;
            let parsed = crate::shell_args::each_option(argc, argv, |c, optarg| {
                server |= c == b'S' as c_int || c == b'W' as c_int;
                let arg = match optarg {
                    None => lean_box(0),
                    Some(s) => {
                        let some = lean_alloc_ctor(1, 1, 0);
                        lean_ctor_set(some, 0, lean_mk_string(s.as_ptr()));
                        some
                    }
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
                    return Next::Exit(rc);
                }
                lean_inc(shell_opts);
                if lean_shell_options_get_run(shell_opts) != 0 {
                    Next::Stop // stop consuming arguments after `--run`
                } else {
                    Next::Continue
                }
            });
            match parsed {
                Ok(first) => (argc - first, argv.add(first as usize)),
                Err(rc) => return rc,
            }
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
            // fits: a command line's arguments, which the system passed as a `c_int`
            win_rest_storage.1.len() as c_int,
            win_rest_storage.1.as_ptr() as *mut *mut c_char,
        );
        drop(parsing);
        crate::io::lean_io_mark_end_initialization();
        lean_inc(shell_opts);
        let script = lean_shell_options_get_run(shell_opts) != 0;
        crate::init::set_batch_elaboration(!server && !script);
        lean_inc(shell_opts);
        if lean_shell_options_get_profiler(shell_opts) != 0 {
            crate::time_task::PROFILING.with(|p| p.report_blocked.store(true, Ordering::Relaxed));
            crate::time_task::report_profiling_time("initialization", init_time.as_secs_f64());
        }
        lean_inc(shell_opts);
        // (a session keeps the process's manager, with the shell's worker limit)
        crate::task::init_or_resize_task_manager(lean_shell_options_get_num_threads(shell_opts));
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
        } else if crate::init::on_lean_stack() {
            // spec 044 FR28: a thread already on Lean's stack (one of lake's runners, running a
            // module as a session) runs the shell itself, then releases what the shell kept for
            // itself as the shell's own thread did at its end: a thread started for each module
            // paid its stack's mapping and unmapping (which interrupts every core the process runs
            // on) and an allocator heap swept, purged and abandoned at its end
            let _guard = crate::stack_overflow::StackGuard::new();
            let rc = run();
            crate::init::run_thread_finalizers();
            rc
        } else {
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
        // spec 044 FR1: a session waits for its own tasks (`Session::wait_tasks`); the process's
        // task manager serves the other sessions
        if !crate::session::bound() {
            crate::task::lean_finalize_task_manager();
        }
        lean_dec(shell_opts);
        shell_rc
    }
}
