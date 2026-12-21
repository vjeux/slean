//! Port of Lean v4.37.0's `src/Lean/Shell.lean` (Copyright Lean FRO LLC, Apache 2.0): the Lean
//! companion of the C++ shell (`src/util/shell.cpp`): the shell's options, their processing from
//! the command line (`lean_shell_options_process`) and `lean`'s main (`lean_shell_main`).
//!
//! The `@[extern]` declarations are the C++ runtime's (lean-types' `externs::lean::shell`); the option
//! registrations (`maxMemory`, `timeout`, `verbose`) are startup code, and the module's computed
//! constants (`shortVersionString`, `versionHeader`, `featuresString`, `defaultTrustLevel`,
//! `defaultNumThreads`) are Rust globals at the end of this file.

use crate::data::data::options as opts_api;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::core_m::ColdApi as _;
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::data::kv_map::{DataValue, DataValueApi};
use lean_types::lean::data::options::{OptionApi, Options};
use lean_types::lean::shell::{ShellComponent, ShellOptions, ShellOptionsApi};
use lean_types::prelude::*;

type IoResult<T> = Result<T, IoError>;
type LOption<T> = lean_types::Option<T>;

fn unit() -> Obj {
    Obj::boxed(0)
}
fn none<T: Value>() -> LOption<T> {
    LOption::from_option(None)
}
fn some<T: Value>(v: T) -> LOption<T> {
    LOption::from_option(Some(v))
}
fn user_error(msg: &str) -> IoError {
    slean_init::system::init::system::io_error::user_error(LString::new(msg))
}
fn file_path(s: LString) -> FilePath {
    FilePath::mk(s)
}
/// `instToStringString` (the identity), for `IO.eprint`/`IO.eprintln`/`IO.println` of a string.
fn to_string_string() -> lean_types::init::data::to_string::basic::ToString<LString> {
    Value::from_obj(Closure::from_fn(1, |mut a| a.remove(0)).into_obj())
}
fn println(s: LString) -> IoResult<Obj> {
    slean_init::system::init::system::io::println(
        ::lean_obj::retype(to_string_string()),
        s.into_obj(),
    )
    .map(|()| Obj::boxed(0))
}
fn eprintln(s: LString) -> IoResult<Obj> {
    slean_init::system::init::system::io::eprintln(
        ::lean_obj::retype(to_string_string()),
        s.into_obj(),
    )
    .map(|()| Obj::boxed(0))
}
fn eprint(s: LString) -> IoResult<Obj> {
    slean_init::system::init::system::io::eprint(
        ::lean_obj::retype(to_string_string()),
        s.into_obj(),
    )
    .map(|()| Obj::boxed(0))
}

// ----- the shell's defaults -----

/// `defaultTrustLevel`: `Internal.getBelieverTrustLevel () + 1`.
fn default_trust_level() -> u32 {
    sh::get_believer_trust_level(unit()).wrapping_add(1)
}

/// `defaultNumThreads`: the hardware's concurrency if Lean is multithreaded, else `0`.
fn default_num_threads() -> u32 {
    if sh::is_multi_thread(unit()) {
        lean_types::externs::init::system::platform::get_hardware_concurrency(unit())
    } else {
        0
    }
}

/// `mkShellOptions ()` (`lean_shell_options_mk`): the default options.
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.mkShellOptions",
    symbol = "lean_shell_options_mk",
    red_arg(void),
    red_arg_boxed
)]
pub fn mk_shell_options(_u: Obj) -> ShellOptions {
    ShellOptions::mk(
        opts_api::empty(),
        LArray::new(),
        ShellComponent::Frontend,
        false,
        false,
        false,
        false,
        false,
        false,
        opts_api::empty(),
        default_trust_level(),
        default_num_threads(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        false,
        LArray::new(),
        false,
        false,
        none(),
        none(),
        none(),
    )
}

/// `opts.getRun` (`lean_shell_options_get_run`).
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.ShellOptions.getRun",
    symbol = "lean_shell_options_get_run",
    boxed
)]
pub fn get_run(opts: ShellOptions) -> bool {
    opts.run()
}

/// `profiler.get opts.leanOpts` (`lean_shell_options_get_profiler`).
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.ShellOptions.getProfiler",
    symbol = "lean_shell_options_get_profiler",
    boxed
)]
pub fn get_profiler(opts: ShellOptions) -> bool {
    let p = crate::lean_globals::lean::util::profile::PROFILER.get();
    opts_api::get_bool(opts.lean_opts(), p.name(), p.def_value().get())
}

/// `opts.numThreads` (`lean_shell_options_get_num_threads`).
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.ShellOptions.getNumThreads",
    symbol = "lean_shell_options_get_num_threads",
    boxed
)]
pub fn get_num_threads(opts: ShellOptions) -> u32 {
    opts.num_threads()
}

// ----- the options' arguments -----

/// `checkOptArg optName optArg?`: the option's argument, else an error naming the option.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.checkOptArg", io, boxed)]
pub fn check_opt_arg(opt_name: &LString, opt_arg: LOption<LString>) -> IoResult<LString> {
    match opt_arg.get() {
        Some(arg) => Ok(arg.clone()),
        None => Err(user_error(&format!(
            "argument missing for option '-{}'",
            opt_name.as_str()
        ))),
    }
}

/// `String.toNat? s` (`String.Slice.toNat?`): decimal digits, with `_` between digits.
fn to_nat_q(s: &str) -> Option<Nat> {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    let ten = Nat::small(10);
    Some(s.chars().fold(Nat::small(0), |n, c| {
        if c == '_' {
            n
        } else {
            n.mul(&ten).add(&Nat::small(c as usize - '0' as usize))
        }
    }))
}

/// `setConfigOption opts arg` (`-D name=value`): a registered option's value parsed by its
/// declaration, any other one stored as a string (imports may register it later).
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.setConfigOption", io, boxed)]
pub fn set_config_option(opts: Options, arg: LString) -> IoResult<Options> {
    let s = arg.as_str();
    let Some(pos) = s.find('=') else {
        return Err(user_error(
            "invalid -D parameter, argument must contain '='",
        ));
    };
    let name = slean_init::core_data::init::meta::defs::string_to_name(LString::new(&s[..pos]));
    let val = LString::new(&s[pos + 1..]);
    let decls = opts_api::get_option_decls()?;
    match crate::data::data::name_map::basic::name_map_find_q(&decls, &name).get() {
        Some(decl) => crate::elab::language::lean::main::set_option(
            opts,
            Value::from_obj(decl.clone()),
            name,
            val,
        ),
        None => Ok(opts_api::insert(opts, name, DataValue::of_string(val))),
    }
}

/// `displayHelp useStderr`: the usage message.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.displayHelp", io, boxed)]
pub fn display_help(use_stderr: bool) -> IoResult<()> {
    let out = if use_stderr {
        lean_types::externs::init::system::io::get_stderr()
    } else {
        lean_types::externs::init::system::io::get_stdout()
    };
    let put = |s: &str| {
        slean_init::system::init::system::io::stream_put_str_ln(out.clone(), LString::new(s))
    };
    put(sh::VERSION_HEADER.get().as_str())?;
    put("Miscellaneous")?;
    put("  -h, --help             display this message")?;
    put("      --features         display features compiler provides (eg. LLVM support)")?;
    put("  -v, --version          display version information")?;
    put("  -V, --short-version    display short version number")?;
    put("  -g, --githash          display the git commit hash number used to build this binary")?;
    put(
        "      --run <file>       call the 'main' definition in the given file with the remaining arguments",
    )?;
    put("  -o, --o=oname          create olean file")?;
    put("  -i, --i=iname          create ilean file")?;
    put("  -c, --c=fname          name of the C output file")?;
    put("  -b, --bc=fname         name of the LLVM bitcode file")?;
    put("      --stdin            take input from stdin")?;
    put("  -R, --root=dir         set package root directory from which the module name\n")?;
    put("                         of the input file is calculated\n")?;
    put("                         (default: current working directory)\n")?;
    put("  -t, --trust=num        trust level (default: max) 0 means do not trust any macro,\n")?;
    put("                         and type check all imported modules\n")?;
    put("  -q, --quiet            do not print verbose messages")?;
    put("  -M, --memory=num       maximum amount of memory that should be used by Lean")?;
    put("                         (in megabytes)")?;
    put("  -T, --timeout=num      maximum number of memory allocations per task")?;
    put("                         this is a deterministic way of interrupting long running tasks")?;
    if sh::is_multi_thread(unit()) {
        put("  -j, --threads=num      number of threads used to process lean files")?;
        put("  -s, --tstack=num       thread stack size in Kb")?;
        put("      --server           start lean in server mode")?;
        put("      --worker           start lean in server-worker mode")?;
    }
    put(
        "      --plugin=file[=fn] load and initialize Lean shared library for registering linters etc.",
    )?;
    put(
        "      --load-dynlib=file load shared library to make its symbols available to the interpreter",
    )?;
    put(
        "      --setup=file       JSON file with module setup data (supersedes the file's header)",
    )?;
    put("      --json             report Lean output (e.g., messages) as JSON (one per line)")?;
    put("  -E, --error=kind       report Lean messages of kind as errors")?;
    put("      --deps             just print dependencies of a Lean input")?;
    put("      --src-deps         just print dependency sources of a Lean input")?;
    put("      --print-prefix     print the installation prefix for Lean and exit")?;
    put(
        "      --print-libdir     print the installation directory for Lean's built-in libraries and exit",
    )?;
    put(
        "      --profile          display elaboration/type checking time for each definition/theorem",
    )?;
    put("      --stats            display environment statistics")?;
    put(
        "      --incr-save=file   EXPERIMENTAL: save a full incremental snapshot of post-elaboration state at end of run",
    )?;
    put(
        "      --incr-load=file   EXPERIMENTAL: reuse a snapshot saved by `--incr-(header-)save` at start of run",
    )?;
    put("      --incr-header-save=file")?;
    put(
        "                         EXPERIMENTAL: like `--incr-save`, but save only the header (state after importing)",
    )?;
    if sh::is_debug(unit()) {
        put("      --debug=tag        enable assertions with the given tag")?;
    }
    put("      -D name=value      set a configuration option (see set_option command)")?;
    Ok(())
}

// ----- processing an option -----

/// `ShellOptions.process.eprint msg`: `IO.eprint msg`, its errors ignored.
fn process_eprint(msg: &str) {
    let _ = eprint(LString::new(msg));
}

/// `ShellOptions.process.liftIO x`: an `IO` action in `EIO UInt32`, its error printed and
/// turned into the exit code `1`.
fn lift_io<T>(x: IoResult<T>) -> Result<T, u32> {
    match x {
        Ok(a) => Ok(a),
        Err(e) => {
            process_eprint("error: ");
            process_eprint(slean_init::system::init::system::io_error::to_string(e).as_str());
            process_eprint("\n");
            Err(1)
        }
    }
}

/// `ShellOptions.process.throwExpectedNumeric opt`.
fn throw_expected_numeric<T>(opt: &str) -> Result<T, u32> {
    process_eprint(&format!(
        "error: expected numeric argument for option '-{opt}'\n"
    ));
    Err(1)
}

/// `ShellOptions.process.throwTooLarge opt`.
fn throw_too_large<T>(opt: &str) -> Result<T, u32> {
    process_eprint(&format!(
        "error: argument value for '-{opt}' is too large\n"
    ));
    Err(1)
}

/// `checkOptArg name optArg?`, lifted.
fn arg_of(name: &str, opt_arg: &LOption<LString>) -> Result<LString, u32> {
    lift_io(check_opt_arg(&LString::new(name), opt_arg.clone()))
}

/// `opts.forwardedArgs.push s`.
fn forward(opts: &ShellOptions, s: String) -> LArray<LString> {
    let mut args: Vec<LString> = opts.forwarded_args().iter().cloned().collect();
    args.push(LString::new(&s));
    LArray::from_vec(args)
}

/// `2 ^ 32` (`UInt32.size`).
fn uint32_size() -> Nat {
    Nat::from_u64(1u64 << 32)
}

/// `USize.size`: `2 ^ System.Platform.numBits`.
fn usize_size() -> Nat {
    slean_rt::nat::pow(
        &Nat::small(2),
        slean_init::lean_globals::init::prelude::NUM_BITS.get(),
    )
}

/// `opt.set opts v` of a `Nat` option.
fn set_nat_option(
    opt: &lean_types::lean::data::options::Option<Nat>,
    opts: Options,
    v: Nat,
) -> Options {
    opts_api::insert(opts, opt.name().clone(), DataValue::of_nat(v))
}

/// `opt.set opts v` of a `Bool` option.
fn set_bool_option(
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    opts: Options,
    v: bool,
) -> Options {
    opts_api::insert(opts, opt.name().clone(), DataValue::of_bool(v))
}

/// `opts.process opt optArg?` (`lean_shell_options_process`): one command-line option parsed by
/// the C++ shell. Runs under `IO.initializing` and without a task manager. An `EIO UInt32`
/// error is the exit code to stop with.
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.ShellOptions.process",
    symbol = "lean_shell_options_process",
    io,
    boxed
)]
pub fn process(
    opts: ShellOptions,
    opt: char,
    opt_arg: LOption<LString>,
) -> Result<ShellOptions, lean_types::Boxed<u32>> {
    process_core(opts, opt, opt_arg).map_err(lean_types::Boxed::new)
}

fn process_core(
    opts: ShellOptions,
    opt: char,
    opt_arg: LOption<LString>,
) -> Result<ShellOptions, u32> {
    match opt {
        'e' => {
            // undocumented
            sh::set_exit_on_panic(true);
            return Ok(opts);
        }
        'j' => {
            let arg = arg_of("j", &opt_arg)?;
            let Some(num_threads) = to_nat_q(arg.as_str()) else {
                return throw_expected_numeric("j");
            };
            if num_threads < uint32_size() {
                let num_threads = num_threads.to_u64().expect("below UInt32.size") as u32;
                let forwarded = forward(&opts, format!("-j{}", arg.as_str()));
                return Ok(opts
                    .with_forwarded_args(forwarded)
                    .with_num_threads(num_threads));
            }
            return throw_too_large("j");
        }
        'v' => {
            lift_io(println(sh::VERSION_HEADER.get().clone()))?;
            return Err(0);
        }
        'V' => {
            lift_io(println(sh::SHORT_VERSION_STRING.get().clone()))?;
            return Err(0);
        }
        'g' => {
            lift_io(println(slean_init::core_data::init::meta::defs::githash()))?;
            return Err(0);
        }
        'h' => {
            lift_io(display_help(false))?;
            return Err(0);
        }
        'f' => {
            lift_io(println(sh::FEATURES_STRING.get().clone()))?;
            return Err(0);
        }
        'c' => {
            let a = arg_of("c", &opt_arg)?;
            return Ok(opts.with_c_file_name_q(some(file_path(a))));
        }
        'b' => {
            let a = arg_of("b", &opt_arg)?;
            return Ok(opts.with_bc_file_name_q(some(file_path(a))));
        }
        's' => {
            let arg = arg_of("s", &opt_arg)?;
            let Some(stack_size) = to_nat_q(arg.as_str()) else {
                return throw_expected_numeric("s");
            };
            let stack_size = stack_size
                .div(&Nat::small(4))
                .mul(&Nat::small(4))
                .mul(&Nat::small(1024));
            if stack_size < usize_size() {
                let sz = stack_size.to_u64().expect("below USize.size") as usize;
                sh::set_thread_stack_size(sz);
                let forwarded = forward(&opts, format!("-s{}", arg.as_str()));
                return Ok(opts.with_forwarded_args(forwarded));
            }
            return throw_too_large("s");
        }
        'I' => return Ok(opts.with_use_stdin(true)),
        'r' => {
            // can't get IR if it's postponed
            let lean_opts = set_bool_option(
                crate::lean_globals::lean::compiler::options::POSTPONE_COMPILE.get(),
                opts.lean_opts().clone(),
                false,
            );
            return Ok(opts.with_run(true).with_lean_opts(lean_opts));
        }
        'o' => {
            let a = arg_of("o", &opt_arg)?;
            return Ok(opts.with_olean_file_name_q(some(file_path(a))));
        }
        'i' => {
            let a = arg_of("i", &opt_arg)?;
            return Ok(opts.with_ilean_file_name_q(some(file_path(a))));
        }
        'R' => {
            let arg = arg_of("R", &opt_arg)?;
            let forwarded = forward(&opts, format!("-R{}", arg.as_str()));
            return Ok(opts
                .with_forwarded_args(forwarded)
                .with_root_dir_q(some(file_path(arg))));
        }
        'M' => {
            let arg = arg_of("M", &opt_arg)?;
            let Some(val) = to_nat_q(arg.as_str()) else {
                return throw_expected_numeric("M");
            };
            let lean_opts = set_nat_option(sh::MAX_MEMORY.get(), opts.lean_opts().clone(), val);
            let forwarded = forward(&opts, format!("-M{}", arg.as_str()));
            return Ok(opts
                .with_forwarded_args(forwarded)
                .with_lean_opts(lean_opts));
        }
        'T' => {
            let arg = arg_of("T", &opt_arg)?;
            let Some(val) = to_nat_q(arg.as_str()) else {
                return throw_expected_numeric("T");
            };
            let lean_opts = set_nat_option(sh::TIMEOUT.get(), opts.lean_opts().clone(), val);
            let forwarded = forward(&opts, format!("-T{}", arg.as_str()));
            return Ok(opts
                .with_forwarded_args(forwarded)
                .with_lean_opts(lean_opts));
        }
        't' => {
            let arg = arg_of("t", &opt_arg)?;
            let Some(trust_level) = to_nat_q(arg.as_str()) else {
                return throw_expected_numeric("t");
            };
            if trust_level < uint32_size() {
                let trust_level = trust_level.to_u64().expect("below UInt32.size") as u32;
                let forwarded = forward(&opts, format!("-t{}", arg.as_str()));
                return Ok(opts
                    .with_forwarded_args(forwarded)
                    .with_trust_level(trust_level));
            }
            return throw_too_large("t");
        }
        'q' => {
            let lean_opts = set_bool_option(sh::VERBOSE.get(), opts.lean_opts().clone(), false);
            return Ok(opts.with_lean_opts(lean_opts));
        }
        'd' => return Ok(opts.with_only_deps(true)),
        'O' => return Ok(opts.with_only_src_deps(true)),
        'N' => return Ok(opts.with_only_deps(true).with_deps_json(true)),
        'J' => return Ok(opts.with_json_output(true)),
        'a' => return Ok(opts.with_print_stats(true)),
        'x' => return Ok(opts.with_print_prefix(true)),
        'L' => return Ok(opts.with_print_lib_dir(true)),
        'D' => {
            let arg = arg_of("D", &opt_arg)?;
            let lean_opts = lift_io(set_config_option(opts.lean_opts().clone(), arg.clone()))?;
            let forwarded = forward(&opts, format!("-D{}", arg.as_str()));
            return Ok(opts
                .with_forwarded_args(forwarded)
                .with_lean_opts(lean_opts));
        }
        'S' => return Ok(opts.with_component(ShellComponent::Watchdog)),
        'W' => return Ok(opts.with_component(ShellComponent::Worker)),
        'P' => {
            let lean_opts = set_bool_option(
                crate::lean_globals::lean::util::profile::PROFILER.get(),
                opts.lean_opts().clone(),
                true,
            );
            return Ok(opts.with_lean_opts(lean_opts));
        }
        'B' => {
            if sh::is_debug(unit()) {
                let arg = arg_of("B", &opt_arg)?;
                sh::enable_debug(&arg);
                return Ok(opts);
            }
            // if not `LEAN_DEBUG`, fall through to unknown option
        }
        'p' => {
            let arg = arg_of("p", &opt_arg)?;
            let s = arg.as_str();
            let (path, init_fn) = match s.find('=') {
                None => (file_path(arg.clone()), none()),
                Some(pos) => (
                    file_path(LString::new(&s[..pos])),
                    some(LString::new(&s[pos + 1..])),
                ),
            };
            lift_io(crate::env::load_dynlib::load_plugin(path, init_fn))?;
            let forwarded = forward(&opts, format!("-p{}", arg.as_str()));
            return Ok(opts.with_forwarded_args(forwarded));
        }
        'l' => {
            let arg = arg_of("l", &opt_arg)?;
            lift_io(crate::env::load_dynlib::load_dynlib(file_path(arg.clone())))?;
            let forwarded = forward(&opts, format!("-l{}", arg.as_str()));
            return Ok(opts.with_forwarded_args(forwarded));
        }
        'u' => {
            let a = arg_of("u", &opt_arg)?;
            return Ok(opts.with_setup_file_name_q(some(file_path(a))));
        }
        'E' => {
            let arg = arg_of("E", &opt_arg)?;
            let mut kinds: Vec<Name> = opts.error_on_kinds().iter().cloned().collect();
            kinds.push(slean_init::core_data::init::meta::defs::string_to_name(arg));
            return Ok(opts.with_error_on_kinds(LArray::from_vec(kinds)));
        }
        'Y' => {
            let a = arg_of("Y", &opt_arg)?;
            return Ok(opts.with_incr_save_file_name_q(some(file_path(a))));
        }
        'Z' => {
            let a = arg_of("Z", &opt_arg)?;
            return Ok(opts.with_incr_load_file_name_q(some(file_path(a))));
        }
        'H' => {
            let a = arg_of("H", &opt_arg)?;
            return Ok(opts.with_incr_header_save_file_name_q(some(file_path(a))));
        }
        _ => {}
    }
    process_eprint("Unknown command line option\n");
    lift_io(display_help(true))?;
    Err(1)
}

// ----- `lean`'s main -----

lean_obj::import! {
    /// `shellMain`'s `fun _ _ v => v` (`Options.mergeBy`'s merge: the override wins).
    pap fn merge_lam_0_pap() -> Closure = "l___private_Lean_Shell_0__Lean_shellMain___lam__0___boxed" / 3;
}

/// `shellMain`'s `_lam_0`: `fun _ _ v => v`.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.shellMain._lam_0", boxed)]
pub fn merge_lam_0(_name: &Obj, _v1: &Obj, v2: &Obj) -> Obj {
    v2.clone()
}

/// `n.toUSize`: `n` modulo `2 ^ 64`.
fn nat_to_usize(n: &Nat) -> usize {
    match n.to_u64() {
        Some(v) => v as usize,
        None => n
            .modulo(&Nat::from_u64(u64::MAX).add(&Nat::small(1)))
            .to_u64()
            .unwrap_or(0) as usize,
    }
}

/// `opt.get opts` of a `Nat` option.
fn get_nat_option(opt: &lean_types::lean::data::options::Option<Nat>, opts: &Options) -> Nat {
    match opts_api::find_q(opts, opt.name()).get().map(|v| v.view()) {
        Some(lean_types::lean::data::kv_map::DataValueView::OfNat { v }) => v.clone(),
        _ => opt.def_value().clone(),
    }
}

/// `{ fileName, fileMap := default } : Core.Context`, its other fields their defaults.
fn core_context(file_name: LString) -> lean_types::lean::core_m::Context {
    let options = opts_api::empty();
    let max_heartbeats = crate::env::core_m::get_max_heartbeats(&options);
    let option_flags = crate::env::core_m::option_flags_of_options(&options);
    let cold = lean_types::lean::core_m::Cold::mk(
        file_name,
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        options,
        Nat::small(1000),
        Name::anonymous(),
        lean_types::List::nil(),
        Nat::small(0),
        max_heartbeats,
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        none(),
        Value::from_obj(slean_rt::containers::hash_map::raw::empty(8)),
    );
    lean_types::lean::core_m::Context::mk(
        cold,
        Nat::small(0),
        lean_types::init::prelude::Syntax::missing(),
        option_flags,
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    )
}

/// `{ env } : Core.State`, its other fields their defaults.
fn core_state(
    env: lean_types::lean::environment::LeanEnvironment,
) -> lean_types::lean::core_m::State {
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi};
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi};
    let next_macro_scope = slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
        .get()
        .add(&Nat::small(1));
    let ngen = NameGenerator::mk(
        Name::str(Name::anonymous(), LString::new("_uniq")),
        Nat::small(1),
    );
    let aux_decl_ngen =
        DeclNameGenerator::mk(Name::anonymous(), Nat::small(1), lean_types::List::nil());
    let trace_state = TraceState::mk(
        0,
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    );
    let recorded_deps: lean_obj::Obj = {
        lean_types::lean::core_m::RecordedDeps::mk(
            LArray::new(),
            opts_api::empty(),
            LArray::new(),
            Nat::small(0),
            Nat::small(0),
            Nat::small(0),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
        )
        .into_obj()
    };
    let info_state = InfoState::mk(
        true,
        Value::from_obj(
            crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
                .get()
                .inst_level_type()
                .clone()
                .into_obj(),
        ),
        Value::from_obj(
            crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
                .get()
                .inst_level_type()
                .clone()
                .into_obj(),
        ),
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    );
    lean_types::lean::core_m::State::mk(
        env,
        next_macro_scope,
        ngen,
        aux_decl_ngen,
        trace_state,
        crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone(),
        lean_obj::Value::from_obj(recorded_deps),
        crate::lean_globals::lean::message::EMPTY.get().clone(),
        info_state,
        LArray::new(),
    )
}

/// `shellMain.writeFileAtomically name f`: `f` writes a temporary file next to `name`, renamed to
/// it once flushed; on an error the temporary is removed.
pub fn write_file_atomically(
    name: FilePath,
    f: impl FnOnce(&Obj) -> IoResult<Obj>,
) -> IoResult<Obj> {
    let pid = sh::os_get_pid()?;
    let temp_name = slean_init::system::init::system::file_path::add_extension(
        name.clone(),
        &LString::new(&format!("tmp{pid}")),
    );
    let run = || -> IoResult<Obj> {
        let handle = lean_types::externs::init::system::io::mk(&temp_name, 1)?;
        f(&handle)?;
        lean_types::externs::init::system::io::flush(&handle)?;
        drop(handle);
        lean_types::externs::init::system::io::rename(&temp_name, &name)
    };
    match run() {
        Ok(v) => Ok(v),
        Err(e) => {
            if slean_init::system::init::system::io::path_exists(&temp_name) {
                lean_types::externs::init::system::io::remove_file(&temp_name)?;
            }
            Err(e)
        }
    }
}

/// spec 031 FR66: whether [`shell_main`] returns its exit code at its end instead of ending the
/// process there (`lean --lake-worker`, which runs one module's `lean` after another in one
/// process). Set once, by the worker at its start.
static RETURNS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 031 FR66: from now on, [`shell_main`] returns its exit code at its end.
pub fn return_at_the_end() {
    RETURNS.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// `shellMain args opts` (`lean_shell_main`): `lean`'s main after option processing.
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.shellMain",
    symbol = "lean_shell_main",
    io,
    boxed
)]
pub fn shell_main(args: lean_types::List<LString>, opts: ShellOptions) -> IoResult<u32> {
    let lean_opts = crate::data::data::options::merge_by(
        merge_lam_0_pap().into_obj(),
        opts.lean_opts().clone(),
        get_option_overrides(unit()),
    );
    let opts = opts.with_lean_opts(lean_opts);
    if opts.print_prefix() {
        let dir = crate::data::util::path::get_build_dir()?;
        println(dir.to_string().clone())?;
        return Ok(0);
    }
    if opts.print_lib_dir() {
        let dir = crate::data::util::path::get_build_dir()?;
        let lib = crate::data::util::path::get_lib_dir(dir)?;
        println(lib.to_string().clone())?;
        return Ok(0);
    }
    let max_memory = get_nat_option(sh::MAX_MEMORY.get(), opts.lean_opts());
    if max_memory != Nat::small(0) {
        sh::set_max_memory(nat_to_usize(&max_memory).wrapping_shl(20));
    }
    let timeout = get_nat_option(sh::TIMEOUT.get(), opts.lean_opts());
    if timeout != Nat::small(0) {
        sh::set_max_heartbeat(nat_to_usize(&timeout).wrapping_mul(1000));
    }
    match opts.component() {
        ShellComponent::Frontend => {}
        ShellComponent::Watchdog => {
            let fwd = lean_types::List::from_vec(opts.forwarded_args().iter().cloned().collect());
            return crate::server::server::watchdog::watchdog_main(fwd);
        }
        ShellComponent::Worker => {
            return crate::server::server::file_worker::worker_main(opts.lean_opts().clone());
        }
    }
    if opts.only_deps() && opts.deps_json() {
        let fns = if opts.use_stdin() {
            slean_init::system::init::system::io::stream_lines(
                lean_types::externs::init::system::io::get_stdin(),
            )?
        } else {
            LArray::from_vec(args.iter().cloned().collect())
        };
        crate::elab::parse_imports_fast::print_imports_json(fns)?;
        return Ok(0);
    }
    let all: Vec<LString> = args.iter().cloned().collect();
    let (file_name_q, rest): (Option<LString>, Vec<LString>) = match all.split_first() {
        Some((f, rest)) => (Some(f.clone()), rest.to_vec()),
        None => (None, Vec::new()),
    };
    let args = lean_types::List::from_vec(rest);
    if !opts.run() && args.iter().next().is_some() {
        eprintln(LString::new("Expected exactly one file name"))?;
        display_help(true)?;
        return Ok(1);
    }
    let file_name = match &file_name_q {
        Some(f) => f.clone(),
        None if opts.use_stdin() => LString::new("<stdin>"),
        None => {
            eprintln(LString::new("Expected exactly one file name"))?;
            display_help(true)?;
            return Ok(1);
        }
    };
    let bytes = if opts.use_stdin() {
        slean_init::system::init::system::io::stream_read_bin_to_end(
            lean_types::externs::init::system::io::get_stdin(),
        )?
    } else {
        slean_init::system::init::system::io::read_bin_file(&file_path(file_name.clone()))?
    };
    // `String.fromUTF8Lossy`: an invalid byte and the continuation bytes after it become one `�`
    // (spec 002 FR29; Rust's `from_utf8_lossy` replaced each maximal invalid subpart).
    let contents = slean_init::core_data::init::data::string::lossy::from_utf8_lossy(
        lean_obj::LByteArray::cast_ref(bytes.as_obj()).as_slice(),
    );
    if opts.only_deps() {
        crate::elab::import::print_imports(contents, some(file_name))?;
        return Ok(0);
    }
    if opts.only_src_deps() {
        crate::elab::import::print_import_srcs(contents, some(file_name))?;
        return Ok(0);
    }
    // Quick and dirty `#lang` support
    let contents = match contents.as_str().strip_prefix("#lang") {
        Some(rest) => {
            let end_line_pos = rest.find('\n').unwrap_or(rest.len());
            let lang_id = rest[..end_line_pos]
                .trim_matches(|c: char| c == ' ' || c == '\t' || c == '\r' || c == '\n');
            if lang_id != "lean4" {
                eprintln(LString::new(&format!("unknown language '{lang_id}'\n")))?;
                return Ok(1);
            }
            // Remove up to `\n`
            LString::new(&rest[end_line_pos..])
        }
        None => contents,
    };
    let setup_q = match opts.setup_file_name_q().get() {
        Some(p) => Some(crate::env::setup::module_setup_load(p)?),
        None => None,
    };
    let main_module_name = match (&setup_q, &file_name_q) {
        (Some(setup), _) => {
            use lean_types::lean::setup::ModuleSetupApi;
            setup.name().clone()
        }
        (None, Some(f)) => match crate::data::util::path::module_name_of_file_name(
            file_path(f.clone()),
            opts.root_dir_q().clone(),
        ) {
            Ok(n) => n,
            Err(e) => {
                if opts.olean_file_name_q().get().is_none() && opts.c_file_name_q().get().is_none()
                {
                    Name::str(Name::anonymous(), LString::new("_stdin"))
                } else {
                    return Err(e);
                }
            }
        },
        (None, None) => Name::str(Name::anonymous(), LString::new("_stdin")),
    };
    // spec 043 FR13: Lake's cut-off across files reads what the run reads of its imports from
    // the header on (the import evaluates declarations).
    crate::reuse::cross::begin(file_name.as_str());
    // spec 043 FR16: the commands a loaded snapshot gives back are not elaborated, so their reads
    // are not this run's: its reads cannot be relied on.
    if opts.incr_load_file_name_q().get().is_some() {
        slean_record::import_reads::poison("took commands from a snapshot");
    }
    let text_for_cross = crate::reuse::cross::sinking().then(|| {
        lean_obj::LByteArray::cast_ref(bytes.as_obj())
            .as_slice()
            .to_vec()
    });
    let env_q = crate::elab::frontend::run_frontend(
        contents,
        opts.lean_opts().clone(),
        file_name.clone(),
        main_module_name.clone(),
        opts.trust_level(),
        opts.olean_file_name_q().clone(),
        opts.ilean_file_name_q(),
        opts.json_output(),
        opts.error_on_kinds(),
        LArray::new(),
        opts.print_stats(),
        LOption::from_option(setup_q),
        opts.incr_save_file_name_q().clone(),
        opts.incr_load_file_name_q().clone(),
        opts.incr_header_save_file_name_q().clone(),
    )?;
    if let Some(env) = env_q.get() {
        if opts.run() {
            return Ok(sh::run_main(env, opts.lean_opts(), &args));
        }
        if let Some(c) = opts.c_file_name_q().get() {
            let (env, main_module_name, file_name) =
                (env.clone(), main_module_name.clone(), file_name.clone());
            let lean_opts = opts.lean_opts().clone();
            write_file_atomically(c.clone(), move |out| {
                let out = out.clone();
                // Run now by `profileitIOUnsafe`, on this thread (spec 003 FR13).
                let act = Closure::from_fn_local(1, move |_world| {
                    let ctx = core_context(file_name.clone());
                    let s = core_state(env.clone());
                    let x = Closure::from_monadic_fn_local::<lean_types::monad::CoreFamily>(0, {
                        let main_module_name = main_module_name.clone();
                        move |m, _| {
                            crate::compiler::lcnf::impure::emit_c::emit_c(
                                m,
                                main_module_name.clone(),
                            )
                            .map(|s| s.into_obj())
                            .map_err(|e| e.into_obj())
                        }
                    });
                    let r: IoResult<LString> = ::lean_obj::retype_result(
                        crate::env::core_m_ops::core_m_to_io_prime(x.into_obj(), ctx, s),
                    );
                    let r = r.and_then(|data| {
                        lean_types::externs::init::system::io::write(
                            &out,
                            ::lean_obj::retype_ref(
                                &lean_types::externs::init::prelude::string_to_byte_array(data),
                            ),
                        )
                    });
                    lean_obj::closure::est_out(r.map_err(|e| e.into_obj()))
                });
                ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
                    &LString::new("C code generation"),
                    &lean_opts,
                    act.into_obj(),
                    Name::anonymous(),
                ))
            })?;
        }
        if let Some(bc) = opts.bc_file_name_q().get() {
            sh::init_llvm()?;
            let (env, main_module_name, bc) = (env.clone(), main_module_name.clone(), bc.clone());
            // Run now by `profileitIOUnsafe`, on this thread (spec 003 FR13).
            let act = Closure::from_fn_local(1, move |_world| {
                lean_obj::closure::est_out(
                    sh::emit_llvm(env.clone(), main_module_name.clone(), bc.clone())
                        .map_err(|e| e.into_obj()),
                )
            });
            crate::data::util::profile::profileit_io_unsafe_as::<
                lean_types::init::system::io_error::Error,
                Obj,
            >(
                &LString::new("LLVM code generation"),
                opts.lean_opts(),
                act.into_obj(),
                Name::anonymous(),
            )?;
        }
    }
    // spec 043 FR13: the run's reads and exports, once every output is written.
    crate::reuse::cross::finish(
        env_q
            .get()
            .and(text_for_cross.as_deref())
            .filter(|_| opts.olean_file_name_q().get().is_some()),
    );
    lean_types::externs::lean::util::profile::display_cumulative_profiling_times();
    let code = if env_q.get().is_some() { 0 } else { 1 };
    if sh::has_address_sanitizer(unit()) || RETURNS.load(std::sync::atomic::Ordering::Relaxed) {
        Ok(code)
    } else {
        // When not using the address/leak sanitizer, we interrupt execution without garbage
        // collecting. This is useful when profiling improvements to Lean startup time.
        lean_types::externs::init::system::io::exit::<lean_types::Boxed<u32>>(code as u8)
            .map(|b| b.get())
    }
}

/// Runs a compiled `IO` action (its closure applied to the world).
fn run_io(act: &Obj) -> IoResult<Obj> {
    lean_obj::closure::decode_est_out(Closure::cast_ref(act).apply1(Obj::boxed(0)))
        .map_err(IoError::from_obj)
}

/// The entries of the private helpers, at their compiled signatures.
pub mod entries {
    use super::*;

    /// `ShellOptions.process.eprint msg`.
    #[lean_obj::lean_export("_private.Lean.Shell.0.Lean.ShellOptions.process.eprint", io, boxed)]
    pub fn eprint(msg: LString) -> Result<(), lean_types::Boxed<u32>> {
        process_eprint(msg.as_str());
        Ok(())
    }

    /// `ShellOptions.process.liftIO x` (`x` a compiled `IO` action).
    #[lean_obj::lean_export("_private.Lean.Shell.0.Lean.ShellOptions.process.liftIO", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
    pub fn lift_io(x: Obj) -> Result<Obj, lean_types::Boxed<u32>> {
        super::lift_io(run_io(&x)).map_err(lean_types::Boxed::new)
    }

    /// `ShellOptions.process.throwExpectedNumeric opt`.
    #[lean_obj::lean_export(
        "_private.Lean.Shell.0.Lean.ShellOptions.process.throwExpectedNumeric",
        io,
        boxed
    )]
    pub fn throw_expected_numeric(opt: &LString) -> Result<(), lean_types::Boxed<u32>> {
        super::throw_expected_numeric(opt.as_str()).map_err(lean_types::Boxed::new)
    }

    /// `ShellOptions.process.throwTooLarge opt`.
    #[lean_obj::lean_export(
        "_private.Lean.Shell.0.Lean.ShellOptions.process.throwTooLarge",
        io,
        boxed
    )]
    pub fn throw_too_large(opt: &LString) -> Result<(), lean_types::Boxed<u32>> {
        super::throw_too_large(opt.as_str()).map_err(lean_types::Boxed::new)
    }

    /// `shellMain.writeFileAtomically name f` (`f` a compiled `IO.FS.Handle → IO Unit`).
    #[lean_obj::lean_export("_private.Lean.Shell.0.Lean.shellMain.writeFileAtomically", io, boxed)]
    pub fn write_file_atomically(name: FilePath, f: Obj) -> IoResult<()> {
        super::write_file_atomically(name, move |h| {
            run_io(&Closure::cast_ref(&f).apply1(h.clone()))
        })
        .map(drop)
    }
}
/// The C++ runtime's `@[extern]` declarations of Lean/Shell.lean and the module's compiled constants.
mod sh {
    lean_obj::import! {
        /// `Std.Internal.UV.System.osGetPid`
        pub fn os_get_pid() -> core::result::Result<u64, lean_types::init::system::io_error::Error> = "lean_uv_os_getpid";
    /// `_private.Lean.Shell.0.Lean.Internal.isDebug`
    #[slot]
    pub fn is_debug(x0: lean_obj::Obj) -> bool = "lean_internal_is_debug";
    /// `_private.Lean.Shell.0.Lean.Internal.setMaxHeartbeat`
    #[slot]
    pub fn set_max_heartbeat(max0: usize) -> lean_obj::Obj = "lean_internal_set_max_heartbeat";
    /// `_private.Lean.Shell.0.Lean.emitLLVM`
    #[slot]
    pub fn emit_llvm(env0: lean_types::lean::environment::LeanEnvironment, mod_name1: lean_types::init::prelude::Name, filepath2: lean_types::init::system::file_path::FilePath) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_emit_llvm";
    /// `_private.Lean.Shell.0.Lean.Internal.setMaxMemory`
    #[slot]
    pub fn set_max_memory(max0: usize) -> lean_obj::Obj = "lean_internal_set_max_memory";
    /// `_private.Lean.Shell.0.Lean.Internal.getBelieverTrustLevel`
    #[slot]
    pub fn get_believer_trust_level(x0: lean_obj::Obj) -> u32 = "lean_internal_get_believer_trust_level";
    /// `_private.Lean.Shell.0.Lean.Internal.setThreadStackSize`
    #[slot]
    pub fn set_thread_stack_size(sz0: usize) -> lean_obj::Obj = "lean_internal_set_thread_stack_size";
    /// `_private.Lean.Shell.0.Lean.Internal.setExitOnPanic`
    #[slot]
    pub fn set_exit_on_panic(exit0: bool) -> lean_obj::Obj = "lean_internal_set_exit_on_panic";
    /// `_private.Lean.Shell.0.Lean.runMain`
    #[slot]
    pub fn run_main(env0: &lean_types::lean::environment::LeanEnvironment, opts1: &lean_types::lean::data::options::Options, args2: &lean_types::List<lean_obj::LString>) -> u32 = "lean_eval_main";
    /// `_private.Lean.Shell.0.Lean.initLLVM`
    #[slot]
    pub fn init_llvm() -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_init_llvm";
    /// `_private.Lean.Shell.0.Lean.Internal.hasAddressSanitizer`
    #[slot]
    pub fn has_address_sanitizer(x0: lean_obj::Obj) -> bool = "lean_internal_has_address_sanitizer";
    /// `_private.Lean.Shell.0.Lean.Internal.isMultiThread`
    #[slot]
    pub fn is_multi_thread(x0: lean_obj::Obj) -> bool = "lean_internal_is_multi_thread";
    /// `_private.Lean.Shell.0.Lean.Internal.enableDebug`
    #[slot]
    pub fn enable_debug(tag0: &lean_obj::LString) -> lean_obj::Obj = "lean_internal_enable_debug";
    }
    lean_obj::global! {
        /// `_private.Lean.Shell.0.Lean.maxMemory`
        pub static MAX_MEMORY: lean_types::lean::data::options::Option<lean_obj::Nat> = "l___private_Lean_Shell_0__Lean_maxMemory";
        /// `_private.Lean.Shell.0.Lean.featuresString`
        pub static FEATURES_STRING: lean_obj::LString = "l___private_Lean_Shell_0__Lean_featuresString";
        /// `_private.Lean.Shell.0.Lean.timeout`
        pub static TIMEOUT: lean_types::lean::data::options::Option<lean_obj::Nat> = "l___private_Lean_Shell_0__Lean_timeout";
        /// `_private.Lean.Shell.0.Lean.verbose`
        pub static VERBOSE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Shell_0__Lean_verbose";
        /// `_private.Lean.Shell.0.Lean.shortVersionString`
        pub static SHORT_VERSION_STRING: lean_obj::LString = "l___private_Lean_Shell_0__Lean_shortVersionString";
        /// `_private.Lean.Shell.0.Lean.versionHeader`
        pub static VERSION_HEADER: lean_obj::LString = "l___private_Lean_Shell_0__Lean_versionHeader";
    }
}

// ----- The module's computed constants (Shell.lean:102-214), so Lean.Shell starts up on
// init_steps in the all-Rust binary (spec 016). Init's values (`versionStringCore`,
// `githash`, `System.Platform.target`) are Init's globals; the rest come from the runtime's
// externs, as the compiled closed terms call them. Ported by elaborator core. -----

lean_obj::global! {
    /// `Lean.versionStringCore` (Init/Meta/Defs.lean:48).
    pub static VERSION_STRING_CORE: Obj = "l_Lean_versionStringCore";
    /// `Lean.version.specialDesc` (Init/Meta/Defs.lean:46).
    pub static VERSION_SPECIAL_DESC: Obj = "l_Lean_version_specialDesc";
}

lean_obj::import! {
    /// `Lean.version.getIsRelease ()` (`version.isRelease`'s value).
    fn version_get_is_release(u: Obj) -> bool = "lean_version_get_is_release";
    /// `Internal.getBuildType ()` (Shell.lean:57).
    fn internal_get_build_type(u: Obj) -> LString = "lean_internal_get_build_type";
}

fn init_string(o: &Obj) -> String {
    LString::cast_ref(o).as_str().to_owned()
}

/// `shortVersionString` (Shell.lean:102): `versionStringCore`, with `-specialDesc` when there is
/// one, else `-pre` unless a release.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.shortVersionString", module = "Lean.Shell")]
pub fn short_version_string() -> LString {
    let core = init_string(VERSION_STRING_CORE.get());
    let special = init_string(VERSION_SPECIAL_DESC.get());
    LString::new(&if !special.is_empty() {
        format!("{core}-{special}")
    } else if !version_get_is_release(unit()) {
        format!("{core}-pre")
    } else {
        core
    })
}

/// `versionHeader` (Shell.lean:111): `Lean (version <short>[, <target>][, commit <githash>],
/// <build type>)`.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.versionHeader", module = "Lean.Shell")]
pub fn version_header() -> LString {
    let mut ver = short_version_string().as_str().to_owned();
    let target = slean_init::system::init::system::platform::target()
        .as_str()
        .to_owned();
    if !target.is_empty() {
        ver = format!("{ver}, {target}");
    }
    let githash = slean_init::core_data::init::meta::defs::githash()
        .as_str()
        .to_owned();
    if !githash.is_empty() {
        ver = format!("{ver}, commit {githash}");
    }
    let build = internal_get_build_type(unit());
    LString::new(&format!("Lean (version {ver}, {})", build.as_str()))
}

/// `featuresString` (Shell.lean:124): `[LLVM]` with the LLVM backend, else `[]`.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.featuresString", module = "Lean.Shell")]
pub fn features_string() -> LString {
    LString::new(
        if lean_types::externs::init::meta::defs::has_llvm_backend(unit()) {
            "[LLVM]"
        } else {
            "[]"
        },
    )
}

/// `defaultTrustLevel` (Shell.lean:207), as the module's constant.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.defaultTrustLevel", module = "Lean.Shell")]
pub fn default_trust_level_const() -> u32 {
    default_trust_level()
}

/// `defaultNumThreads` (Shell.lean:211), as the module's constant.
#[lean_obj::lean_export("_private.Lean.Shell.0.Lean.defaultNumThreads", module = "Lean.Shell")]
pub fn default_num_threads_const() -> u32 {
    default_num_threads()
}

// ----- The module's option registrations (Shell.lean:184-191), whose defaults come from the
// runtime's externs at start-up: init steps once the module starts up on init_steps (batch 29). -----

lean_obj::import! {
    /// `Internal.getDefaultMaxMemory ()` (Shell.lean:63).
    fn internal_get_default_max_memory(u: Obj) -> Nat = "lean_internal_get_default_max_memory";
    /// `Internal.getDefaultMaxHeartbeat ()` (Shell.lean:74).
    fn internal_get_default_max_heartbeat(u: Obj) -> Nat = "lean_internal_get_default_max_heartbeat";
}

// ----- `src/util/options.cpp` and `src/stdlib_flags.h`, which Lean implements in C++ from
// CMake-substituted files: the default verbosity and the option overrides of the release. -----

lean_obj::export! {
    native fn lean_internal_get_default_verbose(u: Obj) -> bool = crate::meta_match::shell::internal_get_default_verbose;
    native fn lean_internal_get_option_overrides(u: Obj) -> lean_types::lean::data::options::Options = crate::meta_match::shell::get_option_overrides;
}

/// `Lean.Internal.getDefaultVerbose ()` (Shell.lean:82, `lean_internal_get_default_verbose`):
/// `LEAN_DEFAULT_VERBOSE`, true in the release.
pub fn internal_get_default_verbose(_unit: Obj) -> bool {
    true
}

/// `Lean.Internal.getOptionOverrides ()` (Shell.lean, `lean_internal_get_option_overrides`):
/// `stdlib_flags.h`'s overrides, none outside stage 0.
pub fn get_option_overrides(_unit: Obj) -> lean_types::lean::data::options::Options {
    crate::data::data::options::empty()
}

/// `builtin_initialize maxMemory : Lean.Option Nat ← Lean.Option.register `max_memory {defValue
/// := Internal.getDefaultMaxMemory ()}`: its `initFn` (`ref := decl_name%`, the private
/// `maxMemory`, no description).
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.initFn._@.Lean.Shell.1059550402._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_max_memory() -> IoResult<lean_types::lean::data::options::Option<Obj>> {
    crate::data::data::options::register_builtin_nat_option(
        crate::data::data::options::name("max_memory"),
        internal_get_default_max_memory(unit()),
        "",
        crate::data::data::options::private_name("Lean.Shell", "Lean.maxMemory"),
    )
}

/// `builtin_initialize timeout : Lean.Option Nat ← Lean.Option.register `timeout {defValue :=
/// Internal.getDefaultMaxHeartbeat ()}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.initFn._@.Lean.Shell.2938679178._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_timeout() -> IoResult<lean_types::lean::data::options::Option<Obj>> {
    crate::data::data::options::register_builtin_nat_option(
        crate::data::data::options::name("timeout"),
        internal_get_default_max_heartbeat(unit()),
        "",
        crate::data::data::options::private_name("Lean.Shell", "Lean.timeout"),
    )
}

/// `builtin_initialize verbose : Lean.Option Bool ← Lean.Option.register `verbose {defValue :=
/// Internal.getDefaultVerbose ()}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Shell.0.Lean.initFn._@.Lean.Shell.1321479241._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_verbose() -> IoResult<lean_types::lean::data::options::Option<Obj>> {
    crate::data::data::options::register_builtin_bool_option(
        crate::data::data::options::name("verbose"),
        internal_get_default_verbose(unit()),
        "",
        crate::data::data::options::private_name("Lean.Shell", "Lean.verbose"),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Shell.0.Lean.ShellOptions.process._boxed_const_1", module = "Lean.Shell")] pub c_l_private_lean_shell_0_lean_shelloptions_process_boxed_const_1 "_private.Lean.Shell.0.Lean.ShellOptions.process._boxed_const_1" = { let x_1 = 0u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Shell.0.Lean.ShellOptions.process.liftIO._redArg._boxed_const_1", module = "Lean.Shell")] pub c_l_private_lean_shell_0_lean_shelloptions_process_liftio_redarg_boxed_const_1 "_private.Lean.Shell.0.Lean.ShellOptions.process.liftIO._redArg._boxed_const_1" = {
        let x_1 = 1u32;
        boxed(x_1 as usize)
    } }
}
