//! Port of Lake's `Lake.CLI.Main` (`src/lake/Lake/CLI/Main.lean`): the `lake` command line, its
//! options and commands. Lake code is not under a heartbeat budget.
//!
//! `CliM α` (`ArgsT (StateT LakeOptions (ExceptT CliError MainM))`) is compiled as a function of
//! the remaining arguments and the options returning `EST.Out.ok (Except.error e)` or
//! `EST.Out.ok (Except.ok ((a, args), opts))`, an exit an `EST.Out.error rc`. Here it is a [`Cli`]
//! (the arguments and the options, as Lean objects) and `Result<_, Halt>`. The module's
//! definitions are private, so only `cli` and `LakeOptions.mkLoadConfig` are entries; the rest
//! are Rust functions in the module's order. A few commands still run the compiled private
//! definitions (`lake cache`'s subcommands, `query-kind`, `reservoir-config`, the export half of
//! `lake check`, `self-check`), called with the CLI state.
//!
//! The source is slean's patched Lake (`lean-patches/0071-lake-slean-describe.patch`: the
//! `sleanDescribe?` option, `--slean-describe`, and its uses in `build` and `setup-file`), whose
//! compiled code runs beside these ports. Layouts (the patched stage1 IR, `cargo xtask abi-gen
//! --stats`): a `LakeOptions` holds 27 objects ([`lo`]) and 22 bytes ([`lob`]); a `LoadConfig` 16 objects (`lakeEnv`, `lakeArgs?`, `wsDir`, `pkgIdx`,
//! `pkgName`, `relPkgDir`, `pkgDir`, `relConfigFile`, `configFile`, `configLang?`,
//! `relManifestFile`, `packageOverrides`, `lakeOpts`, `leanOpts`, `scope`, `remoteUrl`) and the
//! bytes `reconfigure`, `updateDeps`, `updateToolchain`; a `BuildConfig` `toLogConfig`,
//! `outputsFile?`, `outputsIdx`, `leanOptOverrides`, `macosxDeploymentTarget?` and the bytes
//! `oldMode`, `trustHash`, `noBuild`, `failFast`, `verbosity`, `showSuccess`; a `LogConfig` `out`
//! and the bytes `failLv`, `outLv`, `ansiMode`. `OutStream`: 0 `stdout`, 1 `stderr`; `LogLevel`:
//! 0 `trace` … 3 `error`; `Verbosity`: 0 `quiet`, 1 `normal`, 2 `verbose`; `AnsiMode`: 0 `auto`,
//! 1 `ansi`, 2 `noAnsi`; `OutFormat`: 0 `text`, 1 `json`; `BuiltinLint.Mode`: 0 `report`,
//! 1 `recordExceptions`, 2 `codeQuality`.

#![forbid(unsafe_code)]

use crate::load::resolve::join_rel;
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::{List, Option as LOption};

/// The object fields of a `LakeOptions`.
#[allow(dead_code)]
mod lo {
    pub const ARGS: usize = 0;
    pub const ROOT_DIR: usize = 1;
    pub const CONFIG_FILE: usize = 2;
    pub const ELAN_INSTALL: usize = 3;
    pub const LEAN_INSTALL: usize = 4;
    pub const LAKE_INSTALL: usize = 5;
    pub const CONFIG_OPTS: usize = 6;
    pub const PACKAGE_OVERRIDES: usize = 7;
    pub const SUB_ARGS: usize = 8;
    pub const NO_CACHE: usize = 9;
    pub const OUT_LV: usize = 10;
    pub const OUTPUTS_FILE: usize = 11;
    pub const OVERWRITE: usize = 12;
    pub const SERVICE: usize = 13;
    pub const PACKAGE: usize = 14;
    pub const SCOPE: usize = 15;
    pub const PLATFORM: usize = 16;
    pub const TOOLCHAIN: usize = 17;
    pub const REV: usize = 18;
    pub const MAX_REVS: usize = 19;
    pub const SHAKE: usize = 20;
    pub const COMPARATOR_CONFIG: usize = 21;
    pub const CHECK_FROM_EXPORT: usize = 22;
    pub const CHALLENGE_FROM_EXPORT: usize = 23;
    pub const SOLUTION_FROM_EXPORT: usize = 24;
    /// slean's `sleanDescribe?` (lean-patches/0071).
    pub const SLEAN_DESCRIBE: usize = 25;
    pub const BUILTIN_LINT: usize = 26;
}

/// The byte fields of a `LakeOptions`.
#[allow(dead_code)]
mod lob {
    pub const WANTS_HELP: usize = 0;
    pub const VERBOSITY: usize = 1;
    pub const UPDATE_DEPS: usize = 2;
    pub const UPDATE_TOOLCHAIN: usize = 3;
    pub const RECONFIGURE: usize = 4;
    pub const OLD_MODE: usize = 5;
    pub const TRUST_HASH: usize = 6;
    pub const ALLOW_EMPTY: usize = 7;
    pub const NO_BUILD: usize = 8;
    pub const FAIL_FAST: usize = 9;
    pub const FAIL_LV: usize = 10;
    pub const ANSI_MODE: usize = 11;
    pub const OUT_FORMAT: usize = 12;
    pub const OFFLINE: usize = 13;
    pub const FORCE_DOWNLOAD: usize = 14;
    pub const MAPPINGS_ONLY: usize = 15;
    pub const PARANOID: usize = 16;
    pub const INADVISABLY_NO_SANDBOX: usize = 17;
    pub const RUN_BUILTIN_LINT: usize = 18;
    pub const BUILTIN_ONLY: usize = 19;
    pub const SAMPLY_RAW: usize = 20;
    pub const SAMPLY_NO_SERVE: usize = 21;
}

const LAKE_OPTIONS_BYTES: usize = 22;

/// `Shake.Args`: `mods`, `onlyMods`, `addDownstream?` and nine bytes (`keepImplied`,
/// `keepPrefix`, `keepPublic`, `addPublic`, `force`, `githubStyle`, `explain`, `trace`, `fix`).
mod shake {
    pub const MODS: usize = 0;
    pub const ONLY_MODS: usize = 1;
    pub const ADD_DOWNSTREAM: usize = 2;
    pub const KEEP_IMPLIED: usize = 0;
    pub const KEEP_PREFIX: usize = 1;
    pub const KEEP_PUBLIC: usize = 2;
    pub const ADD_PUBLIC: usize = 3;
    pub const FORCE: usize = 4;
    pub const GITHUB_STYLE: usize = 5;
    pub const EXPLAIN: usize = 6;
    pub const TRACE: usize = 7;
    pub const FIX: usize = 8;
}

/// `BuiltinLint.Args`: `linterOverrides`, `mods`, `checks`, `srcSearchPath` and the bytes
/// `lintOnly`, `mode`.
#[allow(dead_code)]
mod blint {
    pub const LINTER_OVERRIDES: usize = 0;
    pub const MODS: usize = 1;
    pub const CHECKS: usize = 2;
    pub const SRC_SEARCH_PATH: usize = 3;
    pub const LINT_ONLY: usize = 0;
    pub const MODE: usize = 1;
}

const TRACE: u8 = 0;
const INFO: u8 = 1;
const WARNING: u8 = 2;
const ERROR: u8 = 3;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj, i: usize) -> u8 {
    o.ctor().expect("a structure").u8(i)
}

fn none() -> Obj {
    LOption::<Obj>::none().into_obj()
}

fn some(v: Obj) -> Obj {
    LOption::some(v).into_obj()
}

fn opt(o: &Obj) -> Option<&Obj> {
    LOption::<Obj>::cast_ref(o).get()
}

fn lstr(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

fn path_str(o: &Obj) -> String {
    FilePath::cast_ref(o).to_string().as_str().to_string()
}

/// `{ o with <field i> := v }`.
fn with_field(mut o: Obj, i: usize, v: Obj) -> Obj {
    o.make_mut().expect("a structure").set(i, v);
    o
}

/// `{ o with <byte i> := v }`.
fn with_byte(mut o: Obj, i: usize, v: u8) -> Obj {
    o.make_mut().expect("a structure").set_u8(i, v);
    o
}

/// A Lean `List String` from strings.
fn str_list(v: &[LString]) -> Obj {
    List::from_vec(v.to_vec()).into_obj()
}

fn list_vec(l: &Obj) -> Vec<LString> {
    List::<LString>::cast_ref(l).iter().cloned().collect()
}

// ----- The CLI monad

/// Why a CLI computation stopped: a `CliError` thrown (printed by `CliM.run`), or an exit.
enum Halt {
    Cli(Obj),
    Exit(u32),
}

type R<T> = Result<T, Halt>;

/// A running `CliM`: the remaining arguments and the options.
struct Cli {
    args: Obj,
    opts: Obj,
}

/// `MonadLog MainM` (`.stderr`): an entry printed on standard error at `info` and above, with
/// ANSI codes when it is a terminal.
fn log_stderr(e: &Obj) {
    crate::util::log::out_stream_log_entry(&Obj::boxed(1), e, INFO, 0);
}

fn log_entry(level: u8, msg: &str) -> Obj {
    let m = LString::new(msg);
    match level {
        TRACE => crate::util::log::entry_trace(m),
        INFO => crate::util::log::entry_info(m),
        WARNING => crate::util::log::entry_warning(m),
        _ => crate::util::log::entry_error(m),
    }
}

/// `logWarning msg` in `MainM`.
fn log_warning(msg: &str) {
    log_stderr(&log_entry(WARNING, msg));
}

/// `logError msg` in `MainM`.
fn log_error(msg: &str) {
    log_stderr(&log_entry(ERROR, msg));
}

/// `error msg` in `MainM` (`MainM.error`): the message logged, then exit 1.
fn error<T>(msg: &str) -> R<T> {
    log_error(msg);
    Err(Halt::Exit(1))
}

/// `exit rc`.
fn exit<T>(rc: u32) -> R<T> {
    Err(Halt::Exit(rc))
}

/// An `IO` action lifted into `MainM` (`MonadError.runIO`): its error is `error (toString e)`.
fn io<T>(r: Result<T, IoError>) -> R<T> {
    r.or_else(|e| {
        let msg = lean_calls::init::system::io_error::to_string(e);
        error(msg.as_str())
    })
}

/// An `Except CliError` (or `EIO CliError`) step: its error thrown.
fn cli_ex(r: Obj) -> R<Obj> {
    // `Except`: 0 `error e`, 1 `ok a`.
    let c = r.ctor().expect("an Except");
    if c.tag() == 0 {
        Err(Halt::Cli(c.field(0).clone()))
    } else {
        Ok(c.field(0).clone())
    }
}

/// `IO.println s`.
fn println(s: &str) -> R<()> {
    let out = lean_calls::init::system::io::get_stdout();
    io(lean_calls::init::system::io::stream_put_str_ln(
        out,
        LString::new(s),
    ))
    .map(drop)
}

impl Cli {
    // `Lake.Util.Cli`'s argument helpers on the state.

    /// `getArgs`.
    fn get_args(&self) -> Vec<LString> {
        list_vec(&self.args)
    }

    /// `setArgs args`.
    fn set_args(&mut self, args: &[LString]) {
        self.args = str_list(args);
    }

    /// `takeArg?`.
    fn take_arg_q(&mut self) -> Option<LString> {
        let mut v = self.get_args();
        if v.is_empty() {
            return None;
        }
        let a = v.remove(0);
        self.set_args(&v);
        Some(a)
    }

    /// `takeArgD default`.
    fn take_arg_d(&mut self, default: &str) -> LString {
        self.take_arg_q().unwrap_or_else(|| LString::new(default))
    }

    /// `takeArgs`.
    fn take_args(&mut self) -> Vec<LString> {
        let v = self.get_args();
        self.set_args(&[]);
        v
    }

    /// `consArg arg`.
    fn cons_arg(&mut self, arg: &str) {
        let mut v = self.get_args();
        v.insert(0, LString::new(arg));
        self.set_args(&v);
    }

    fn opts(&self) -> &Obj {
        &self.opts
    }

    /// `modifyThe LakeOptions f`.
    fn modify(&mut self, f: impl FnOnce(Obj) -> Obj) {
        let o = std::mem::replace(&mut self.opts, Obj::boxed(0));
        self.opts = f(o);
    }

    fn set_field(&mut self, i: usize, v: Obj) {
        self.modify(|o| with_field(o, i, v));
    }

    fn set_byte(&mut self, i: usize, v: u8) {
        self.modify(|o| with_byte(o, i, v));
    }

    /// The options' `shake` or `builtinLint` structure updated.
    fn modify_sub(&mut self, i: usize, f: impl FnOnce(Obj) -> Obj) {
        self.modify(|mut o| {
            let sub = o.make_mut().expect("a LakeOptions").take(i);
            let sub = f(sub);
            with_field(o, i, sub)
        });
    }
}

/// `Lake.takeArg arg` (private).
fn take_arg(c: &mut Cli, arg: &str) -> R<LString> {
    match c.take_arg_q() {
        None => Err(Halt::Cli(cli_error_1(2, arg))),
        Some(a) => Ok(a),
    }
}

/// `Lake.takeOptArg opt arg` (private).
fn take_opt_arg(c: &mut Cli, o: &str, arg: &str) -> R<LString> {
    match c.take_arg_q() {
        None => Err(Halt::Cli(cli_error_2(3, o, arg))),
        Some(a) => Ok(a),
    }
}

/// `Lake.takeOptArg' opt arg f` (private).
fn take_opt_arg_with<T>(
    c: &mut Cli,
    o: &str,
    arg: &str,
    f: impl FnOnce(&LString) -> Option<T>,
) -> R<T> {
    let a = take_opt_arg(c, o, arg)?;
    match f(&a) {
        Some(v) => Ok(v),
        None => Err(Halt::Cli(cli_error_2(4, o, arg))),
    }
}

/// `Lake.noArgsRem act` (private): `act` when no argument remains.
fn no_args_rem<T>(c: &mut Cli, act: impl FnOnce(&mut Cli) -> R<T>) -> R<T> {
    if List::<LString>::cast_ref(&c.args).iter().next().is_none() {
        act(c)
    } else {
        // `unexpectedArguments args` (constructor 7).
        Err(Halt::Cli(Obj::new_ctor(7, [c.args.clone()], 0).finish()))
    }
}

/// A `CliError` constructor with one string.
fn cli_error_1(tag: u8, a: &str) -> Obj {
    Obj::new_ctor(tag, [LString::new(a).into_obj()], 0).finish()
}

/// A `CliError` constructor with two strings.
fn cli_error_2(tag: u8, a: &str, b: &str) -> Obj {
    Obj::new_ctor(
        tag,
        [LString::new(a).into_obj(), LString::new(b).into_obj()],
        0,
    )
    .finish()
}

/// `CliError.missingCommand` (constructor 0, no fields).
fn missing_command() -> Halt {
    Halt::Cli(Obj::boxed(0))
}

/// `CliError.unknownCommand cmd` (constructor 1).
fn unknown_command(cmd: &str) -> Halt {
    Halt::Cli(cli_error_1(1, cmd))
}

// ----- Option parsing

/// `String.Pos.Raw.get s ⟨i⟩`: the character at byte `i`, `'A'` (the default) off a boundary or
/// past the end.
fn char_at(s: &str, i: usize) -> char {
    if i < s.len() && s.is_char_boundary(i) {
        s[i..].chars().next().unwrap_or('A')
    } else {
        'A'
    }
}

/// `s.drop n`: without its first `n` characters.
fn drop_chars(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[i..],
        None => "",
    }
}

/// `String.trimAscii`.
fn trim_ascii(s: &str) -> &str {
    crate::util::elog::trim_ascii(s)
}

/// `Lake.getWantsHelp` (private).
fn get_wants_help(c: &Cli) -> bool {
    byte(c.opts(), lob::WANTS_HELP) != 0
}

/// `NameMap.insert` (a `Std.TreeMap` under `Name.quickCmp`).
fn name_map_insert(m: Obj, k: Name, v: Obj) -> Obj {
    use lean_containers::TreeMapExt;
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    NameMap::from_obj(m)
        .insert(lean_containers::name::quick_cmp, k, v)
        .into_obj()
}

/// `String.toName`.
fn to_name(s: &str) -> Name {
    lean_calls::init::meta::defs::string_to_name(LString::new(s))
}

/// `Lake.setConfigOpt kvPair` (private): `key[=value]` into the configuration options.
fn set_config_opt(c: &mut Cli, kv: &str) {
    let (key, val) = match kv.find('=') {
        None => (to_name(kv), ""),
        Some(p) => (to_name(&kv[..p]), &kv[p + 1..]),
    };
    c.modify(|o| {
        let m = field(&o, lo::CONFIG_OPTS).clone();
        let m = name_map_insert(m, key, LString::new(val).into_obj());
        with_field(o, lo::CONFIG_OPTS, m)
    });
}

/// `Lake.lakeShortOption opt` (private).
fn lake_short_option(c: &mut Cli, o: char) -> R<()> {
    match o {
        'q' => c.set_byte(lob::VERBOSITY, 0),
        'v' => c.set_byte(lob::VERBOSITY, 2),
        'd' => {
            let d = take_opt_arg(c, "-d", "path")?;
            c.set_field(lo::ROOT_DIR, FilePath::mk(d).into_obj());
        }
        'f' => {
            let f = take_opt_arg(c, "-f", "path")?;
            c.set_field(lo::CONFIG_FILE, FilePath::mk(f).into_obj());
        }
        'o' => {
            let f = take_opt_arg(c, "-o", "path")?;
            c.set_field(lo::OUTPUTS_FILE, some(FilePath::mk(f).into_obj()));
        }
        'K' => {
            let kv = take_opt_arg(c, "-K", "key-value pair")?;
            set_config_opt(c, kv.as_str());
        }
        'U' => {
            log_warning("the '-U' shorthand for '--update' is deprecated");
            c.set_byte(lob::UPDATE_DEPS, 1);
        }
        'R' => c.set_byte(lob::RECONFIGURE, 1),
        'h' => c.set_byte(lob::WANTS_HELP, 1),
        'H' => c.set_byte(lob::TRUST_HASH, 0),
        'J' => c.set_byte(lob::OUT_FORMAT, 1),
        // `unknownShortOption opt` (constructor 5, the character in its scalars).
        o => {
            let e = Obj::new_ctor(5, [], 4).u32(0, o as u32).finish();
            return Err(Halt::Cli(e));
        }
    }
    Ok(())
}

/// `validateRepo?.isValidRepoChar c` (private).
fn is_valid_repo_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' || ch == '.' || ch == '/'
}

/// `Lake.validateRepo? repo` (private): why the string is not a GitHub repository name.
fn validate_repo_q(repo: &str) -> Option<&'static str> {
    if !repo.chars().all(is_valid_repo_char) {
        return Some("invalid characters in repository name");
    }
    match repo.split('/').collect::<Vec<_>>().as_slice() {
        [owner, name] => {
            if owner.len() > 39 {
                return Some("invalid repository name; owner must be at most 390 characters long");
            }
            if name.len() > 100 {
                return Some("invalid repository name; owner must be at most 100 characters long");
            }
            None
        }
        _ => Some("invalid repository name; must contain exactly one '/'"),
    }
}

/// `Lake.flushLinterOptions` (private).
fn flush_linter_options(c: &mut Cli) {
    let empty = LArray::<Obj>::new().into_obj();
    c.modify_sub(lo::BUILTIN_LINT, |a| {
        with_field(a, blint::LINTER_OVERRIDES, empty)
    });
}

/// `Lake.modifyLintOnlyFlag b` (private).
fn modify_lint_only_flag(c: &mut Cli, b: bool) {
    c.modify_sub(lo::BUILTIN_LINT, |a| {
        with_byte(a, blint::LINT_ONLY, u8::from(b))
    });
}

/// `Lake.parseLintersSpec spec` (private): comma-separated Boolean option names, `-` setting
/// one to `false`, a leading `.` standing for `linter.`.
fn parse_linters_spec(c: &mut Cli, spec: &str) {
    let mut entries = Vec::new();
    for raw in spec.split(',') {
        let mut s = trim_ascii(raw).to_string();
        let mut value = true;
        if s.is_empty() {
            continue;
        }
        if s.starts_with('-') {
            s = trim_ascii(drop_chars(&s, 1)).to_string();
            value = false;
        }
        if s.starts_with('.') {
            s = format!("linter{s}");
        }
        let pair = Obj::new_ctor(
            0,
            [to_name(&s).into_obj(), Obj::boxed(usize::from(value))],
            0,
        )
        .finish();
        entries.push(pair);
    }
    c.set_byte(lob::RUN_BUILTIN_LINT, 1);
    c.modify_sub(lo::BUILTIN_LINT, |a| {
        let mut v: Vec<Obj> = LArray::<Obj>::cast_ref(field(&a, blint::LINTER_OVERRIDES))
            .iter()
            .cloned()
            .collect();
        v.extend(entries);
        with_field(a, blint::LINTER_OVERRIDES, LArray::from_vec(v).into_obj())
    });
}

/// `Lake.setShakeAddDownstream opt isExported` (private).
fn set_shake_add_downstream(c: &mut Cli, o: &str, is_exported: bool) -> R<()> {
    let m = take_opt_arg(c, o, "module to add")?;
    if opt(field(field(c.opts(), lo::SHAKE), shake::ADD_DOWNSTREAM)).is_some() {
        return error(
            "at most one of `--add-downstream` and `--add-public-downstream` can be used, and only once",
        );
    }
    // `Import`: `module` and the bytes `importAll`, `isExported`, `isMeta`.
    let imp = Obj::new_ctor(0, [to_name(m.as_str()).into_obj()], 3)
        .u8(0, 0)
        .u8(1, u8::from(is_exported))
        .u8(2, 0)
        .finish();
    c.modify_sub(lo::SHAKE, |s| {
        with_field(s, shake::ADD_DOWNSTREAM, some(imp))
    });
    Ok(())
}

/// `Lake.lakeLongOption opt` (private).
fn lake_long_option(c: &mut Cli, o: &str) -> R<()> {
    let shake_flag = |c: &mut Cli, i: usize| c.modify_sub(lo::SHAKE, |s| with_byte(s, i, 1));
    match o {
        "--quiet" => c.set_byte(lob::VERBOSITY, 0),
        "--verbose" => c.set_byte(lob::VERBOSITY, 2),
        "--update" => c.set_byte(lob::UPDATE_DEPS, 1),
        "--keep-toolchain" => c.set_byte(lob::UPDATE_TOOLCHAIN, 0),
        "--reconfigure" => c.set_byte(lob::RECONFIGURE, 1),
        "--old" => c.set_byte(lob::OLD_MODE, 1),
        "--text" => c.set_byte(lob::OUT_FORMAT, 0),
        "--json" => c.set_byte(lob::OUT_FORMAT, 1),
        "--allow-empty" => c.set_byte(lob::ALLOW_EMPTY, 1),
        "--no-build" => c.set_byte(lob::NO_BUILD, 1),
        "--fail-fast" => c.set_byte(lob::FAIL_FAST, 1),
        "--no-cache" => c.set_field(lo::NO_CACHE, some(Obj::boxed(1))),
        "--try-cache" => c.set_field(lo::NO_CACHE, some(Obj::boxed(0))),
        "--rehash" => c.set_byte(lob::TRUST_HASH, 0),
        "--offline" => c.set_byte(lob::OFFLINE, 1),
        "--wfail" => c.set_byte(lob::FAIL_LV, WARNING),
        "--iofail" => c.set_byte(lob::FAIL_LV, INFO),
        "--no-overwrite" => c.set_field(lo::OVERWRITE, some(Obj::boxed(0))),
        "--force-overwrite" => c.set_field(lo::OVERWRITE, some(Obj::boxed(1))),
        "--force-download" => c.set_byte(lob::FORCE_DOWNLOAD, 1),
        "--download-arts" => c.set_byte(lob::MAPPINGS_ONLY, 0),
        "--mappings-only" => c.set_byte(lob::MAPPINGS_ONLY, 1),
        "--package" => {
            let p = take_opt_arg(c, "--package", "package name")?;
            c.set_field(lo::PACKAGE, some(p.into_obj()));
        }
        "--service" => {
            let s = take_opt_arg(c, "--service", "service name")?;
            c.set_field(lo::SERVICE, some(s.into_obj()));
        }
        "--scope" => {
            let s = take_opt_arg(c, "--scope", "cache scope")?;
            c.set_field(lo::SCOPE, some(crate::config::cache::scope_of_string(s)));
        }
        "--repo" => {
            let repo = take_opt_arg(c, "--repo", "GitHub repository")?;
            if let Some(e) = validate_repo_q(repo.as_str()) {
                return error(e);
            }
            // `CacheServiceScope.ofRepo`: constructor 1.
            c.set_field(
                lo::SCOPE,
                some(Obj::new_ctor(1, [repo.into_obj()], 0).finish()),
            );
        }
        "--platform" => {
            let p = take_opt_arg(c, "--platform", "cache platform")?;
            if p.as_str().chars().count() > 100 {
                return error(
                    "invalid platform; platform is expected to be at most 100 characters long",
                );
            }
            c.set_field(lo::PLATFORM, some(p.into_obj()));
        }
        "--toolchain" => {
            let t = take_opt_arg(c, "--toolchain", "cache toolchain")?;
            // `.none` is the empty toolchain.
            if t.as_str().chars().count() > 256 {
                return error(
                    "invalid toolchain version; toolchain is expected to be at most 256 characters long",
                );
            }
            c.set_field(lo::TOOLCHAIN, some(t.into_obj()));
        }
        "--rev" => {
            let r = take_opt_arg(c, "--rev", "Git revision")?;
            c.set_field(lo::REV, some(r.into_obj()));
        }
        "--max-revs" => {
            let n = take_opt_arg(c, "--max-revs", "number of revisions")?;
            match string_to_nat_q(n.as_str()) {
                Some(n) => c.set_field(lo::MAX_REVS, n.into_obj()),
                None => return error("argument to `--max-revs` should be a natural number"),
            }
        }
        "--log-level" => {
            let lv = take_opt_arg_with(c, "--log-level", "log level", level_of_str)?;
            c.set_field(lo::OUT_LV, some(Obj::boxed(usize::from(lv))));
        }
        "--fail-level" => {
            let lv = take_opt_arg_with(c, "--fail-level", "log level", level_of_str)?;
            c.set_byte(lob::FAIL_LV, lv);
        }
        "--ansi" => c.set_byte(lob::ANSI_MODE, 1),
        "--no-ansi" => c.set_byte(lob::ANSI_MODE, 2),
        "--packages" => {
            let file = take_opt_arg(c, "--packages", "package overrides file")?;
            let overrides = io(manifest_load_entries(FilePath::mk(file)))?;
            c.modify(|o| {
                let mut v: Vec<Obj> = LArray::<Obj>::cast_ref(field(&o, lo::PACKAGE_OVERRIDES))
                    .iter()
                    .cloned()
                    .collect();
                v.extend(overrides.iter().cloned());
                with_field(o, lo::PACKAGE_OVERRIDES, LArray::from_vec(v).into_obj())
            });
        }
        "--dir" => {
            let d = take_opt_arg(c, "--dir", "path")?;
            c.set_field(lo::ROOT_DIR, FilePath::mk(d).into_obj());
        }
        "--file" => {
            let f = take_opt_arg(c, "--file", "path")?;
            c.set_field(lo::CONFIG_FILE, FilePath::mk(f).into_obj());
        }
        "--slean-describe" => {
            let dir = take_opt_arg(c, "--slean-describe", "path")?;
            c.set_field(lo::SLEAN_DESCRIBE, some(FilePath::mk(dir).into_obj()));
        }
        "--help" => c.set_byte(lob::WANTS_HELP, 1),
        "--" => {
            let sub = c.take_args();
            c.set_field(lo::SUB_ARGS, str_list(&sub));
        }
        "--builtin-lint" => c.set_byte(lob::RUN_BUILTIN_LINT, 1),
        "--builtin-only" => {
            c.set_byte(lob::RUN_BUILTIN_LINT, 1);
            c.set_byte(lob::BUILTIN_ONLY, 1);
        }
        "--record-exceptions" => {
            c.set_byte(lob::RUN_BUILTIN_LINT, 1);
            c.modify_sub(lo::BUILTIN_LINT, |a| with_byte(a, blint::MODE, 1));
        }
        "--code-quality" => {
            c.set_byte(lob::RUN_BUILTIN_LINT, 1);
            c.set_byte(lob::BUILTIN_ONLY, 1);
            c.modify_sub(lo::BUILTIN_LINT, |a| with_byte(a, blint::MODE, 2));
        }
        "--linters" => {
            if byte(field(c.opts(), lo::BUILTIN_LINT), blint::LINT_ONLY) != 0 {
                flush_linter_options(c);
                modify_lint_only_flag(c, false);
            }
            let spec = take_opt_arg(c, "--linters", "comma-separated linter spec")?;
            parse_linters_spec(c, spec.as_str());
        }
        "--lint-only" => {
            if byte(field(c.opts(), lo::BUILTIN_LINT), blint::LINT_ONLY) == 0 {
                flush_linter_options(c);
                modify_lint_only_flag(c, true);
            }
            let spec = take_opt_arg(c, "--lint-only", "comma-separated linter spec")?;
            parse_linters_spec(c, spec.as_str());
        }
        "--checks" => {
            let spec = take_opt_arg(c, "--checks", "comma-separated module names")?;
            let checks: Vec<Obj> = spec
                .as_str()
                .split(',')
                .map(trim_ascii)
                .filter(|s| !s.is_empty())
                .map(|s| to_name(s).into_obj())
                .collect();
            c.set_byte(lob::RUN_BUILTIN_LINT, 1);
            c.set_byte(lob::BUILTIN_ONLY, 1);
            c.modify_sub(lo::BUILTIN_LINT, |a| {
                let mut v: Vec<Obj> = LArray::<Obj>::cast_ref(field(&a, blint::CHECKS))
                    .iter()
                    .cloned()
                    .collect();
                v.extend(checks);
                let a = with_field(a, blint::CHECKS, LArray::from_vec(v).into_obj());
                with_byte(a, blint::MODE, 2)
            });
        }
        "--raw" => c.set_byte(lob::SAMPLY_RAW, 1),
        "--no-serve" => c.set_byte(lob::SAMPLY_NO_SERVE, 1),
        "--force" => shake_flag(c, shake::FORCE),
        "--keep-implied" => shake_flag(c, shake::KEEP_IMPLIED),
        "--keep-prefix" => shake_flag(c, shake::KEEP_PREFIX),
        "--keep-public" => shake_flag(c, shake::KEEP_PUBLIC),
        "--add-public" => shake_flag(c, shake::ADD_PUBLIC),
        "--gh-style" => shake_flag(c, shake::GITHUB_STYLE),
        "--explain" => shake_flag(c, shake::EXPLAIN),
        "--trace" => shake_flag(c, shake::TRACE),
        "--fix" => shake_flag(c, shake::FIX),
        "--only" => {
            let m = take_opt_arg(c, "--only", "minimize only this module")?;
            let n = to_name(m.as_str());
            c.modify_sub(lo::SHAKE, |s| {
                let mods = LArray::<Obj>::cast_ref(field(&s, shake::ONLY_MODS))
                    .clone()
                    .push(n.into_obj());
                with_field(s, shake::ONLY_MODS, mods.into_obj())
            });
        }
        "--add-downstream" => set_shake_add_downstream(c, "--add-downstream", false)?,
        "--add-public-downstream" => set_shake_add_downstream(c, "--add-public-downstream", true)?,
        "--config" => {
            let f = take_opt_arg(c, "--config", "path")?;
            c.set_field(lo::COMPARATOR_CONFIG, some(FilePath::mk(f).into_obj()));
        }
        "--from-export" => {
            let f = take_opt_arg(c, "--from-export", "path")?;
            c.set_field(lo::CHECK_FROM_EXPORT, some(FilePath::mk(f).into_obj()));
        }
        "--challenge-from-export" => {
            let f = take_opt_arg(c, "--challenge-from-export", "path")?;
            c.set_field(lo::CHALLENGE_FROM_EXPORT, some(FilePath::mk(f).into_obj()));
        }
        "--solution-from-export" => {
            let f = take_opt_arg(c, "--solution-from-export", "path")?;
            c.set_field(lo::SOLUTION_FROM_EXPORT, some(FilePath::mk(f).into_obj()));
        }
        "--paranoid" => c.set_byte(lob::PARANOID, 1),
        "--inadvisably-no-sandbox" => c.set_byte(lob::INADVISABLY_NO_SANDBOX, 1),
        // `unknownLongOption opt` (constructor 6).
        o => return Err(Halt::Cli(cli_error_1(6, o))),
    }
    Ok(())
}

/// `LogLevel.ofString?`.
fn level_of_str(s: &LString) -> Option<u8> {
    let r = crate::util::log::level_of_string_q(s.clone());
    r.get().map(|v| v.unbox().expect("a LogLevel") as u8)
}

/// `Lake.lakeOption` (private): `option` with `lakeShortOption`, `lakeLongOption` and
/// `shortOptionWithArg lakeShortOption`.
fn lake_option(c: &mut Cli, o: &str) -> R<()> {
    if char_at(o, 1) == '-' {
        // `longOption`: `longOptionOrEq (longOptionOrSpace handle)`.
        match o.find('=') {
            None => long_option_or_space(c, o),
            Some(p) => {
                c.cons_arg(&o[p + 1..]);
                long_option_or_space(c, &o[..p])
            }
        }
    } else if o.chars().count() == 2 {
        lake_short_option(c, char_at(o, 1))
    } else {
        match char_at(o, 2) {
            // `-x=arg`, `"-x arg"`
            '=' | ' ' => c.cons_arg(drop_chars(o, 3)),
            // `-long`: `shortOptionWithArg`
            _ => c.cons_arg(drop_chars(o, 2)),
        }
        lake_short_option(c, char_at(o, 1))
    }
}

/// `longOptionOrSpace handle opt`: `"--long arg"` as `--long` and `arg`.
fn long_option_or_space(c: &mut Cli, o: &str) -> R<()> {
    match o.find(' ') {
        None => lake_long_option(c, o),
        Some(p) => {
            c.cons_arg(&o[p + 1..]);
            lake_long_option(c, &o[..p])
        }
    }
}

/// `processLeadingOptions lakeOption`: the options before the first argument (empty leading
/// arguments skipped).
fn process_leading_options(c: &mut Cli) -> R<()> {
    loop {
        let args = c.get_args();
        let Some(arg) = args.first() else {
            return Ok(());
        };
        let s = arg.as_str();
        let len = s.chars().count();
        if len > 1 && s.as_bytes()[0] == b'-' {
            c.set_args(&args[1..]);
            lake_option(c, s)?;
        } else if len == 0 {
            c.set_args(&args[1..]);
        } else {
            return Ok(());
        }
    }
}

/// `processOptions lakeOption`: every option processed, the other (nonempty) arguments kept.
fn process_options(c: &mut Cli) -> R<()> {
    let mut kept = Vec::new();
    while let Some(arg) = c.take_arg_q() {
        let s = arg.as_str();
        let len = s.chars().count();
        if len > 1 && s.as_bytes()[0] == b'-' {
            lake_option(c, s)?;
        } else if len != 0 {
            kept.push(arg.clone());
        }
    }
    c.set_args(&kept);
    Ok(())
}

// ----- Compiled callees

lean_obj::import! {
    /// `Lake.Manifest.loadEntries`
    fn manifest_load_entries(file: FilePath) -> Result<LArray<Obj>, IoError> = "l_Lake_Manifest_loadEntries";
    /// `Lake.findInstall?` (BaseIO: the Elan, Lean and Lake installations)
    fn find_install_q() -> Obj = "l_Lake_findInstall_x3f";
    /// `Lake.Env.compute` (EIO String)
    fn env_compute(lake: Obj, lean: Obj, elan: Obj, no_cache: &Obj) -> Result<Obj, LString> = "l_Lake_Env_compute";
    /// `Lake.loadWorkspace` (LoggerIO)
    fn load_workspace(cfg: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_loadWorkspace";
    /// `Lake.loadWorkspaceRoot` (LogIO)
    fn load_workspace_root(cfg: Obj, log: Obj) -> Obj = "l_Lake_loadWorkspaceRoot";
    /// `Lake.loadPackage` (LogIO)
    fn load_package(cfg: Obj, log: Obj) -> Obj = "l_Lake_loadPackage";
    /// `Lake.configFileExists`
    fn config_file_exists(file: FilePath) -> bool = "l_Lake_configFileExists";
    /// `Lake.Workspace.runBuild` (IO)
    fn ws_run_build(erased: Obj, ws: Obj, build: Obj, cfg: Obj) -> Result<Obj, IoError> = "l_Lake_Workspace_runBuild";
    /// `Lake.Workspace.checkNoBuild`
    fn ws_check_no_build(erased: Obj, ws: Obj, build: Obj) -> bool = "l_Lake_Workspace_checkNoBuild";
    /// `Lake.parseTargetSpecs` (EIO CliError)
    fn parse_target_specs(ws: &Obj, specs: &Obj) -> Result<Obj, Obj> = "l_Lake_parseTargetSpecs";
    /// `Lake.parsePackageSpec` (Except CliError)
    fn parse_package_spec(ws: &Obj, spec: LString) -> Obj = "l_Lake_parsePackageSpec";
    /// `Lake.parseExeTargetSpec` (Except CliError)
    fn parse_exe_target_spec(ws: &Obj, spec: LString) -> Obj = "l_Lake_parseExeTargetSpec";
    /// `Lake.updateManifest` (LoggerIO)
    fn update_manifest(cfg: Obj, to_update: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_updateManifest";
    /// `Lake.Package.pack` (LogIO)
    fn package_pack(pkg: Obj, file: FilePath, log: Obj) -> Obj = "l_Lake_Package_pack";
    /// `Lake.Package.unpack` (LogIO)
    fn package_unpack(pkg: Obj, file: FilePath, log: Obj) -> Obj = "l_Lake_Package_unpack";
    /// `Lake.Package.uploadRelease` (LogIO)
    fn package_upload_release(pkg: Obj, tag: LString, log: Obj) -> Obj = "l_Lake_Package_uploadRelease";
    /// `Lake.setupFile` (patched: the `sleanDescribe?` directory last)
    fn setup_file(cfg: Obj, file: FilePath, header: Obj, build_cfg: Obj, slean_describe: Obj) -> u32 = "l_Lake_setupFile";
    /// `Lake.sleanDescribe` (lean-patches/0071, IO)
    fn slean_describe(ws: Obj, dir: FilePath, header: Obj) -> Result<Obj, IoError> = "l_Lake_sleanDescribe";
    /// `Lake.serve` (IO UInt32)
    fn serve(cfg: Obj, args: &LArray<LString>) -> Result<u32, IoError> = "l_Lake_serve";
    /// `Lake.Package.test` (LakeT IO UInt32)
    fn package_test(pkg: Obj, args: Obj, cfg: Obj, ctx: &Obj) -> Result<u32, IoError> = "l_Lake_Package_test";
    /// `Lake.mkLakeContext`
    fn mk_lake_context(ws: &Obj) -> Obj = "l_Lake_mkLakeContext";
    /// `Lake.Workspace.clean` (IO)
    fn ws_clean(ws: &Obj) -> Result<Obj, IoError> = "l_Lake_Workspace_clean";
    /// `Lake.Package.clean` (IO)
    fn package_clean(pkg: Obj) -> Result<Obj, IoError> = "l_Lake_Package_clean";
    /// `Lake.Shake.run` (IO UInt32)
    fn shake_run(args: Obj, src_path: Obj) -> Result<u32, IoError> = "l_Lake_Shake_run";
    /// `Lake.Samply.run` (IO String)
    fn samply_run(binary: LString, passthrough: Obj, output: Obj, port: Obj, raw_profile: bool, serve_ui: bool, env: Obj) -> Result<LString, IoError> = "l_Lake_Samply_run";
    /// `Lake.Check.runComparator` (IO UInt32)
    fn check_run_comparator(config: &Obj, challenge: Obj, solution: Obj, paranoid: bool, no_sandbox: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> = "l_Lake_Check_runComparator";
    /// `Lake.Check.runCheck` (IO UInt32)
    fn check_run_check(from_export: Obj, paranoid: bool, no_sandbox: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> = "l_Lake_Check_runCheck";
    /// `Lake.new` (LoggerIO)
    fn lake_new(name: LString, tmp: u8, lang: u8, env: Obj, cwd: FilePath, offline: bool, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_new";
    /// `Lake.init` (LoggerIO)
    fn lake_init(name: LString, tmp: u8, lang: u8, env: Obj, cwd: FilePath, offline: bool, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_init";
    /// `Lake.InitTemplate.ofString?`
    fn init_template_of_string_q(s: &LString) -> Obj = "l_Lake_InitTemplate_ofString_x3f";
    /// `Lake.ConfigLang.ofString?`
    fn config_lang_of_string_q(s: &LString) -> Obj = "l_Lake_ConfigLang_ofString_x3f";
    /// `Lake.ConfigLang.fileExtension`
    fn config_lang_file_extension(lang: u8) -> LString = "l_Lake_ConfigLang_fileExtension";
    /// `Lake.Workspace.evalLeanFile` (IO UInt32)
    fn ws_eval_lean_file(ws: Obj, file: FilePath, args: Obj, cfg: Obj) -> Result<u32, IoError> = "l_Lake_Workspace_evalLeanFile";
    /// `Lake.env` (LakeT IO UInt32)
    fn lake_env(cmd: LString, args: Obj, ctx: &Obj) -> Result<u32, IoError> = "l_Lake_env";
    /// `Lake.Workspace.augmentedEnvVars`
    fn ws_augmented_env_vars(ws: Obj) -> Obj = "l_Lake_Workspace_augmentedEnvVars";
    /// `Lake.Env.vars`
    fn env_vars(env: Obj) -> Obj = "l_Lake_Env_vars";
    /// `Lake.stringToLegalOrSimpleName`
    fn string_to_legal_or_simple_name(s: LString) -> Name = "l_Lake_stringToLegalOrSimpleName";
    /// `Lake.Workspace.findPackageByName?`
    fn ws_find_package_by_name_q(name: Name, ws: Obj) -> Obj = "l_Lake_Workspace_findPackageByName_x3f";
    /// `Lake.Package.mkConfigString` (LogIO)
    fn package_mk_config_string(pkg: Obj, lang: u8, log: Obj) -> Obj = "l_Lake_Package_mkConfigString";
    /// `Lake.GitRepo.getTags`
    fn git_repo_get_tags(dir: FilePath) -> Obj = "l_Lake_GitRepo_getTags";
    /// `Lake.Workspace.defaultTargetRoots`
    fn ws_default_target_roots(ws: &Obj) -> LArray<Obj> = "l_Lake_Workspace_defaultTargetRoots";
    /// `Lake.Workspace.augmentedLeanPath`
    fn ws_augmented_lean_path(ws: &Obj) -> Obj = "l_Lake_Workspace_augmentedLeanPath";
    /// `Lake.Workspace.augmentedLeanSrcPath`
    fn ws_augmented_lean_src_path(ws: &Obj) -> Obj = "l_Lake_Workspace_augmentedLeanSrcPath";
    /// `Lake.buildSpecs` (FetchM), its arguments fixed
    pap fn build_specs_pap(specs: Obj) -> Closure = "l_Lake_buildSpecs" / 8;
    /// `Lake.querySpecs` (FetchM), its arguments fixed
    pap fn query_specs_pap(specs: Obj, fmt: Obj) -> Closure = "l_Lake_querySpecs___boxed" / 9;
    /// `Lake.LeanExe.fetch` (FetchM), its argument fixed
    pap fn lean_exe_fetch_pap(exe: Obj) -> Closure = "l_Lake_LeanExe_fetch" / 8;
    /// `IO.setRef` (`ST.Prim.Ref.set`, the runtime's `put`)
    fn st_ref_put(r: &Obj, v: Obj) -> Obj = "lean_st_ref_put";

    // The commands still compiled (CliM: the arguments and the options).
    /// `lake cache get`
    fn c_cache_get(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_get";
    /// `lake cache put`
    fn c_cache_put(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_put";
    /// `lake cache add`
    fn c_cache_add(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_add";
    /// `lake cache stage`
    fn c_cache_stage(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_stage";
    /// `lake cache unstage`
    fn c_cache_unstage(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_unstage";
    /// `lake cache put-staged`
    fn c_cache_put_staged(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_putStaged";
    /// `lake cache services`
    fn c_cache_services(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_services";
    /// `lake cache clean`
    fn c_cache_clean(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_cache_clean";
    /// `lake query-kind`
    fn c_query_kind(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_queryKind";
    /// `lake lint`
    fn c_lint(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_lint";
    /// The export half of `lake check`
    fn c_check_export(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_checkExport";
    /// `lake script run`
    fn c_script_run(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_script_run";
    /// `lake script doc`
    fn c_script_doc(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_script_doc";
    /// `lake script list`
    fn c_script_list(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_script_list";
    /// `lake reservoir-config`
    fn c_reservoir_config(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_reservoirConfig";
    /// `lake self-check`
    fn c_self_check(args: Obj, opts: Obj) -> Result<Obj, Obj> = "l___private_Lake_CLI_Main_0__Lake_lake_selfCheck";
}

lean_obj::global! {
    pub static SEARCH_PATH_REF: Obj = "l_Lean_searchPathRef";
}

/// A compiled `CliM PUnit` run on the state: its exit, its `CliError`, or its new state.
fn run_compiled(c: &mut Cli, f: fn(Obj, Obj) -> Result<Obj, Obj>) -> R<()> {
    let args = std::mem::replace(&mut c.args, Obj::boxed(0));
    let opts = std::mem::replace(&mut c.opts, Obj::boxed(0));
    match f(args, opts) {
        Err(rc) => Err(Halt::Exit(rc.unbox().expect("an exit code") as u32)),
        Ok(ex) => {
            let p = cli_ex(ex)?;
            // `((a, args), opts)`
            let (inner, opts) = (field(&p, 0).clone(), field(&p, 1).clone());
            c.args = field(&inner, 1).clone();
            c.opts = opts;
            Ok(())
        }
    }
}

// ----- `LakeOptions`

/// `Lake.LakeOptions.outLv opts` (private): `outLv?`, else the verbosity's minimum level.
fn out_lv(opts: &Obj) -> u8 {
    match opt(field(opts, lo::OUT_LV)) {
        Some(lv) => lv.unbox().expect("a LogLevel") as u8,
        None => crate::util::log::min_log_lv(byte(opts, lob::VERBOSITY)),
    }
}

/// A logger of the options' `LogConfig` (`LogConfig.getLogger`): entries from `min_lv` on
/// standard error.
fn stderr_logger(min_lv: u8, ansi: u8) -> Obj {
    Closure::from_fn(2, move |a| {
        crate::util::log::out_stream_log_entry(&Obj::boxed(1), &a[0], min_lv, ansi);
        Obj::boxed(0)
    })
    .into_obj()
}

impl Cli {
    /// A `LoggerIO` computation lifted (`CliStateM.runLoggerIO`): run with the options'
    /// logger, a failure an exit 1.
    fn logger_io<T>(&self, f: impl FnOnce(&Obj) -> Result<T, Obj>) -> R<T> {
        let lg = stderr_logger(out_lv(&self.opts), byte(&self.opts, lob::ANSI_MODE));
        f(&lg).map_err(|_| Halt::Exit(1))
    }

    /// A `LogIO` computation lifted (`CliStateM.runLogIO`, `LogIO.toBaseIO`): its log replayed
    /// (every entry when it failed or logged at the fail level), a failure an exit 1.
    fn log_io(&self, f: impl FnOnce(Obj) -> Obj) -> R<Obj> {
        let r = f(LArray::<Obj>::new().into_obj());
        let rc = r.ctor().expect("an EResult");
        let log = rc.field(1);
        let fail_lv = byte(&self.opts, lob::FAIL_LV);
        let failed = rc.tag() != 0 || fail_lv <= crate::util::log::log_max_lv(log);
        let lv = if failed { TRACE } else { out_lv(&self.opts) };
        let ansi = byte(&self.opts, lob::ANSI_MODE);
        for e in LArray::<Obj>::cast_ref(log).iter() {
            crate::util::log::out_stream_log_entry(&Obj::boxed(1), e, lv, ansi);
        }
        if failed {
            Err(Halt::Exit(1))
        } else {
            Ok(rc.field(0).clone())
        }
    }
}

/// `Lake.LakeOptions.getLeanInstall opts` (private).
fn get_lean_install(opts: &Obj) -> R<Obj> {
    match opt(field(opts, lo::LEAN_INSTALL)) {
        None => Err(Halt::Cli(Obj::boxed(26))),
        Some(l) => Ok(l.clone()),
    }
}

/// `Lake.LakeOptions.getLakeInstall opts` (private).
fn get_lake_install(opts: &Obj) -> R<Obj> {
    match opt(field(opts, lo::LAKE_INSTALL)) {
        None => Err(Halt::Cli(Obj::boxed(27))),
        Some(l) => Ok(l.clone()),
    }
}

/// `Lake.LakeOptions.getInstall opts` (private).
fn get_install(opts: &Obj) -> R<(Obj, Obj)> {
    Ok((get_lean_install(opts)?, get_lake_install(opts)?))
}

/// `Lake.LakeOptions.computeEnv opts` (private): an environment error is `invalidEnv msg`.
fn compute_env(opts: &Obj) -> R<Obj> {
    let lake = get_lake_install(opts)?;
    let lean = get_lean_install(opts)?;
    let elan = field(opts, lo::ELAN_INSTALL).clone();
    env_compute(lake, lean, elan, field(opts, lo::NO_CACHE))
        .map_err(|msg| Halt::Cli(Obj::new_ctor(29, [msg.into_obj()], 0).finish()))
}

/// `LakeOptions.mkLoadConfig` within a running port.
fn mk_load_config_in(opts: &Obj) -> R<Obj> {
    let root = FilePath::cast_ref(field(opts, lo::ROOT_DIR)).clone();
    let Some(ws_dir) = crate::util::io::resolve_path_q(root.clone()).get().cloned() else {
        // `missingRootDir rootDir` (constructor 30).
        return Err(Halt::Cli(Obj::new_ctor(30, [root.into_obj()], 0).finish()));
    };
    let args = LArray::from_vec(list_vec(field(opts, lo::ARGS)));
    let env = compute_env(opts)?;
    let ws = ws_dir.to_string().as_str().to_string();
    let rel_config = field(opts, lo::CONFIG_FILE).clone();
    // `pkgDir := wsDir / relPkgDir` (`.`), `configFile := pkgDir / relConfigFile`.
    let config_file = path(&join_rel(&ws, &path_str(&rel_config)));
    let fields = [
        env,
        some(args.into_obj()),
        ws_dir.clone().into_obj(),
        Nat::from_u64(0).into_obj(),
        Name::anonymous().into_obj(),
        path(".").into_obj(),
        ws_dir.into_obj(),
        rel_config,
        config_file.into_obj(),
        none(),
        crate::config::defaults::default_manifest_file().into_obj(),
        field(opts, lo::PACKAGE_OVERRIDES).clone(),
        field(opts, lo::CONFIG_OPTS).clone(),
        empty_options(),
        LString::new("").into_obj(),
        LString::new("").into_obj(),
    ];
    Ok(Obj::new_ctor(0, fields, 3)
        .u8(0, byte(opts, lob::RECONFIGURE))
        .u8(1, byte(opts, lob::UPDATE_DEPS))
        .u8(2, byte(opts, lob::UPDATE_TOOLCHAIN))
        .finish())
}

/// `Lean.Options.empty` (a `KVMap`, the structure of its `NameMap`).
fn empty_options() -> Obj {
    lean_calls::lean::data::options::EMPTY
        .get()
        .clone()
        .into_obj()
}

/// `Lake.LakeOptions.mkLoadConfig opts` (`EIO CliError`): the workspace directory resolved, the
/// environment computed.
pub fn lake_options_mk_load_config(opts: Obj) -> Result<Obj, Obj> {
    match mk_load_config_in(&opts) {
        Ok(cfg) => Ok(cfg),
        Err(Halt::Cli(e)) => Err(e),
        Err(Halt::Exit(_)) => unreachable!("mkLoadConfig only throws CLI errors"),
    }
}

/// `Lake.LakeOptions.mkBuildConfig opts out showSuccess outputsPackage?` (private).
fn mk_build_config(opts: &Obj, out: u8, show_success: bool, outputs_pkg: Option<&Obj>) -> Obj {
    let log_cfg = Obj::new_ctor(0, [Obj::boxed(usize::from(out))], 3)
        .u8(0, byte(opts, lob::FAIL_LV))
        .u8(1, out_lv(opts))
        .u8(2, byte(opts, lob::ANSI_MODE))
        .finish();
    let outputs_file = match (opt(field(opts, lo::OUTPUTS_FILE)), outputs_pkg) {
        (Some(f), Some(_)) => some(f.clone()),
        _ => none(),
    };
    let outputs_idx = match outputs_pkg {
        Some(p) => field(p, 0).clone(),
        None => Nat::from_u64(0).into_obj(),
    };
    let overrides = {
        use lean_containers::TreeMapExt;
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty().into_obj()
    };
    Obj::new_ctor(
        0,
        [log_cfg, outputs_file, outputs_idx, overrides, none()],
        6,
    )
    .u8(0, byte(opts, lob::OLD_MODE))
    .u8(1, byte(opts, lob::TRUST_HASH))
    .u8(2, byte(opts, lob::NO_BUILD))
    .u8(3, byte(opts, lob::FAIL_FAST))
    .u8(4, byte(opts, lob::VERBOSITY))
    .u8(5, u8::from(show_success))
    .finish()
}

/// `mkBuildConfig opts` with its defaults: standard error, no success line, no outputs.
fn build_config(opts: &Obj) -> Obj {
    mk_build_config(opts, 1, false, None)
}

lean_obj::import! {
    /// `Lake.BuildInfo.key`
    fn build_info_key(info: Obj) -> Obj = "l_Lake_BuildInfo_key";
    /// `Lake.BuildKey.toSimpleString`
    fn build_key_to_simple_string(key: Obj) -> LString = "l_Lake_BuildKey_toSimpleString";
    /// `FromJson ModuleHeader` (derived)
    fn module_header_from_json(j: lean_types::lean::data::json::basic::Json) -> Obj = "l_Lean_instFromJsonModuleHeader_fromJson";
}

// ----- Actions

/// `Lake.parseTemplateSpec spec` (private): the template named (any case), `std` when empty.
fn parse_template_spec(spec: &str) -> R<u8> {
    if spec.is_empty() {
        return Ok(0);
    }
    let r = init_template_of_string_q(&LString::new(&spec.to_ascii_lowercase()));
    match opt(&r) {
        Some(t) => Ok(t.unbox().expect("an InitTemplate") as u8),
        // `unknownTemplate spec` (constructor 9).
        None => Err(Halt::Cli(cli_error_1(9, spec))),
    }
}

/// `Lake.parseLangSpec spec` (private): the configuration language named (any case), TOML when
/// empty.
fn parse_lang_spec(spec: &str) -> R<u8> {
    if spec.is_empty() {
        return Ok(1);
    }
    let r = config_lang_of_string_q(&LString::new(&spec.to_ascii_lowercase()));
    match opt(&r) {
        Some(l) => Ok(l.unbox().expect("a ConfigLang") as u8),
        // `unknownConfigLang spec` (constructor 10).
        None => Err(Halt::Cli(cli_error_1(10, spec))),
    }
}

/// `Lake.parseTemplateLangSpec spec` (private): `<template>[.<language>]`; the defaults for any
/// other shape.
fn parse_template_lang_spec(spec: &str) -> R<(u8, u8)> {
    match spec.split('.').collect::<Vec<_>>().as_slice() {
        [tmp, lang] => Ok((parse_template_spec(tmp)?, parse_lang_spec(lang)?)),
        [tmp] => Ok((parse_template_spec(tmp)?, 1)),
        _ => Ok((0, 1)),
    }
}

// ----- Commands

impl Cli {
    /// `mkLoadConfig (← getThe LakeOptions)`.
    fn load_config(&self) -> R<Obj> {
        mk_load_config_in(&self.opts)
    }

    /// `loadWorkspace cfg`, lifted.
    fn load_workspace(&self, cfg: Obj) -> R<Obj> {
        self.logger_io(|lg| load_workspace(cfg, lg))
    }

    /// `loadPackage cfg`, lifted.
    fn load_package(&self, cfg: Obj) -> R<Obj> {
        self.log_io(|log| load_package(cfg, log))
    }
}

/// `ws.runBuild build cfg`, lifted.
fn run_build(ws: &Obj, build: Closure, cfg: Obj) -> R<Obj> {
    io(ws_run_build(
        Obj::boxed(0),
        ws.clone(),
        build.into_obj(),
        cfg,
    ))
}

/// `Lake.lake.cache.help` (private).
fn cache_help(c: &mut Cli) -> R<()> {
    let cmd = c.take_arg_d("");
    println(crate::cli::help::help_cache(&cmd).as_str())
}

/// `Lake.cacheCli cmd` (private).
fn cache_cli(c: &mut Cli, cmd: &str) -> R<()> {
    match cmd {
        "add" => run_compiled(c, c_cache_add),
        "get" => run_compiled(c, c_cache_get),
        "put" => run_compiled(c, c_cache_put),
        "stage" => run_compiled(c, c_cache_stage),
        "unstage" => run_compiled(c, c_cache_unstage),
        "put-staged" => run_compiled(c, c_cache_put_staged),
        "clean" => run_compiled(c, c_cache_clean),
        "services" => run_compiled(c, c_cache_services),
        "help" => cache_help(c),
        cmd => Err(unknown_command(cmd)),
    }
}

/// `Lake.lake.script.help` (private).
fn script_help(c: &mut Cli) -> R<()> {
    let cmd = c.take_arg_d("");
    println(crate::cli::help::help_script(&cmd).as_str())
}

/// `Lake.scriptCli cmd` (private).
fn script_cli(c: &mut Cli, cmd: &str) -> R<()> {
    match cmd {
        "list" => run_compiled(c, c_script_list),
        "run" => run_compiled(c, c_script_run),
        "doc" => run_compiled(c, c_script_doc),
        "help" => script_help(c),
        cmd => Err(unknown_command(cmd)),
    }
}

/// `Lake.lake.new` (private): a package in a new directory.
fn lake_new_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let name = take_arg(c, "package name")?;
    let spec = c.take_arg_d("");
    let (tmp, lang) = parse_template_lang_spec(spec.as_str())?;
    no_args_rem(c, |c| {
        let env = compute_env(&opts)?;
        let root = FilePath::cast_ref(field(&opts, lo::ROOT_DIR)).clone();
        let offline = byte(&opts, lob::OFFLINE) != 0;
        c.logger_io(|lg| lake_new(name, tmp, lang, env, root, offline, lg))
            .map(drop)
    })
}

/// `Lake.lake.init` (private): a package in the current directory.
fn lake_init_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let name = c.take_arg_d(".");
    let spec = c.take_arg_d("");
    let (tmp, lang) = parse_template_lang_spec(spec.as_str())?;
    no_args_rem(c, |c| {
        let env = compute_env(&opts)?;
        let root = FilePath::cast_ref(field(&opts, lo::ROOT_DIR)).clone();
        let offline = byte(&opts, lob::OFFLINE) != 0;
        c.logger_io(|lg| lake_init(name, tmp, lang, env, root, offline, lg))
            .map(drop)
    })
}

/// `Lake.lake.build` (private): the targets built, the results on standard output.
fn lake_build_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let config = c.load_config()?;
    let ws = c.load_workspace(config)?;
    // slean: the workspace offered to the native build (lean-patches/0071).
    if let Some(dir) = opt(field(&opts, lo::SLEAN_DESCRIBE)) {
        io(slean_describe(
            ws.clone(),
            FilePath::cast_ref(dir).clone(),
            none(),
        ))?;
    }
    let target_specs = str_list(&c.take_args());
    let specs = parse_target_specs(&ws, &target_specs).map_err(Halt::Cli)?;
    let spec_arr = LArray::<Obj>::cast_ref(&specs);
    if spec_arr.is_empty() && byte(&opts, lob::ALLOW_EMPTY) == 0 {
        log_warning(
            "no targets specified and no default targets configured\n  Note: This will be an error in a future version of Lake.\n  Hint: This warning (or error) can be suppressed with '--allow-empty'.",
        );
        if byte(&opts, lob::FAIL_LV) <= WARNING {
            return exit(1);
        }
    }
    for spec in spec_arr.iter() {
        if byte(spec, 0) == 0 {
            let key = build_info_key(field(spec, 0).clone());
            let key = build_key_to_simple_string(key);
            // `invalidBuildTarget key` (constructor 18).
            return Err(Halt::Cli(Obj::new_ctor(18, [key.into_obj()], 0).finish()));
        }
    }
    let outputs_pkg = match (
        opt(field(&opts, lo::OUTPUTS_FILE)),
        opt(field(&opts, lo::PACKAGE)),
    ) {
        (Some(_), Some(pkg)) => Some(cli_ex(parse_package_spec(
            &ws,
            LString::cast_ref(pkg).clone(),
        ))?),
        (Some(_), None) => Some(crate::config::workspace::root(&ws)),
        (None, Some(_)) => return error("`--package` requires `-o`"),
        (None, None) => None,
    };
    let cfg = mk_build_config(&opts, 0, true, outputs_pkg.as_ref());
    run_build(&ws, build_specs_pap(specs), cfg).map(drop)
}

/// `Lake.lake.checkBuild` (private): exit 0 when the package has default targets.
fn lake_check_build_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let cfg = c.load_config()?;
    let pkg = c.load_package(cfg)?;
    no_args_rem(c, |_| {
        exit(if LArray::<Obj>::cast_ref(field(&pkg, 17)).is_empty() {
            1
        } else {
            0
        })
    })
}

/// `Lake.lake.query` (private): the targets built, their results printed.
fn lake_query_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let config = c.load_config()?;
    let ws = c.load_workspace(config)?;
    let target_specs = str_list(&c.take_args());
    let specs = parse_target_specs(&ws, &target_specs).map_err(Halt::Cli)?;
    let fmt = Obj::boxed(usize::from(byte(&opts, lob::OUT_FORMAT)));
    let results = run_build(&ws, query_specs_pap(specs, fmt), build_config(&opts))?;
    for r in LArray::<LString>::cast_ref(&results).iter() {
        println(r.as_str())?;
    }
    Ok(())
}

/// `Lake.lake.resolveDeps` (private): the workspace loaded (its dependencies resolved).
fn lake_resolve_deps_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let config = c.load_config()?;
    no_args_rem(c, |c| c.load_workspace(config).map(drop))
}

/// `Lake.lake.update` (private): the named dependencies (all without names) updated.
fn lake_update_cmd(c: &mut Cli) -> R<()> {
    use lean_containers::TreeSetExt;
    process_options(c)?;
    let config = c.load_config()?;
    type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
    let mut to_update = NameSet::empty();
    for a in c.get_args() {
        let n = string_to_legal_or_simple_name(a);
        to_update = to_update.insert(lean_containers::name::quick_cmp, n);
    }
    c.logger_io(|lg| update_manifest(config, to_update.into_obj(), lg))
        .map(drop)
}

/// The archive of `lake pack`, `unpack`: the argument, else the root's build archive.
fn archive_file(file: Option<LString>, ws: &Obj) -> FilePath {
    match file {
        Some(f) => FilePath::mk(f),
        None => crate::config::package::build_archive_file(crate::config::workspace::root(ws)),
    }
}

/// `Lake.lake.pack` (private).
fn lake_pack_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let file = c.take_arg_q();
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let file = archive_file(file, &ws);
        let root = crate::config::workspace::root(&ws);
        c.log_io(|log| package_pack(root, file, log)).map(drop)
    })
}

/// `Lake.lake.unpack` (private).
fn lake_unpack_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let file = c.take_arg_q();
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let file = archive_file(file, &ws);
        let root = crate::config::workspace::root(&ws);
        c.log_io(|log| package_unpack(root, file, log)).map(drop)
    })
}

/// `Lake.lake.upload` (private).
fn lake_upload_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let tag = take_arg(c, "release tag")?;
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let root = crate::config::workspace::root(&ws);
        c.log_io(|log| package_upload_release(root, tag, log))
            .map(drop)
    })
}

/// `Lake.lake.cache` (private).
fn lake_cache_cmd(c: &mut Cli) -> R<()> {
    let Some(cmd) = c.take_arg_q() else {
        return Err(missing_command());
    };
    // Between `lake cache <cmd>` and its arguments.
    process_leading_options(c)?;
    if get_wants_help(c) {
        println(crate::cli::help::help_cache(&cmd).as_str())
    } else {
        cache_cli(c, cmd.as_str())
    }
}

/// `Lake.lake.setupFile` (private): the module setup of a file for the server.
fn lake_setup_file_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let load_config = c.load_config()?;
    let build_cfg = build_config(&opts);
    let file = take_arg(c, "file path")?;
    let header = c.take_arg_q();
    no_args_rem(c, |_| {
        let header = match header {
            None => none(),
            Some(h) => {
                let h = if h.as_str() == "-" {
                    // `(← IO.getStdin).getLine`: the stream's `getLine` (field 3).
                    let stdin = lean_calls::init::system::io::get_stdin();
                    let f = Closure::cast_ref(field(stdin.as_obj(), 3));
                    let r = decode_est_out(f.apply1(Obj::boxed(0))).map_err(IoError::from_obj);
                    io(r.map(LString::from_obj))?
                } else {
                    h
                };
                let parsed = crate::config::cache::json_parse(h.as_str()).and_then(|j| {
                    let r = module_header_from_json(j);
                    let rc = r.ctor().expect("an Except");
                    if rc.tag() == 0 {
                        Err(lstr(rc.field(0)).to_string())
                    } else {
                        Ok(rc.field(0).clone())
                    }
                });
                match parsed {
                    Ok(h) => some(h),
                    Err(e) => return error(&format!("failed to parse header JSON: {e}")),
                }
            }
        };
        // slean: the workspace also offered to the native build (lean-patches/0071).
        let describe = field(&opts, lo::SLEAN_DESCRIBE).clone();
        exit(setup_file(
            load_config,
            FilePath::mk(file),
            header,
            build_cfg,
            describe,
        ))
    })
}

/// `Lake.lake.test` (private): the root package's test driver run.
fn lake_test_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let cfg = c.load_config()?;
    let ws = c.load_workspace(cfg)?;
    no_args_rem(c, |_| {
        let root = crate::config::workspace::root(&ws);
        let ctx = mk_lake_context(&ws);
        let rc = io(package_test(
            root,
            field(&opts, lo::SUB_ARGS).clone(),
            build_config(&opts),
            &ctx,
        ))?;
        exit(rc)
    })
}

/// `Lake.lake.checkTest` (private): exit 0 when the package has a test driver.
fn lake_check_test_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let cfg = c.load_config()?;
    let pkg = c.load_package(cfg)?;
    no_args_rem(c, |_| {
        exit(if lstr(field(&pkg, 22)).is_empty() {
            1
        } else {
            0
        })
    })
}

/// `Lake.lake.checkLint` (private): exit 0 when the package has a lint driver or builtin lints.
fn lake_check_lint_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let cfg = c.load_config()?;
    let pkg = c.load_package(cfg)?;
    no_args_rem(c, |_| {
        // `config.builtinLint? == some true` (`PackageConfig` field 26).
        let builtin = opt(field(field(&pkg, 6), 26)).is_some_and(|b| b.unbox() == Some(1));
        let has_lint = !lstr(field(&pkg, 23)).is_empty() || builtin;
        exit(if has_lint { 0 } else { 1 })
    })
}

/// `Lake.lake.clean` (private): the build outputs of the named packages (all without names)
/// removed.
fn lake_clean_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let config = c.load_config()?;
    let ws = c.load_workspace(config)?;
    let pkg_specs = c.take_args();
    if pkg_specs.is_empty() {
        return io(ws_clean(&ws)).map(drop);
    }
    let mut pkgs = Vec::new();
    for spec in pkg_specs {
        let n = string_to_legal_or_simple_name(spec.clone());
        match opt(&ws_find_package_by_name_q(n, ws.clone())) {
            // `unknownPackage spec` (constructor 13).
            None => return Err(Halt::Cli(cli_error_1(13, spec.as_str()))),
            Some(p) => pkgs.push(p.clone()),
        }
    }
    for p in pkgs {
        io(package_clean(p))?;
    }
    Ok(())
}

/// `Lake.lake.shake` (private): the imports of the given modules (the default targets' roots
/// without any) minimized.
fn lake_shake_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let config = c.load_config()?;
    let ws = c.load_workspace(config)?;
    let mut mods: Vec<Obj> = c
        .take_args()
        .iter()
        .map(|a| to_name(a.as_str()).into_obj())
        .collect();
    if mods.is_empty() {
        mods = ws_default_target_roots(&ws).iter().cloned().collect();
    }
    if mods.is_empty() {
        return error("no modules specified and there are no applicable default targets");
    }
    let args = with_field(
        field(&opts, lo::SHAKE).clone(),
        shake::MODS,
        LArray::from_vec(mods).into_obj(),
    );
    if byte(&args, shake::FORCE) == 0 {
        let specs = parse_target_specs(&ws, &str_list(&[])).map_err(Halt::Cli)?;
        let up_to_date =
            ws_check_no_build(Obj::boxed(0), ws.clone(), build_specs_pap(specs).into_obj());
        if !up_to_date {
            return error(
                "there are out of date oleans; run `lake build` or fetch them from a cache first",
            );
        }
    }
    drop(st_ref_put(
        SEARCH_PATH_REF.get(),
        ws_augmented_lean_path(&ws),
    ));
    let rc = io(shake_run(args, ws_augmented_lean_src_path(&ws)))?;
    if rc != 0 {
        return exit(rc);
    }
    Ok(())
}

/// `Lake.lake.comparator` (private): a solution judged against a challenge (the workspace is
/// not loaded: its configuration runs code, which the sandbox contains).
fn lake_comparator_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    no_args_rem(c, |_| {
        let (lean, lake) = get_install(&opts)?;
        let cfg = mk_load_config_in(&opts)?;
        let ws_dir = FilePath::cast_ref(field(&cfg, 2)).clone();
        let rc = io(check_run_comparator(
            field(&opts, lo::COMPARATOR_CONFIG),
            field(&opts, lo::CHALLENGE_FROM_EXPORT).clone(),
            field(&opts, lo::SOLUTION_FROM_EXPORT).clone(),
            byte(&opts, lob::PARANOID) != 0,
            byte(&opts, lob::INADVISABLY_NO_SANDBOX) != 0,
            lean,
            &lake,
            ws_dir,
        ))?;
        exit(rc)
    })
}

/// `Lake.lake.check` (private): the project checked against external checkers (its export half
/// inside the sandbox, selected by `LAKE_CHECK_EXPORT`).
fn lake_check_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    if lean_calls::init::system::io::get_env(&LString::new("LAKE_CHECK_EXPORT"))
        .get()
        .is_some()
    {
        return run_compiled(c, c_check_export);
    }
    no_args_rem(c, |_| {
        let (lean, lake) = get_install(&opts)?;
        let cfg = mk_load_config_in(&opts)?;
        let ws_dir = FilePath::cast_ref(field(&cfg, 2)).clone();
        let rc = io(check_run_check(
            field(&opts, lo::CHECK_FROM_EXPORT).clone(),
            byte(&opts, lob::PARANOID) != 0,
            byte(&opts, lob::INADVISABLY_NO_SANDBOX) != 0,
            lean,
            &lake,
            ws_dir,
        ))?;
        exit(rc)
    })
}

/// `Lake.lake.script` (private).
fn lake_script_cmd(c: &mut Cli) -> R<()> {
    let Some(cmd) = c.take_arg_q() else {
        return Err(missing_command());
    };
    // Between `lake script <cmd>` and its arguments.
    process_leading_options(c)?;
    if get_wants_help(c) {
        println(crate::cli::help::help_script(&cmd).as_str())
    } else {
        script_cli(c, cmd.as_str())
    }
}

/// `Lake.lake.serve` (private): the Lean server for the workspace.
fn lake_serve_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let args = LArray::from_vec(list_vec(field(&opts, lo::SUB_ARGS)));
    let config = c.load_config()?;
    no_args_rem(c, |_| {
        let rc = io(serve(config, &args))?;
        exit(rc)
    })
}

/// `Lake.lake.env` (private): a command run in Lake's environment, or the environment printed.
fn lake_env_cmd(c: &mut Cli) -> R<()> {
    let config = c.load_config()?;
    let config_file = FilePath::cast_ref(field(&config, 8)).clone();
    let env = if config_file_exists(config_file) {
        let ws = c.load_workspace(config)?;
        ws_augmented_env_vars(ws)
    } else {
        env_vars(field(&config, 0).clone())
    };
    if let Some(cmd) = c.take_arg_q() {
        use lean_types::init::system::io::{
            SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
        };
        let args = LArray::from_vec(c.take_args());
        let stdio = StdioConfig::mk(Stdio::Inherit, Stdio::Inherit, Stdio::Inherit);
        let spawn = SpawnArgs::mk(
            stdio.clone(),
            cmd,
            args,
            LOption::none(),
            LArray::from_obj(env),
            true,
            false,
        );
        let child = io(lean_calls::init::system::io::spawn(spawn))?;
        let rc = io(lean_calls::init::system::io::child_wait(&stdio, &child))?;
        exit(rc)
    } else {
        for v in LArray::<Obj>::cast_ref(&env).iter() {
            let val = opt(field(v, 1)).map_or("", lstr);
            println(&format!("{}={val}", lstr(field(v, 0))))?;
        }
        exit(0)
    }
}

/// `Lake.lake.exe` (private): an executable built and run in Lake's environment.
fn lake_exe_cmd(c: &mut Cli) -> R<()> {
    let exe_spec = take_arg(c, "executable target")?;
    let args = LArray::from_vec(c.take_args());
    let opts = c.opts().clone();
    let config = c.load_config()?;
    let ws = c.load_workspace(config)?;
    let exe = cli_ex(parse_exe_target_spec(&ws, exe_spec))?;
    let exe_file = run_build(&ws, lean_exe_fetch_pap(exe), build_config(&opts))?;
    let ctx = mk_lake_context(&ws);
    let cmd = FilePath::cast_ref(&exe_file).to_string().clone();
    let rc = io(lake_env(cmd, args.into_obj(), &ctx))?;
    exit(rc)
}

/// `Lake.lake.samply` (private): an executable built and profiled with samply.
fn lake_samply_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let exe_spec = take_arg(c, "executable target")?;
    let config = c.load_config()?;
    let ws = c.load_workspace(config)?;
    let exe = cli_ex(parse_exe_target_spec(&ws, exe_spec))?;
    let cfg = with_field(build_config(&opts), 1, none());
    let exe_file = run_build(&ws, lean_exe_fetch_pap(exe), cfg)?;
    let binary = FilePath::cast_ref(&exe_file).to_string().clone();
    let passthrough = LArray::from_vec(list_vec(field(&opts, lo::SUB_ARGS)));
    let output = match opt(field(&opts, lo::OUTPUTS_FILE)) {
        Some(f) => some(FilePath::cast_ref(f).to_string().clone().into_obj()),
        None => none(),
    };
    let env = ws_augmented_env_vars(ws);
    io(samply_run(
        binary,
        passthrough.into_obj(),
        output,
        Nat::from_u64(3756).into_obj(),
        byte(&opts, lob::SAMPLY_RAW) != 0,
        byte(&opts, lob::SAMPLY_NO_SERVE) == 0,
        env,
    ))
    .map(drop)
}

/// `Lake.lake.lean` (private): a Lean file elaborated in the workspace's context.
fn lake_lean_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let file = take_arg(c, "Lean file")?;
    let opts = c.opts().clone();
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let args = LArray::from_vec(list_vec(field(&opts, lo::SUB_ARGS)));
        let rc = io(ws_eval_lean_file(
            ws,
            FilePath::mk(file),
            args.into_obj(),
            build_config(&opts),
        ))?;
        exit(rc)
    })
}

/// `Lake.lake.translateConfig` (private): the package configuration in another language (the
/// old file kept as `.bak` when no output file is given).
fn lake_translate_config_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let cfg = c.load_config()?;
    let lang_arg = take_arg(c, "configuration language")?;
    let lang = parse_lang_spec(lang_arg.as_str())?;
    let out_file = c.take_arg_q().map(FilePath::mk);
    no_args_rem(c, |c| {
        let pkg = c.load_package(cfg)?;
        let config_file = FilePath::cast_ref(field(&pkg, 7)).clone();
        let out = match &out_file {
            Some(f) => f.clone(),
            None => {
                let ext = config_lang_file_extension(lang);
                path(&with_extension(
                    config_file.to_string().as_str(),
                    ext.as_str(),
                ))
            }
        };
        if lean_calls::init::system::io::path_exists(&out) {
            // `outputConfigExists outFile` (constructor 25).
            return Err(Halt::Cli(Obj::new_ctor(25, [out.into_obj()], 0).finish()));
        }
        let contents = c.log_io(|log| package_mk_config_string(pkg.clone(), lang, log))?;
        io(lean_calls::init::system::io::write_file(
            &out,
            LString::cast_ref(&contents),
        ))?;
        if out_file.is_none() {
            let bak = path(&crate::config::module::add_extension(
                config_file.to_string().as_str(),
                "bak",
            ));
            io(lean_calls::init::system::io::rename(&config_file, &bak))?;
        }
        Ok(())
    })
}

/// `Lake.lake.versionTags` (private): the repository tags the package's `versionTags` match.
fn lake_version_tags_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let cfg = c.load_config()?;
    no_args_rem(c, |c| {
        let pkg = c.load_package(cfg)?;
        let dir = FilePath::cast_ref(field(&pkg, 4)).clone();
        let tags = git_repo_get_tags(dir);
        // `pkg.versionTags`: the configuration's (`PackageConfig` field 17).
        let pat = field(field(&pkg, 6), 17).clone();
        // `GitRepo.getTags`: a `List String`.
        for t in List::<LString>::cast_ref(&tags).iter() {
            if crate::config::pattern::pattern_matches(t.clone().into_obj(), pat.clone()) {
                println(t.as_str())?;
            }
        }
        Ok(())
    })
}

/// `Lake.lake.help` (private).
fn lake_help_cmd(c: &mut Cli) -> R<()> {
    let cmd = c.take_arg_d("");
    println(crate::cli::help::help(&cmd).as_str())
}

/// `Lake.lakeCli cmd` (private): the command's action.
fn lake_cli(c: &mut Cli, cmd: &str) -> R<()> {
    match cmd {
        "new" => lake_new_cmd(c),
        "init" => lake_init_cmd(c),
        "build" => lake_build_cmd(c),
        "check-build" => lake_check_build_cmd(c),
        "query" => lake_query_cmd(c),
        "query-kind" => run_compiled(c, c_query_kind),
        "update" | "upgrade" => lake_update_cmd(c),
        "resolve-deps" => lake_resolve_deps_cmd(c),
        "pack" => lake_pack_cmd(c),
        "unpack" => lake_unpack_cmd(c),
        "upload" => lake_upload_cmd(c),
        "cache" => lake_cache_cmd(c),
        "setup-file" => lake_setup_file_cmd(c),
        "test" => lake_test_cmd(c),
        "check-test" => lake_check_test_cmd(c),
        "lint" => run_compiled(c, c_lint),
        "check-lint" => lake_check_lint_cmd(c),
        "clean" => lake_clean_cmd(c),
        "shake" => lake_shake_cmd(c),
        "comparator" => lake_comparator_cmd(c),
        "check" => lake_check_cmd(c),
        "script" => lake_script_cmd(c),
        "scripts" => run_compiled(c, c_script_list),
        "run" => run_compiled(c, c_script_run),
        "serve" => lake_serve_cmd(c),
        "env" => lake_env_cmd(c),
        "exe" | "exec" => lake_exe_cmd(c),
        "samply" => lake_samply_cmd(c),
        "lean" => lake_lean_cmd(c),
        "translate-config" => lake_translate_config_cmd(c),
        "reservoir-config" => run_compiled(c, c_reservoir_config),
        "version-tags" => lake_version_tags_cmd(c),
        "self-check" => run_compiled(c, c_self_check),
        "help" => lake_help_cmd(c),
        // `unexpectedPlus` (constructor 8, no fields).
        cmd if cmd.starts_with('+') => Err(Halt::Cli(Obj::boxed(8))),
        cmd => Err(unknown_command(cmd)),
    }
}

/// `Lake.lake` (private): usage without arguments, the version for `--version`, else the
/// command (or its help) after the leading options.
fn lake(c: &mut Cli) -> R<()> {
    let args = c.get_args();
    if args.is_empty() {
        return println(crate::cli::help::usage().as_str());
    }
    if args.len() == 1 && args[0].as_str() == "--version" {
        return println(crate::cli::help::UI_VERSION_STRING.get().as_str());
    }
    // Between `lake` and the command.
    process_leading_options(c)?;
    if let Some(cmd) = c.take_arg_q() {
        // Between `lake <cmd>` and its arguments.
        process_leading_options(c)?;
        if get_wants_help(c) {
            println(crate::cli::help::help(&cmd).as_str())
        } else {
            lake_cli(c, cmd.as_str())
        }
    } else if get_wants_help(c) {
        println(crate::cli::help::usage().as_str())
    } else {
        Err(missing_command())
    }
}

/// The default `LakeOptions` with the arguments and the installations.
fn initial_options(args: Obj, elan: Obj, lean: Obj, lake: Obj) -> Obj {
    use lean_containers::TreeMapExt;
    let empty_arr = || LArray::<Obj>::new().into_obj();
    let name_map = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty();
    let shake_args = Obj::new_ctor(0, [empty_arr(), empty_arr(), none()], 9).finish();
    let lint_args = Obj::new_ctor(
        0,
        [
            empty_arr(),
            empty_arr(),
            empty_arr(),
            List::<FilePath>::nil().into_obj(),
        ],
        2,
    )
    .finish();
    let objs = [
        args,
        path(".").into_obj(),
        crate::config::defaults::default_config_file().into_obj(),
        elan,
        lean,
        lake,
        name_map.into_obj(),
        empty_arr(),
        List::<LString>::nil().into_obj(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        none(),
        Nat::from_u64(100).into_obj(),
        shake_args,
        none(),
        none(),
        none(),
        none(),
        none(),
        lint_args,
    ];
    Obj::new_ctor(0, objs, LAKE_OPTIONS_BYTES)
        .u8(lob::VERBOSITY, 1)
        .u8(lob::UPDATE_TOOLCHAIN, 1)
        .u8(lob::TRUST_HASH, 1)
        .u8(lob::FAIL_LV, ERROR)
        .finish()
}

/// `Lake.cli args` (`CliM.run lake`): the exit code; a CLI error is printed (`error`) with exit
/// code 1.
pub fn cli(args: List<LString>) -> u32 {
    let installs = find_install_q();
    let (elan, rest) = (field(&installs, 0).clone(), field(&installs, 1));
    let (lean, lake_install) = (field(rest, 0).clone(), field(rest, 1).clone());
    let args = args.into_obj();
    let opts = initial_options(args.clone(), elan, lean, lake_install);
    let mut c = Cli { args, opts };
    match lake(&mut c) {
        Ok(()) => 0,
        Err(Halt::Exit(rc)) => rc,
        Err(Halt::Cli(e)) => {
            let msg = crate::cli::error::cli_error_to_string(e);
            log_error(msg.as_str());
            1
        }
    }
}

/// `FilePath.withExtension p ext`: the file stem (up to its last `.`, unless that starts it)
/// with the extension, the path unchanged without a file name.
fn with_extension(p: &str, ext: &str) -> String {
    let Some(name) = crate::config::module::file_name(p) else {
        return p.to_string();
    };
    let stem = match name.rfind('.') {
        Some(i) if i > 0 => &name[..i],
        _ => name,
    };
    let f = if ext.is_empty() {
        stem.to_string()
    } else {
        format!("{stem}.{ext}")
    };
    match crate::config::module::parent(p) {
        None => f,
        Some(dir) => crate::config::module::join(&dir, &f),
    }
}

/// `String.toNat?`: decimal digits, `_` allowed between two of them.
fn string_to_nat_q(s: &str) -> Option<Nat> {
    let mut last_was_digit = false;
    for ch in s.chars() {
        if ch == '_' {
            if !last_was_digit {
                return None;
            }
            last_was_digit = false;
        } else if ch.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return None;
        }
    }
    if !last_was_digit {
        return None;
    }
    // Little-endian 64-bit limbs, multiplied by 10 and added to digit by digit.
    let mut limbs: Vec<u64> = vec![0];
    for d in s.bytes().filter(u8::is_ascii_digit) {
        let mut carry = u128::from(d - b'0');
        for l in limbs.iter_mut() {
            let v = u128::from(*l) * 10 + carry;
            *l = v as u64;
            carry = v >> 64;
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
    }
    Some(Nat::from_limbs(&limbs))
}
