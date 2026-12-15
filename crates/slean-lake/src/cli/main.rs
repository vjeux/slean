//! Port of Lake's `Lake.CLI.Main` (`src/lake/Lake/CLI/Main.lean`): the `lake` command line, its
//! options and commands. Lake code is not under a heartbeat budget.
//!
//! `CliM α` (`ArgsT (StateT LakeOptions (ExceptT CliError MainM))`) is compiled as a function of
//! the remaining arguments and the options returning `EST.Out.ok (Except.error e)` or
//! `EST.Out.ok (Except.ok ((a, args), opts))`, an exit an `EST.Out.error rc`. Here it is a [`Cli`]
//! (the arguments and the options, as Lean objects) and `Result<_, Halt>`. The module's
//! definitions are private, so only `cli` and `LakeOptions.mkLoadConfig` are entries; the rest
//! are Rust functions in the module's order.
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
    pub const BUILTIN_LINT: usize = 25;
    /// slean's `sleanDescribe?` (Rust-only Lake CLI option, appended past upstream `LakeOptions` fields).
    pub const SLEAN_DESCRIBE: usize = 26;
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
        let msg = slean_init::system::init::system::io_error::to_string(e);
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
    io(slean_init::system::init::system::io::stream_put_str_ln(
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
    slean_init::core_data::init::meta::defs::string_to_name(LString::new(s))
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
    pap fn build_specs_pap(specs: Obj) -> Closure = "l_Lake_buildSpecs___boxed" / 8;
    /// `Lake.querySpecs` (FetchM), its arguments fixed
    pap fn query_specs_pap(specs: Obj, fmt: Obj) -> Closure = "l_Lake_querySpecs___boxed" / 9;
    /// `Lake.LeanExe.fetch` (FetchM), its argument fixed
    pap fn lean_exe_fetch_pap(exe: Obj) -> Closure = "l_Lake_LeanExe_fetch___boxed" / 8;
    /// `IO.setRef` (`ST.Prim.Ref.set`, the runtime's `put`)
    fn st_ref_put(r: &Obj, v: Obj) -> Obj = "lean_st_ref_put";

    // The commands still compiled (CliM: the arguments and the options).
}

lean_obj::global! {
    pub static SEARCH_PATH_REF: Obj = "l_Lean_searchPathRef";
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

/// spec 031 FR26: whether a load run with [`recording_stderr_logger`] logged an entry (at any
/// level, printed or not: another verbosity would print it).
static LOAD_LOGGED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// [`stderr_logger`], recording in [`LOAD_LOGGED`] that it was given an entry.
fn recording_stderr_logger(min_lv: u8, ansi: u8) -> Obj {
    Closure::from_fn(2, move |a| {
        LOAD_LOGGED.store(true, std::sync::atomic::Ordering::Relaxed);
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
    slean_data::lean_globals::lean::data::options::EMPTY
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
        "add" => lake_cache_add_cmd(c),
        "get" => lake_cache_get_cmd(c),
        "put" => lake_cache_put_cmd(c),
        "stage" => lake_cache_stage_cmd(c),
        "unstage" => lake_cache_unstage_cmd(c),
        "put-staged" => lake_cache_put_staged_cmd(c),
        "clean" => lake_cache_clean_cmd(c),
        "services" => lake_cache_services_cmd(c),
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
        "list" => lake_script_list_cmd(c),
        "run" => lake_script_run_cmd(c),
        "doc" => lake_script_doc_cmd(c),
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
    // slean: the workspace offered to the native build, and whether its load logged anything
    // (spec 031 FR26: only a quiet load's description is recorded).
    let Some(dir) = opt(field(&opts, lo::SLEAN_DESCRIBE)).cloned() else {
        let ws = c.load_workspace(config)?;
        return lake_build_loaded(c, &opts, &ws);
    };
    let lg = recording_stderr_logger(out_lv(&c.opts), byte(&c.opts, lob::ANSI_MODE));
    let ws = load_workspace(config, &lg).map_err(|_| Halt::Exit(1))?;
    let quiet = !LOAD_LOGGED.load(std::sync::atomic::Ordering::Relaxed);
    io(crate::cli::serve::slean_describe(
        ws.clone(),
        FilePath::cast_ref(&dir).clone(),
        lean_types::Option::none(),
        quiet,
    ))?;
    lake_build_loaded(c, &opts, &ws)
}

/// `Lake.lake.build` once the workspace is loaded: its targets parsed and built.
fn lake_build_loaded(c: &mut Cli, opts: &Obj, ws: &Obj) -> R<()> {
    let (opts, ws) = (opts.clone(), ws.clone());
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
        // slean: the workspace also offered to the native build.
        let describe = field(&opts, lo::SLEAN_DESCRIBE).clone();
        exit(crate::cli::serve::setup_file(
            load_config,
            FilePath::mk(file),
            lean_types::Option::from_obj(header),
            build_cfg,
            lean_types::Option::from_obj(describe),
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
    let rc = io(crate::cli::shake::run(
        args,
        ws_augmented_lean_src_path(&ws),
    ))?;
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
            byte(&opts, lob::OUT_FORMAT) == 1,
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
        return lake_check_export_cmd(c);
    }
    no_args_rem(c, |_| {
        let (lean, lake) = get_install(&opts)?;
        let cfg = mk_load_config_in(&opts)?;
        let ws_dir = FilePath::cast_ref(field(&cfg, 2)).clone();
        let rc = io(check_run_check(
            field(&opts, lo::CHECK_FROM_EXPORT).clone(),
            byte(&opts, lob::PARANOID) != 0,
            byte(&opts, lob::INADVISABLY_NO_SANDBOX) != 0,
            byte(&opts, lob::OUT_FORMAT) == 1,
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
    let output = lean_types::Option::from_option(
        opt(field(&opts, lo::OUTPUTS_FILE)).map(|f| FilePath::cast_ref(f).to_string().clone()),
    );
    let env = LArray::from_obj(ws_augmented_env_vars(ws));
    io(crate::cli::samply::run(
        binary,
        passthrough,
        output,
        Nat::from_u64(3756),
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
        if slean_init::system::init::system::io::path_exists(&out) {
            // `outputConfigExists outFile` (constructor 25).
            return Err(Halt::Cli(Obj::new_ctor(25, [out.into_obj()], 0).finish()));
        }
        let contents = c.log_io(|log| package_mk_config_string(pkg.clone(), lang, log))?;
        io(slean_init::system::init::system::io::write_file(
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
        "query-kind" => lake_query_kind_cmd(c),
        "update" | "upgrade" => lake_update_cmd(c),
        "resolve-deps" => lake_resolve_deps_cmd(c),
        "pack" => lake_pack_cmd(c),
        "unpack" => lake_unpack_cmd(c),
        "upload" => lake_upload_cmd(c),
        "cache" => lake_cache_cmd(c),
        "setup-file" => lake_setup_file_cmd(c),
        "test" => lake_test_cmd(c),
        "check-test" => lake_check_test_cmd(c),
        "lint" => lake_lint_cmd(c),
        "check-lint" => lake_check_lint_cmd(c),
        "clean" => lake_clean_cmd(c),
        "shake" => lake_shake_cmd(c),
        "comparator" => lake_comparator_cmd(c),
        "check" => lake_check_cmd(c),
        "script" => lake_script_cmd(c),
        "scripts" => lake_script_list_cmd(c),
        "run" => lake_script_run_cmd(c),
        "serve" => lake_serve_cmd(c),
        "env" => lake_env_cmd(c),
        "exe" | "exec" => lake_exe_cmd(c),
        "samply" => lake_samply_cmd(c),
        "lean" => lake_lean_cmd(c),
        "translate-config" => lake_translate_config_cmd(c),
        "reservoir-config" => lake_reservoir_config_cmd(c),
        "version-tags" => lake_version_tags_cmd(c),
        "self-check" => lake_self_check_cmd(c),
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
        lint_args,
        none(),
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
    exit_code(lake(&mut c))
}

/// The exit code of a command's outcome, a CLI error logged first (as `Lake.cli` does).
fn exit_code(r: R<()>) -> u32 {
    match r {
        Ok(()) => 0,
        Err(Halt::Exit(rc)) => rc,
        Err(Halt::Cli(e)) => {
            let msg = crate::cli::error::cli_error_to_string(e);
            log_error(msg.as_str());
            1
        }
    }
}

// ----- `lake build` in a warm daemon (spec 030 FR19)

/// A `lake build` command line loaded by a warm daemon (spec 030 FR19): the workspace Lake's own
/// loader loaded, with the entries the load logged kept rather than printed, and the command
/// line's rest. The daemon either builds natively from [`DaemonLoad::description`] (the log
/// replayed first) or lets Lake's own `build` go on with the loaded workspace
/// ([`DaemonLoad::lake_runs`]), as the child of `--slean-describe` does (lean-patches/0071), so
/// that nothing is loaded twice.
pub struct DaemonLoad {
    c: Cli,
    opts: Obj,
    ws: Obj,
    log: Obj,
}

/// What a daemon's load of a command line came to.
pub enum DaemonOutcome {
    /// A `lake build` whose workspace loaded.
    Loaded(DaemonLoad),
    /// The command ended before or while its workspace loaded (an option or configuration error,
    /// a failed load), having printed what `lake` prints for it: its exit code.
    Exited(u32),
}

impl DaemonLoad {
    /// lean-patches/0071's description of the workspace (`sleanDescribe`'s JSON, without the
    /// files).
    pub fn description(&self) -> String {
        crate::cli::serve::slean_description(&self.ws, &LOption::none(), false)
            .as_str()
            .to_string()
    }

    /// Lake's probes of `libs` (each package's directory and the library's name; spec 031 FR20), as
    /// the child of `--slean-describe` answers them ([`crate::cli::serve::slean_probes`]).
    pub fn probe(&self, libs: &[(std::path::PathBuf, String)]) -> String {
        let req: String = libs
            .iter()
            .map(|(dir, lib)| format!("{}\t{lib}\n", dir.display()))
            .collect();
        crate::cli::serve::slean_probes(&self.ws, &req)
            .as_str()
            .to_string()
    }

    /// Prints the entries the load logged, as the cold `lake` printed them while it loaded (the
    /// options' level and ANSI mode).
    pub fn replay(&self) {
        let (lv, ansi) = (out_lv(&self.opts), byte(&self.opts, lob::ANSI_MODE));
        for e in LArray::<Obj>::cast_ref(&self.log).iter() {
            crate::util::log::out_stream_log_entry(&Obj::boxed(1), e, lv, ansi);
        }
        // Before anything the build prints.
        flush_lean_output();
    }

    /// The log replayed, then the rest of Lake's own `build` with the loaded workspace: its exit
    /// code.
    pub fn lake_runs(mut self) -> u32 {
        self.replay();
        let (opts, ws) = (self.opts.clone(), self.ws.clone());
        exit_code(lake_build_loaded(&mut self.c, &opts, &ws))
    }
}

/// Flushes Lean's standard output and error (`IO.FS.Stream.flush`), so that what Lean's streams
/// printed comes out before what is printed next, and before a warm daemon detaches its client's
/// output (spec 030 FR19).
pub fn flush_lean_output() {
    use lean_types::init::system::io::StreamApi;
    for stream in [
        lean_calls::init::system::io::get_stdout(),
        lean_calls::init::system::io::get_stderr(),
    ] {
        let _ = decode_est_out(Closure::cast_ref(stream.flush()).apply1(Obj::boxed(0)));
    }
}

lean_obj::import! {
    /// `ST.Prim.mkRef`.
    fn st_mk_ref_d(a: Obj) -> Obj = "lean_st_mk_ref";
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_d(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// A file's stamp: size, modification time and inode (`None` when it does not exist).
type Stamp = Option<(u64, i64, i64, u64)>;

fn stamps(paths: &[std::path::PathBuf]) -> Vec<Stamp> {
    paths
        .iter()
        .map(|p| {
            std::fs::metadata(p).ok().map(|m| {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::MetadataExt;
                    (m.len(), m.mtime(), m.mtime_nsec(), m.ino())
                }
                #[cfg(windows)]
                {
                    use std::os::windows::fs::MetadataExt;
                    (
                        m.file_size(),
                        m.last_write_time() as i64,
                        m.creation_time() as i64,
                        0,
                    )
                }
            })
        })
        .collect()
}

/// A workspace a warm daemon keeps between requests (spec 030 FR19): the request it was loaded
/// for (working directory and command line), the files its load read with their stamps, and
/// the workspace.
struct KeptLoad {
    request: String,
    inputs: Vec<std::path::PathBuf>,
    stamps: Vec<Stamp>,
    ws: Obj,
}

thread_local! {
    static KEPT: std::cell::RefCell<Option<KeptLoad>> = const { std::cell::RefCell::new(None) };
}

/// The working directory's configuration, manifest and toolchain files.
fn root_inputs() -> Vec<std::path::PathBuf> {
    let dir = std::env::current_dir().unwrap_or_default();
    [
        "lakefile.lean",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
    ]
    .iter()
    .map(|f| dir.join(f))
    .collect()
}

/// The files Lake's load of `ws` read: each package's configuration (`lakefile.lean` or
/// `lakefile.toml`), manifest, toolchain file and packages directory, and the configurations
/// Lake compiled (`.lake/config`); `None` when a `lakefile.lean` imports modules other than
/// Lean's and Lake's own, which Lake would recompile it after (the load is then not kept).
fn load_inputs(ws: &Obj) -> Option<Vec<std::path::PathBuf>> {
    let mut out = Vec::new();
    let packages = LArray::<Obj>::cast_ref(field(ws, 4));
    for pkg in packages.iter() {
        let dir = std::path::PathBuf::from(LString::cast_ref(field(pkg, 4)).as_str());
        for f in [
            "lakefile.lean",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            ".lake/packages",
        ] {
            out.push(dir.join(f));
        }
        // A dependency's repository: Lake's load checks its revision, remote and local changes
        // (`Lake.updateGitRepo`: `git rev-parse HEAD`, `git diff --exit-code HEAD`), so every file
        // of its working tree counts, but its build outputs.
        if !crate::config::package::is_root(pkg) {
            out.push(dir.clone());
            for f in [".git", ".git/HEAD", ".git/config", ".git/index"] {
                out.push(dir.join(f));
            }
            working_tree_files(&dir, &mut out);
        }
        if let Ok(text) = std::fs::read_to_string(dir.join("lakefile.lean")) {
            for line in text.lines() {
                if let Some(m) = line.trim().strip_prefix("import ") {
                    let root = m.trim().split('.').next().unwrap_or("");
                    if !matches!(root, "Lake" | "Lean" | "Init" | "Std") {
                        return None;
                    }
                }
            }
        }
    }
    // `LoadConfig.configDir`: `<root>/.lake/config/<package index>`.
    if let Some(root) = packages.get(0) {
        let config = std::path::PathBuf::from(LString::cast_ref(field(root, 4)).as_str())
            .join(".lake/config");
        out.push(config.clone());
        if let Ok(dirs) = std::fs::read_dir(&config) {
            let mut dirs: Vec<_> = dirs.flatten().map(|e| e.path()).collect();
            dirs.sort();
            for d in dirs {
                for f in ["lakefile.olean", "lakefile.olean.trace"] {
                    out.push(d.join(f));
                }
            }
        }
    }
    Some(out)
}

/// The files of the working tree at `dir`, but `.git`, `.lake` and `node_modules`, sorted.
fn working_tree_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<std::fs::DirEntry> = entries.flatten().collect();
    entries.sort_by_key(std::fs::DirEntry::file_name);
    for e in entries {
        let name = e.file_name();
        if name == ".git" || name == ".lake" || name == "node_modules" {
            continue;
        }
        match e.file_type() {
            Ok(t) if t.is_dir() => {
                out.push(e.path());
                working_tree_files(&e.path(), out);
            }
            Ok(_) => out.push(e.path()),
            Err(_) => {}
        }
    }
}

/// The workspace kept for `request`, if nothing its load read changed since.
fn kept_load(request: &str) -> Option<Obj> {
    KEPT.with(|k| {
        let k = k.borrow();
        let kept = k.as_ref()?;
        (kept.request == request && stamps(&kept.inputs) == kept.stamps).then(|| kept.ws.clone())
    })
}

/// Keeps the workspace `ws` just loaded for `request`, when its load logged nothing (a kept load
/// prints nothing when reused), read only the files [`load_inputs`] names, and the working
/// directory's files did not change while it loaded (`root_before`).
fn keep_load(request: &str, ws: &Obj, log: &Obj, root_before: Vec<Stamp>) {
    let inputs = load_inputs(ws).filter(|_| {
        LArray::<Obj>::cast_ref(log).is_empty() && stamps(&root_inputs()) == root_before
    });
    KEPT.with(|k| {
        *k.borrow_mut() = inputs.map(|inputs| KeptLoad {
            request: request.to_string(),
            stamps: stamps(&inputs),
            inputs,
            ws: ws.clone(),
        });
    });
}

/// Loads `lake <args>` for a warm daemon (spec 030 FR19) when it is a `build`, as `Lake.cli` and
/// `Lake.lake.build` do up to the load: the leading options, the command, its options, the load
/// configuration, then `loadWorkspace` with a logger that keeps the entries (an `IO.Ref` of a
/// `Log`). `Err` names why the daemon does not serve the command line; nothing was printed then.
pub fn load_for_daemon(args: &[String]) -> Result<DaemonOutcome, String> {
    if args.is_empty() || (args.len() == 1 && args[0] == "--version") {
        return Err("not a build".into());
    }
    let installs = find_install_q();
    let (elan, rest) = (field(&installs, 0).clone(), field(&installs, 1));
    let (lean, lake_install) = (field(rest, 0).clone(), field(rest, 1).clone());
    let largs: Vec<LString> = args.iter().map(|a| LString::new(a)).collect();
    let largs = str_list(&largs);
    let opts = initial_options(largs.clone(), elan, lean, lake_install);
    let mut c = Cli { args: largs, opts };
    // `lake`: the options between `lake` and the command, the command, those after it. An error
    // here is the cold `lake`'s too.
    if let Err(h) = process_leading_options(&mut c) {
        return Ok(DaemonOutcome::Exited(exit_code(Err(h))));
    }
    match c.take_arg_q() {
        Some(cmd) if cmd.as_str() == "build" => {}
        _ => return Err("not a build".into()),
    }
    if let Err(h) = process_leading_options(&mut c) {
        return Ok(DaemonOutcome::Exited(exit_code(Err(h))));
    }
    if get_wants_help(&c) {
        return Err("help".into());
    }
    // `Lake.lake.build` up to the load.
    if let Err(h) = process_options(&mut c) {
        return Ok(DaemonOutcome::Exited(exit_code(Err(h))));
    }
    let opts = c.opts().clone();
    if opt(field(&opts, lo::SLEAN_DESCRIBE)).is_some() {
        return Err("--slean-describe".into());
    }
    let config = match c.load_config() {
        Ok(cfg) => cfg,
        Err(h) => return Ok(DaemonOutcome::Exited(exit_code(Err(h)))),
    };
    // The workspace a previous request loaded, while nothing its load read changed.
    let request = format!(
        "{}\0{}",
        std::env::current_dir().unwrap_or_default().display(),
        args.join("\0")
    );
    if let Some(ws) = kept_load(&request) {
        let log = LArray::<Obj>::new().into_obj();
        return Ok(DaemonOutcome::Loaded(DaemonLoad { c, opts, ws, log }));
    }
    let root_before = stamps(&root_inputs());
    let log_ref = st_mk_ref_d(LArray::<Obj>::new().into_obj());
    let logger = Closure::from_fn_with(vec![log_ref.clone()], 2, |captured, a| {
        let r = &captured[0];
        let log = LArray::<Obj>::from_obj(st_ref_get_d(r));
        st_ref_put(r, log.push(a[0].clone()).into_obj());
        Obj::boxed(0)
    })
    .into_obj();
    let result = load_workspace(config, &logger);
    let log = st_ref_get_d(&log_ref);
    let load = DaemonLoad {
        c,
        opts,
        ws: Obj::boxed(0),
        log,
    };
    match result {
        Ok(ws) => {
            keep_load(&request, &ws, &load.log, root_before);
            Ok(DaemonOutcome::Loaded(DaemonLoad { ws, ..load }))
        }
        // `CliStateM.runLoggerIO`: the entries were printed as they came, the failure an exit 1.
        Err(_) => {
            load.replay();
            Ok(DaemonOutcome::Exited(1))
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

// ----- `lake self-check`

lean_obj::import! {
    /// `repr (i : ElanInstall)` (the derived instance's, precedence unused).
    fn repr_elan_install_prec(x: Obj, prec: &Nat) -> Obj = "l_Lake_instReprElanInstall_repr";
    /// `repr (i : LeanInstall)`.
    fn repr_lean_install_prec(x: Obj, prec: &Nat) -> Obj = "l_Lake_instReprLeanInstall_repr";
    /// `repr (i : LakeInstall)`.
    fn repr_lake_install_prec(x: Obj, prec: &Nat) -> Obj = "l_Lake_instReprLakeInstall_repr";
}

lean_obj::global! {
    pub static LEAN_GITHASH: LString = "l_Lean_githash";
}

/// `Format.pretty f` at the default width.
fn pretty(f: Obj) -> String {
    let f = lean_types::init::data::format::basic::Format::from_obj(f);
    let w = slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get();
    slean_init::core_data::init::data::format::basic::pretty(f, w, Nat::from_u64(0), Nat::from_u64(0))
        .as_str()
        .to_string()
}

/// `Lake.verifyLeanVersion leanInstall` (private): the installation's githash is Lake's.
fn verify_lean_version(lean_install: &Obj) -> R<()> {
    let gh = LString::cast_ref(field(lean_install, 1));
    let lean_gh = LEAN_GITHASH.get();
    if gh.as_str() != lean_gh.as_str() {
        return Err(Halt::Cli(
            Obj::new_ctor(28, [lean_gh.clone().into_obj(), gh.clone().into_obj()], 0).finish(),
        ));
    }
    Ok(())
}

/// `Lake.verifyInstall opts` (private): the detected installations, then the Lean version check.
fn verify_install(opts: &Obj) -> R<()> {
    let zero = Nat::from_u64(0);
    let elan = pretty(repr_elan_install_q(
        field(opts, lo::ELAN_INSTALL).clone(),
        &zero,
    ));
    println(&format!("Elan:\n{elan}"))?;
    let lean = pretty(repr_lean_install_q(
        field(opts, lo::LEAN_INSTALL).clone(),
        &zero,
    ));
    println(&format!("Lean:\n{lean}"))?;
    let lake = pretty(repr_lake_install_q(
        field(opts, lo::LAKE_INSTALL).clone(),
        &zero,
    ));
    println(&format!("Lake:\n{lake}"))?;
    let (lean_install, _) = get_install(opts)?;
    verify_lean_version(&lean_install)
}

/// `Lake.lake.selfCheck` (private).
fn lake_self_check_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    no_args_rem(c, |c| verify_install(&c.opts.clone()))
}

// ----- `lake script`

lean_obj::import! {
    /// `Lake.Script.run args script` run with `{opaqueWs := ws}` (a trivial structure: `ws`)
    fn script_run(args: List<LString>, script: Obj, ws: &Obj) -> Result<Obj, IoError> = "l_Lake_Script_run";
}

/// The entries of a `NameMap` (a `Std.TreeMap`) in order.
fn name_map_values(m: &Obj, out: &mut Vec<Obj>) {
    // `Impl.inner size k v l r`; `Impl.leaf` is a scalar.
    if let Some(c) = m.ctor() {
        name_map_values(c.field(3), out);
        out.push(c.field(2).clone());
        name_map_values(c.field(4), out);
    }
}

/// `Lake.parseScriptSpec ws spec` (private): `script` or `pkg/script`.
fn parse_script_spec(ws: &Obj, spec: &str) -> R<Obj> {
    let unknown = || Halt::Cli(cli_error_1(22, spec));
    let parts: Vec<&str> = spec.split('/').collect();
    match parts.as_slice() {
        [script_name] => {
            let n = string_to_legal_or_simple_name(LString::new(script_name));
            crate::config::config_target::workspace_find_script_q(&n, ws)
                .get()
                .cloned()
                .ok_or_else(unknown)
        }
        [pkg, script_name] => {
            let pkg = cli_ex(parse_package_spec(ws, LString::new(pkg)))?;
            let n = string_to_legal_or_simple_name(LString::new(script_name));
            // `pkg.scripts` (field 18)
            crate::config::config_target::name_map_get(field(&pkg, 18), &n)
                .cloned()
                .ok_or_else(unknown)
        }
        _ => Err(Halt::Cli(cli_error_1(24, spec))),
    }
}

/// `Lake.lake.script.list` (private): every package's scripts' names.
fn lake_script_list_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let cfg = c.load_config()?;
    no_args_rem(c, |c| {
        let ws = c.load_workspace(cfg)?;
        // `ws.packages` (field 4), each package's `scripts` (field 18)
        for pkg in LArray::<Obj>::cast_ref(field(&ws, 4)).iter() {
            let mut scripts = Vec::new();
            name_map_values(field(pkg, 18), &mut scripts);
            for s in scripts {
                println(lstr(field(&s, 0)))?;
            }
        }
        Ok(())
    })
}

/// `Lake.lake.script.run` (private): the named script (exiting with its code), else the root
/// package's default scripts.
fn lake_script_run_cmd(c: &mut Cli) -> R<()> {
    process_leading_options(c)?;
    let cfg = c.load_config()?;
    let ws = c.load_workspace(cfg)?;
    if let Some(spec) = c.take_arg_q() {
        let args = c.take_args();
        let script = parse_script_spec(&ws, spec.as_str())?;
        let rc = io(script_run(List::from_vec(args), script, &ws))?;
        return exit(rc.unbox().expect("an exit code") as u32);
    }
    // `ws.root.defaultScripts` (package field 19)
    let root = LArray::<Obj>::cast_ref(field(&ws, 4))
        .iter()
        .next()
        .expect("the root package")
        .clone();
    for script in LArray::<Obj>::cast_ref(field(&root, 19)).iter() {
        let rc = io(script_run(List::nil(), script.clone(), &ws))?;
        // `exitIfErrorCode`
        let rc = rc.unbox().expect("an exit code") as u32;
        if rc != 0 {
            return exit(rc);
        }
    }
    exit(0)
}

/// `Lake.lake.script.doc` (private): the script's documentation.
fn lake_script_doc_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let spec = take_arg(c, "script name")?;
    let cfg = c.load_config()?;
    no_args_rem(c, |c| {
        let ws = c.load_workspace(cfg)?;
        let script = parse_script_spec(&ws, spec.as_str())?;
        match opt(field(&script, 2)) {
            Some(doc) => println(lstr(doc)),
            None => Err(Halt::Cli(
                Obj::new_ctor(23, [field(&script, 0).clone()], 0).finish(),
            )),
        }
    })
}

// ----- `lake reservoir-config`

lean_obj::import! {
    /// `toJson (cfg : ReservoirConfig)` (the derived instance)
    fn reservoir_config_to_json(cfg: Obj) -> lean_types::lean::data::json::basic::Json = "l___private_Lake_CLI_Main_0__Lake_lake_instToJsonReservoirConfig_toJson";
}

/// `Lake.lake.ReservoirConfig.currentSchemaVersion` (private): `{major := 1}`.
pub fn reservoir_config_current_schema_version() -> Obj {
    let n = |v: u64| Nat::from_u64(v).into_obj();
    let core = Obj::new_ctor(0, [n(1), n(0), n(0)], 0).finish();
    Obj::new_ctor(0, [core, LString::new("").into_obj()], 0).finish()
}

/// `Lake.lake.reservoirConfig` (private): the package's Reservoir metadata as JSON.
fn lake_reservoir_config_cmd(c: &mut Cli) -> R<()> {
    use lean_calls::init::system::file_path::normalize;
    use lean_calls::init::system::io::path_exists;
    process_options(c)?;
    let cfg = c.load_config()?;
    // The target schema version (checked, not otherwise used).
    if let Some(ver) = c.take_arg_q() {
        let r = crate::util::version::std_ver_parse(ver).into_obj();
        let rc = r.ctor().expect("an Except");
        if rc.tag() == 0 {
            return error(&format!("invalid target version: {}", lstr(rc.field(0))));
        }
    }
    no_args_rem(c, |c| {
        let pkg = c.load_package(cfg)?;
        let dir = FilePath::cast_ref(field(&pkg, 4)).clone();
        let config = field(&pkg, 6);
        let repo_tags = git_repo_get_tags(dir.clone());
        // `pkg.licenseFiles`: the configuration's, normalized and under the package directory.
        let mut license_files = Vec::new();
        for f in LArray::<FilePath>::cast_ref(field(config, 22)).iter() {
            let f = normalize(f.clone());
            let f = crate::util::file_path::join_relative_port(dir.clone(), normalize(f));
            if path_exists(&crate::util::file_path::join_relative_port(
                dir.clone(),
                f.clone(),
            )) {
                license_files.push(f);
            }
        }
        // `pkg.readmeFile` exists: `pkg.relReadmeFile`.
        let rel_readme = normalize(FilePath::cast_ref(field(config, 23)).clone());
        let readme = if path_exists(&crate::util::file_path::join_relative_port(
            dir.clone(),
            rel_readme.clone(),
        )) {
            some(rel_readme.into_obj())
        } else {
            none()
        };
        let pat = field(config, 17).clone();
        let tags: Vec<LString> = List::<LString>::cast_ref(&repo_tags)
            .iter()
            .filter(|t| {
                crate::config::pattern::pattern_matches((*t).clone().into_obj(), pat.clone())
            })
            .cloned()
            .collect();
        let name = slean_init::core_data::init::data::to_string::name::name_to_string(
            Name::cast_ref(field(&pkg, 1)).clone(),
            true,
        );
        let rc = Obj::new_ctor(
            0,
            [
                name.into_obj(),
                field(config, 16).clone(),
                str_list(&tags),
                field(config, 18).clone(),
                field(config, 19).clone(),
                field(config, 20).clone(),
                // `platformIndependent`, the `LeanConfig`'s (field 10)
                field(field(config, 1), 10).clone(),
                field(config, 21).clone(),
                LArray::from_vec(license_files).into_obj(),
                readme,
                reservoir_config_current_schema_version(),
            ],
            1,
        )
        // `doIndex := pkg.reservoir`
        .u8(0, byte(config, crate::cli::main::pcb::RESERVOIR))
        .finish();
        let json = reservoir_config_to_json(rc);
        let s = slean_data::data::json::pretty(json, &Nat::from_u64(80));
        println(s.as_str())
    })
}

/// `PackageConfig`'s scalar bytes (after its 28 object fields).
mod pcb {
    /// `reservoir`
    pub const RESERVOIR: usize = 3;
}

// ----- `lake cache services`, `lake cache clean`

lean_obj::import! {
    /// `Lake.loadLakeConfig env` (`LogIO`)
    fn load_lake_config(env: Obj, log: Obj) -> Obj = "l_Lake_loadLakeConfig";
}

/// `Lake.lake.cache.services` (private): the configured cache services' names.
fn lake_cache_services_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    no_args_rem(c, |c| {
        let env = compute_env(&c.opts)?;
        let cfg = c.log_io(|log| load_lake_config(env, log))?;
        // `cfg.config.cache.services` (`cache` is a trivial structure)
        let services = field(field(&cfg, 0), 2);
        for s in LArray::<Obj>::cast_ref(services).iter() {
            println(lstr(field(s, 0)))?;
        }
        Ok(())
    })
}

/// `Lake.lake.cache.clean` (private): the workspace's (or else the system's) cache deleted.
fn lake_cache_clean_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        // `cfg.configFile` (field 8)
        let dir = if config_file_exists(FilePath::cast_ref(field(&cfg, 8)).clone()) {
            // `(← loadWorkspaceRoot cfg).lakeCache.dir` (field 2; `Cache` is a trivial structure)
            let ws = c.log_io(|log| load_workspace_root(cfg, log))?;
            field(&ws, 2).clone()
        } else if let Some(cache) = opt(field(field(&cfg, 0), 8)) {
            // `cfg.lakeEnv.lakeCache?`
            cache.clone()
        } else {
            return error(
                "no cache to delete; no workspace configuration found and no system cache detected",
            );
        };
        io(crate::util::io::remove_dir_all_if_exists(
            FilePath::cast_ref(&dir),
        ))
    })
}

// ----- `lake check` (export)

lean_obj::import! {
    /// `Lean.importModules imports opts trustLevel plugins leakEnv loadExts level arts`
    fn import_modules_raw(imports: Obj, opts: Obj, trust: u32, plugins: Obj, leak_env: u8, load_exts: u8, level: u8, arts: Obj) -> Result<Obj, IoError> = "l_Lean_importModules";
    /// `Lean.initSearchPath leanSysroot sp`
    fn init_search_path(sysroot: Obj, sp: Obj) -> Result<Obj, IoError> = "l_Lean_initSearchPath";
}

lean_obj::global! {
    pub static PACKAGE_DEFAULT_MODULES_FACET: Obj = "l_Lake_Package_defaultModulesFacet";
    pub static PACKAGE_KEYWORD: Obj = "l_Lake_Package_keyword";
}

/// `info.fetch` as a `FetchM` action: the recursive fetch applied to `info`.
fn build_info_fetch(info: Obj) -> Closure {
    let info = lean_obj::Shared::new(info);
    // `FetchM`: the fetch function, three contexts, the job state reference's context, the
    // state, and the world.
    Closure::from_fn(7, move |mut args| {
        let fetch = args.remove(0);
        let mut all = vec![info.get().clone()];
        all.extend(args);
        Closure::cast_ref(&fetch).apply(all)
    })
}

/// `Lake.lake.checkExport` (private): build the default targets, then export the root
/// package's default modules' environment.
fn lake_check_export_cmd(c: &mut Cli) -> R<()> {
    let opts = c.opts().clone();
    let cfg = c.load_config()?;
    let ws = c.load_workspace(cfg)?;
    let build_cfg = mk_build_config(&opts, 1, false, None);
    let specs = parse_target_specs(&ws, &str_list(&[])).map_err(Halt::Cli)?;
    run_build(&ws, build_specs_pap(specs), build_cfg.clone())?;
    // `ws.root.defaultModules.fetch`
    let root = crate::config::workspace::root(&ws);
    let key = Obj::new_ctor(1, [field(&root, 2).clone()], 0).finish();
    let info = Obj::new_ctor(
        1,
        [
            key,
            PACKAGE_KEYWORD.get().clone(),
            root.clone(),
            PACKAGE_DEFAULT_MODULES_FACET.get().clone(),
        ],
        0,
    )
    .finish();
    let mods = run_build(&ws, build_info_fetch(info), build_cfg)?;
    // `ws.lakeEnv.lean.sysroot`
    let sysroot = field(field(field(&ws, 0), 1), 0).clone();
    io(init_search_path(sysroot, ws_augmented_lean_path(&ws)))?;
    // `{module := mod.name}` for each module
    let imports: Vec<Obj> = LArray::<Obj>::cast_ref(&mods)
        .iter()
        .map(|m| {
            Obj::new_ctor(0, [field(m, 1).clone()], 3)
                .u8(0, 0)
                .u8(1, 1)
                .u8(2, 0)
                .finish()
        })
        .collect();
    let env = io(import_modules_raw(
        LArray::from_vec(imports).into_obj(),
        slean_data::lean_globals::lean::data::options::EMPTY
            .get()
            .clone()
            .into_obj(),
        0,
        LArray::<Obj>::new().into_obj(),
        0,
        0,
        2,
        Obj::boxed(1),
    ))?;
    // slean-leanexport's port by its Rust path (by its C symbol, the reference resolved only
    // where another call happened to link the crate)
    io(slean_leanexport::env::dump_env(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::Option::none(),
        lean_types::List::nil(),
    ))
    .map(drop)
}

// ----- `lake lint`

/// `toString n` of a name (escaped).
fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `Lake.lake.runBuiltinLint opts ws specifiedMods` (private): build the modules to lint (and
/// the checks modules) with the linters' options, then run the builtin linter.
fn run_builtin_lint(opts: &Obj, ws: &Obj, specified: Vec<Name>) -> R<u32> {
    let root = crate::config::workspace::root(ws);
    let mods: Vec<Name> = if specified.is_empty() {
        crate::config::config_target::package_default_target_roots(&root)
            .iter()
            .cloned()
            .collect()
    } else {
        specified
    };
    if mods.is_empty() {
        return error("no modules specified and there are no applicable default targets");
    }
    let args = field(opts, lo::BUILTIN_LINT);
    // `(ws.root.config.checks ++ args.checks)` without duplicates
    let mut checks: Vec<Name> = Vec::new();
    let all = LArray::<Name>::cast_ref(field(field(&root, 6), 27))
        .iter()
        .chain(LArray::<Name>::cast_ref(field(args, blint::CHECKS)).iter());
    for c in all {
        if !checks.contains(c) {
            checks.push(c.clone());
        }
    }
    for c in &checks {
        if crate::config::config_target::workspace_find_target_module_q(c.clone(), ws)
            .get()
            .is_none()
        {
            return error(&format!(
                "unknown checks module `{}`; it must be a module of a package in the workspace",
                name_string(c)
            ));
        }
    }
    let args = Obj::new_ctor(
        0,
        [
            field(args, blint::LINTER_OVERRIDES).clone(),
            LArray::from_vec(mods.clone()).into_obj(),
            LArray::from_vec(checks.clone()).into_obj(),
            ws_augmented_lean_src_path(ws),
        ],
        2,
    )
    .u8(0, byte(args, 0))
    .u8(1, byte(args, 1))
    .finish();
    // The checks modules are imported alongside each lint target: built as well.
    let build_mods: Vec<String> = mods
        .iter()
        .chain(checks.iter().filter(|c| !mods.contains(c)))
        .map(|m| format!("+{}", name_string(m)))
        .collect();
    let build_mods: Vec<LString> = build_mods.iter().map(|s| LString::new(s)).collect();
    let specs = parse_target_specs(ws, &str_list(&build_mods)).map_err(Halt::Cli)?;
    let lint_opts = crate::cli::builtin_lint::lean_opt_overrides(&args);
    // `lintOpts.values` (`LeanOptions` is a trivial structure): empty is a leaf.
    let mut overrides = Obj::boxed(1);
    if lint_opts.ctor().is_some() {
        for m in &mods {
            if let Some(module) =
                crate::config::config_target::workspace_find_target_module_q(m.clone(), ws).get()
            {
                // `mod.pkg.baseName` (`mod.lib.pkg`)
                let base = Name::cast_ref(field(field(field(module, 0), 0), 1)).clone();
                overrides = name_map_insert(overrides, base, lint_opts.clone());
            }
        }
    }
    // `{ mkBuildConfig opts with outLv := .error, leanOptOverrides := overrides }`
    let mut cfg = build_config(opts);
    {
        let mut c = cfg.make_mut().expect("a BuildConfig");
        let mut log = c.take(0);
        log.make_mut().expect("a LogConfig").set_u8(1, ERROR);
        c.set(0, log);
        c.set(3, overrides);
    }
    run_build(ws, build_specs_pap(specs), cfg)?;
    drop(st_ref_put(
        SEARCH_PATH_REF.get(),
        ws_augmented_lean_path(ws),
    ));
    io(crate::cli::builtin_lint::run(args))
}

/// `Lake.lake.lint` (private): the builtin linter and/or the root package's lint driver.
fn lake_lint_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let cfg = c.load_config()?;
    let ws = c.load_workspace(cfg)?;
    let root = crate::config::workspace::root(&ws);
    let has_driver = !lstr(field(&root, 23)).is_empty() && byte(&opts, lob::BUILTIN_ONLY) == 0;
    // `ws.root.config.builtinLint? == some true`
    let pkg_builtin = opt(field(field(&root, 6), 26)).and_then(|b| b.unbox()) == Some(1);
    let do_builtin = byte(&opts, lob::RUN_BUILTIN_LINT) != 0 || pkg_builtin;
    let mut exit_code: u32 = 0;
    if do_builtin {
        let mods: Vec<Name> = c
            .take_args()
            .into_iter()
            .map(lean_calls::init::meta::defs::string_to_name)
            .collect();
        exit_code = run_builtin_lint(&opts, &ws, mods)?;
    }
    if has_driver {
        let driver_code = no_args_rem(c, |_| {
            let sub_args = List::<LString>::cast_ref(field(&opts, lo::SUB_ARGS)).clone();
            io(crate::cli::actions::package_lint(
                root.clone(),
                sub_args,
                build_config(&opts),
                &ws,
            ))
        })?;
        if driver_code != 0 {
            exit_code = driver_code;
        }
    }
    if !(do_builtin || has_driver) {
        return error("no lint driver configured and builtin linting is disabled");
    }
    exit(exit_code)
}

// ----- `lake cache add`

lean_obj::import! {
    /// `Lake.CacheMap.load file platformIndependent` (`LogIO`)
    fn cache_map_load(file: Obj, platform_independent: Obj, log: Obj) -> Obj = "l_Lake_CacheMap_load___boxed";
    /// `Lake.Cache.writeMap cache scope map service? remoteScope? overwrite`
    fn cache_write_map(cache: Obj, scope: Obj, map: &Obj, service: Obj, remote_scope: Obj, overwrite: u8) -> Result<Obj, IoError> = "l_Lake_Cache_writeMap";
}

/// `Lake.lake.cache.serviceNotFound service configuredServices` (private).
fn service_not_found(service: &str, configured: &LArray<Obj>) -> String {
    let msg = format!("service `{service}` not found in system configuration");
    if configured.is_empty() {
        format!("{msg}; no services configured")
    } else {
        let mut msg = format!("{msg}; configured services:\n");
        for s in configured.iter() {
            msg.push_str(&format!("  {}", lstr(field(s, 0))));
        }
        msg
    }
}

/// `ws.findCacheService? service`: the Lake configuration's service of that name.
fn ws_find_cache_service(ws: &Obj, service: &str) -> Option<Obj> {
    let name = <Name as lean_types::init::prelude::NameApi>::str(
        <Name as lean_types::init::prelude::NameApi>::anonymous(),
        LString::new(service),
    );
    // `ws.lakeConfig.cacheServices` (fields 1, 3)
    crate::config::config_target::name_map_get(field(field(ws, 1), 3), &name).cloned()
}

/// `ws.lakeConfig.config.cache.services`.
fn ws_configured_services(ws: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(field(field(field(ws, 1), 0), 2))
}

/// `Lake.lake.cache.add` (private): a mappings file added to the local cache.
fn lake_cache_add_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let file = take_arg(c, "mappings")?;
    let opts = c.opts().clone();
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let pkg = match opt(field(&opts, lo::PACKAGE)) {
            Some(p) => cli_ex(parse_package_spec(&ws, LString::cast_ref(p).clone()))?,
            None => crate::config::workspace::root(&ws),
        };
        let local_scope = crate::config::package::cache_scope(pkg.clone());
        let scope = opt(field(&opts, lo::SCOPE)).cloned();
        let service = opt(field(&opts, lo::SERVICE)).map(|s| lstr(s).to_string());
        if scope.is_some() && service.is_none() {
            return error("`--scope` and `--repo` require `--service`");
        }
        let service_q = match &service {
            None => none(),
            Some(s) => {
                if ws_find_cache_service(&ws, s).is_none() {
                    return error(&service_not_found(s, ws_configured_services(&ws)));
                }
                // `CacheServiceName.ofString` (a trivial structure: the string)
                some(LString::new(s).into_obj())
            }
        };
        let file_obj = LString::new(file.as_str()).into_obj();
        let map = c.log_io(|log| cache_map_load(file_obj, Obj::boxed(0), log))?;
        let overwrite =
            opt(field(&opts, lo::OVERWRITE)).map_or(1, |b| b.unbox().unwrap_or(1) as u8);
        io(cache_write_map(
            field(&ws, 2).clone(),
            local_scope.into_obj(),
            &map,
            service_q,
            field(&opts, lo::SCOPE).clone(),
            overwrite,
        ))
        .map(drop)
    })
}

// ----- `lake cache put`

lean_obj::import! {
    /// `Lake.CacheService.withKey service key`
    fn cache_service_with_key(service: Obj, key: LString) -> Obj = "l_Lake_CacheService_withKey";
    /// `Lake.GitRepo.hasDiff repo` (BaseIO)
    fn git_repo_has_diff(repo: Obj) -> bool = "l_Lake_GitRepo_hasDiff";
    /// `Lake.GitRepo.getHeadRevision repo` (LogIO)
    fn git_repo_get_head_revision(repo: Obj, log: Obj) -> Obj = "l_Lake_GitRepo_getHeadRevision";
    /// `Lake.CacheMap.collectOutputDescrs map` (LogIO)
    fn cache_map_collect_output_descrs(map: Obj, log: Obj) -> Obj = "l_Lake_CacheMap_collectOutputDescrs";
    /// `Lake.CacheService.uploadArtifacts service descrs paths scope` (LoggerIO)
    fn cache_upload_artifacts(n: Nat, descrs: &Obj, paths: &Obj, service: Obj, scope: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_CacheService_uploadArtifacts";
    /// `Lake.CacheService.uploadRevisionOutputs service rev outputs scope platform toolchain` (LoggerIO)
    fn cache_upload_revision_outputs(rev: &Obj, outputs: Obj, service: Obj, scope: Obj, platform: &Obj, toolchain: &Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_CacheService_uploadRevisionOutputs";
}

/// A `LogIO` result lifted to `LoggerIO`: its entries replayed to the logger, its failure a
/// failure.
fn log_to_logger(lg: &Obj, r: Obj) -> Result<Obj, Obj> {
    let rc = r.ctor().expect("an EResult");
    for e in LArray::<Obj>::cast_ref(rc.field(1)).iter() {
        drop(Closure::cast_ref(lg).apply(vec![e.clone(), Obj::boxed(0)]));
    }
    if rc.tag() == 0 {
        Ok(rc.field(0).clone())
    } else {
        Err(Obj::boxed(0))
    }
}

/// `logEntry` at `LoggerIO`.
fn logger_log(lg: &Obj, level: u8, msg: &str) {
    drop(Closure::cast_ref(lg).apply(vec![log_entry(level, msg), Obj::boxed(0)]));
}

/// `Lake.lake.cache.computeUploadService.invalidEndpointConfig key? artifactEndpoint?
/// revisionEndpoint?` (private).
fn upload_invalid_endpoint_config(
    key: Option<&Obj>,
    art: Option<&Obj>,
    rev: Option<&Obj>,
) -> String {
    format!(
        "invalid endpoint configuration:\n  LAKE_CACHE_KEY is {}\n  LAKE_CACHE_ARTIFACT_ENDPOINT={}\n  LAKE_CACHE_REVISION_ENDPOINT={}\nTo upload, these environment variables must be set to non-empty strings.",
        if key.is_none() { "unset" } else { "set" },
        art.map_or("", lstr),
        rev.map_or("", lstr),
    )
}

/// `Lake.lake.cache.computeUploadService service? lakeEnv lakeCfg` (private): the service
/// named, else the one the environment configures, else the default upload service.
fn compute_upload_service(service: Option<&Obj>, lake_env: &Obj, lake_cfg: &Obj) -> R<Obj> {
    const NO_KEY: &str =
        "uploads require an authentication key configured through `LAKE_CACHE_KEY`";
    // `lakeEnv.cacheKey?`, `cacheArtifactEndpoint?`, `cacheRevisionEndpoint?`
    let key = opt(field(lake_env, 11));
    let art = opt(field(lake_env, 12));
    let rev = opt(field(lake_env, 13));
    if let Some(service) = service {
        let name = <Name as lean_types::init::prelude::NameApi>::str(
            <Name as lean_types::init::prelude::NameApi>::anonymous(),
            LString::cast_ref(service).clone(),
        );
        // `lakeCfg.cacheServices` (field 3)
        let Some(svc) = crate::config::config_target::name_map_get(field(lake_cfg, 3), &name)
        else {
            let configured = LArray::<Obj>::cast_ref(field(field(lake_cfg, 0), 2));
            return error(&service_not_found(lstr(service), configured));
        };
        let Some(key) = key else {
            return error(NO_KEY);
        };
        return Ok(cache_service_with_key(
            svc.clone(),
            LString::cast_ref(key).clone(),
        ));
    }
    match (key, art, rev) {
        (Some(key), Some(art), Some(rev)) => Ok(cache_upload_service(
            LString::cast_ref(key).clone(),
            LString::cast_ref(art).clone(),
            LString::cast_ref(rev).clone(),
        )),
        (key, None, None) => match opt(field(lake_cfg, 2)) {
            // `lakeCfg.defaultCacheUploadService?`
            Some(svc) => match key {
                Some(key) => Ok(cache_service_with_key(
                    svc.clone(),
                    LString::cast_ref(key).clone(),
                )),
                None => error(NO_KEY),
            },
            None => {
                error("no default upload service configured; the `--service` option must be set")
            }
        },
        (key, art, rev) => error(&upload_invalid_endpoint_config(key, art, rev)),
    }
}

/// `Lake.lake.cache.computePackageRev pkgDir` (private): the HEAD revision, warning when the
/// package has changes.
fn compute_package_rev(c: &mut Cli, pkg_dir: &FilePath) -> R<LString> {
    // `GitRepo.mk pkgDir` (a trivial structure)
    let repo = pkg_dir.clone().into_obj();
    if git_repo_has_diff(repo.clone()) {
        log_warning("package has changes; artifacts will be uploaded for the most recent commit");
        if byte(&c.opts, lob::FAIL_LV) <= WARNING {
            return exit(1);
        }
    }
    let rev = c.log_io(|log| git_repo_get_head_revision(repo, log))?;
    Ok(LString::cast_ref(&rev).clone())
}

/// `Lake.lake.cache.putCore rev outputs artDir service scope platform toolchain` (private,
/// `LoggerIO`): the mappings' artifacts uploaded, then the mappings.
#[allow(clippy::too_many_arguments)]
fn put_core(
    rev: &LString,
    outputs: &FilePath,
    art_dir: &FilePath,
    service: Obj,
    scope: Obj,
    platform: &Obj,
    toolchain: &Obj,
    lg: &Obj,
) -> Result<Obj, Obj> {
    let empty = || LArray::<Obj>::new().into_obj();
    let map = log_to_logger(
        lg,
        cache_map_load(outputs.clone().into_obj(), Obj::boxed(0), empty()),
    )?;
    let descrs = log_to_logger(lg, cache_map_collect_output_descrs(map, empty()))?;
    // `computeArtifactPaths descrs` (`throwIfLogs`: a missing artifact fails after all are
    // checked)
    let mut paths = Vec::new();
    let mut missing = false;
    for d in LArray::<Obj>::cast_ref(&descrs).iter() {
        let art = crate::util::file_path::join_relative_port(
            art_dir.clone(),
            crate::config::artifact::rel_path(d),
        );
        if !slean_init::system::init::system::io::path_exists(&art) {
            logger_log(
                lg,
                ERROR,
                &format!("artifact not found in cache: {}", art.to_string().as_str()),
            );
            missing = true;
        }
        paths.push(art.into_obj());
    }
    if missing {
        return Err(Obj::boxed(0));
    }
    let n = Nat::from_u64(LArray::<Obj>::cast_ref(&descrs).len() as u64);
    let paths = LArray::from_vec(paths).into_obj();
    cache_upload_artifacts(n, &descrs, &paths, service.clone(), scope.clone(), lg)?;
    // Mappings are uploaded after artifacts, so a download can assume the mappings' artifacts
    // exist.
    cache_upload_revision_outputs(
        &rev.clone().into_obj(),
        outputs.clone().into_obj(),
        service,
        scope,
        platform,
        toolchain,
        lg,
    )
}

lean_obj::global! {
    pub static CACHE_PLATFORM_NONE: Obj = "l_Lake_CachePlatform_none";
    pub static CACHE_PLATFORM_SYSTEM: Obj = "l_Lake_CachePlatform_system";
    pub static CACHE_TOOLCHAIN_NONE: Obj = "l_Lake_CacheToolchain_none";
}

/// `Lake.lake.cache.cacheToolchain pkg toolchain` (private): none for a package with a fixed
/// toolchain or a bootstrapping one.
fn cache_toolchain(pkg: &Obj, toolchain: Obj) -> Obj {
    let config = field(pkg, 6);
    // `fixedToolchain` (byte 6), `bootstrap` (byte 0)
    if byte(config, 6) != 0 || byte(config, 0) != 0 {
        CACHE_TOOLCHAIN_NONE.get().clone()
    } else {
        toolchain
    }
}

/// `Lake.lake.cache.cachePlatform pkg platform` (private): none for a platform-independent
/// package.
fn cache_platform(pkg: &Obj, platform: Obj) -> Obj {
    // `pkg.isPlatformIndependent`: the `LeanConfig`'s `platformIndependent == some true`
    let pi = opt(field(field(field(pkg, 6), 1), 10)).and_then(|b| b.unbox()) == Some(1);
    if pi {
        CACHE_PLATFORM_NONE.get().clone()
    } else {
        platform
    }
}

/// `Lake.lake.cache.put` (private): a mappings file's artifacts and the mappings uploaded for
/// the package's HEAD revision.
fn lake_cache_put_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let file = take_arg(c, "mappings")?;
    let opts = c.opts().clone();
    let Some(scope) = opt(field(&opts, lo::SCOPE)).cloned() else {
        return error("the `--scope` or `--repo` option must be set");
    };
    if opt(field(&opts, lo::REV)).is_some() {
        return error(
            "the `--rev` option is not supported for `cache put`; to upload artifacts for different revisions, use the staging workflow, e.g., `lake cache stage` and `lake cache put-staged`",
        );
    }
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let pkg = match opt(field(&opts, lo::PACKAGE)) {
            Some(p) => cli_ex(parse_package_spec(&ws, LString::cast_ref(p).clone()))?,
            None => crate::config::workspace::root(&ws),
        };
        let platform = opt(field(&opts, lo::PLATFORM))
            .cloned()
            .unwrap_or_else(|| CACHE_PLATFORM_SYSTEM.get().clone());
        let platform = cache_platform(&pkg, platform);
        // `ws.lakeEnv.cacheToolchain` (field 19)
        let toolchain = opt(field(&opts, lo::TOOLCHAIN))
            .cloned()
            .unwrap_or_else(|| field(field(&ws, 0), 19).clone());
        let toolchain = cache_toolchain(&pkg, toolchain);
        let service =
            compute_upload_service(opt(field(&opts, lo::SERVICE)), field(&ws, 0), field(&ws, 1))?;
        let rev = compute_package_rev(c, FilePath::cast_ref(field(&pkg, 4)))?;
        let art_dir = crate::config::cache::artifact_dir(field(&ws, 2).clone());
        let outputs = path(file.as_str());
        c.logger_io(|lg| {
            put_core(
                &rev, &outputs, &art_dir, service, scope, &platform, &toolchain, lg,
            )
        })
        .map(drop)
    })
}

// ----- `lake cache stage`, `unstage`, `put-staged`

/// `Lake.lake.cache.stagingOutputsFile` (private).
const STAGING_OUTPUTS_FILE: &str = "outputs.jsonl";

/// `IO.Error.noFileOrDirectory` (constructor 11).
fn is_no_file_or_directory(e: &IoError) -> bool {
    e.as_obj().ctor().map(|c| c.tag()) == Some(11)
}

/// `toString e` of an I/O error.
fn io_error_string(e: IoError) -> String {
    slean_init::system::init::system::io_error::to_string(e)
        .as_str()
        .to_string()
}

/// `Lake.lake.cache.stage` (private): a mappings file's artifacts copied from the cache to a
/// staging directory.
fn lake_cache_stage_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let mappings_file = path(take_arg(c, "mappings")?.as_str());
    let staging_dir = path(take_arg(c, "staging directory")?.as_str());
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let cache = if config_file_exists(FilePath::cast_ref(field(&cfg, 8)).clone()) {
            let ws = c.log_io(|log| load_workspace_root(cfg, log))?;
            field(&ws, 2).clone()
        } else if let Some(cache) = opt(field(field(&cfg, 0), 8)) {
            cache.clone()
        } else {
            return error("no workspace configuration found and no system cache detected");
        };
        let map =
            c.log_io(|log| cache_map_load(mappings_file.clone().into_obj(), Obj::boxed(0), log))?;
        let descrs = c.log_io(|log| cache_map_collect_output_descrs(map, log))?;
        io(slean_init::system::init::system::io::create_dir_all(
            staging_dir.clone(),
        ))?;
        let outputs = crate::util::file_path::join_relative_port(
            staging_dir.clone(),
            path(STAGING_OUTPUTS_FILE),
        );
        io(crate::util::io::copy_file(&mappings_file, &outputs))?;
        let overwrite = opt(field(&opts, lo::OVERWRITE)).map_or(false, |b| b.unbox() == Some(1));
        let art_dir = crate::config::cache::artifact_dir(cache);
        let mut ok = true;
        for d in LArray::<Obj>::cast_ref(&descrs).iter() {
            let rel = crate::config::artifact::rel_path(d);
            let cache_path =
                crate::util::file_path::join_relative_port(art_dir.clone(), rel.clone());
            let staging_path = crate::util::file_path::join_relative_port(staging_dir.clone(), rel);
            if !(overwrite || !slean_init::system::init::system::io::path_exists(&staging_path)) {
                continue;
            }
            match crate::util::io::copy_file(&cache_path, &staging_path) {
                Ok(()) => {}
                Err(e) if is_no_file_or_directory(&e) => {
                    log_error(&format!(
                        "artifact not found in cache: {}",
                        cache_path.to_string().as_str()
                    ));
                    ok = false;
                }
                Err(e) => {
                    log_error(&format!("failed to copy artifact: {}", io_error_string(e)));
                    ok = false;
                }
            }
        }
        if !ok {
            log_error("failed to copy all outputs to the staging directory");
            return exit(1);
        }
        Ok(())
    })
}

/// `Lake.lake.cache.unstage` (private): a staging directory's artifacts copied into the cache,
/// then its mappings written.
fn lake_cache_unstage_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let staging_dir = path(take_arg(c, "staging directory")?.as_str());
    let pkg_q = c.take_arg_q();
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let pkg = match pkg_q {
            Some(p) => cli_ex(parse_package_spec(&ws, p))?,
            None => crate::config::workspace::root(&ws),
        };
        let local_scope = crate::config::package::cache_scope(pkg);
        let scope = opt(field(&opts, lo::SCOPE)).cloned();
        let service = opt(field(&opts, lo::SERVICE)).map(|s| lstr(s).to_string());
        if scope.is_some() && service.is_none() {
            return error("`--scope` and `--repo` require `--service`");
        }
        let service_q = match &service {
            None => none(),
            Some(s) => {
                if ws_find_cache_service(&ws, s).is_none() {
                    return error(&service_not_found(s, ws_configured_services(&ws)));
                }
                // `CacheServiceName.ofString` (a trivial structure: the string)
                some(LString::new(s).into_obj())
            }
        };
        let outputs = crate::util::file_path::join_relative_port(
            staging_dir.clone(),
            path(STAGING_OUTPUTS_FILE),
        );
        let map = c.log_io(|log| cache_map_load(outputs.into_obj(), Obj::boxed(0), log))?;
        let descrs = c.log_io(|log| cache_map_collect_output_descrs(map.clone(), log))?;
        let art_dir = crate::config::cache::artifact_dir(field(&ws, 2).clone());
        io(slean_init::system::init::system::io::create_dir_all(
            art_dir.clone(),
        ))?;
        let overwrite = opt(field(&opts, lo::OVERWRITE)).map_or(false, |b| b.unbox() == Some(1));
        let mut ok = true;
        for d in LArray::<Obj>::cast_ref(&descrs).iter() {
            let rel = crate::config::artifact::rel_path(d);
            let cache_path =
                crate::util::file_path::join_relative_port(art_dir.clone(), rel.clone());
            let staging_path = crate::util::file_path::join_relative_port(staging_dir.clone(), rel);
            if slean_init::system::init::system::io::path_exists(&cache_path) {
                if overwrite {
                    // Cache artifacts are read-only: the old artifact is deleted first.
                    io(lean_calls::init::system::io::remove_file(&cache_path))?;
                } else {
                    continue;
                }
            }
            match crate::util::io::copy_file(&staging_path, &cache_path) {
                Ok(()) => {}
                Err(e) if is_no_file_or_directory(&e) => {
                    log_error(&format!(
                        "output artifact not found in staging directory: {}",
                        staging_path.to_string().as_str()
                    ));
                    ok = false;
                }
                Err(e) => {
                    log_error(&format!("failed to copy artifact: {}", io_error_string(e)));
                    ok = false;
                }
            }
        }
        if !ok {
            log_error("failed to copy all outputs to the staging directory");
            return exit(1);
        }
        io(cache_write_map(
            field(&ws, 2).clone(),
            local_scope.into_obj(),
            &map,
            service_q,
            field(&opts, lo::SCOPE).clone(),
            u8::from(overwrite),
        ))
        .map(drop)
    })
}

/// `Lake.lake.cache.putStaged` (private): a staging directory's artifacts and mappings uploaded
/// for a revision.
fn lake_cache_put_staged_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let staging_dir = path(take_arg(c, "staging directory")?.as_str());
    let Some(rev) = opt(field(&opts, lo::REV)).cloned() else {
        return error("the `--rev` option must be set");
    };
    let Some(scope) = opt(field(&opts, lo::SCOPE)).cloned() else {
        return error("the `--scope` or `--repo` option must be set");
    };
    if opt(field(&opts, lo::PACKAGE)).is_some() {
        return error("the `--package` option does nothing for `cache put-staged`");
    }
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let lake_env = field(&cfg, 0).clone();
        let lake_cfg = c.log_io(|log| load_lake_config(lake_env.clone(), log))?;
        let platform = opt(field(&opts, lo::PLATFORM))
            .cloned()
            .unwrap_or_else(|| CACHE_PLATFORM_NONE.get().clone());
        let toolchain = opt(field(&opts, lo::TOOLCHAIN))
            .cloned()
            .unwrap_or_else(|| CACHE_TOOLCHAIN_NONE.get().clone());
        let service = compute_upload_service(opt(field(&opts, lo::SERVICE)), &lake_env, &lake_cfg)?;
        let outputs = crate::util::file_path::join_relative_port(
            staging_dir.clone(),
            path(STAGING_OUTPUTS_FILE),
        );
        let rev = LString::cast_ref(&rev).clone();
        c.logger_io(|lg| {
            put_core(
                &rev,
                &outputs,
                &staging_dir,
                service,
                scope,
                &platform,
                &toolchain,
                lg,
            )
        })
        .map(drop)
    })
}

// ----- `lake cache get`

lean_obj::import! {
    /// `Lake.Workspace.defaultCacheService`
    fn ws_default_cache_service(ws: &Obj) -> Obj = "l_Lake_Workspace_defaultCacheService";
    /// `Lake.Workspace.cacheToolchain`
    fn ws_cache_toolchain(ws: &Obj) -> Obj = "l_Lake_Workspace_cacheToolchain";
    /// `Lake.CacheService.name?`
    fn cache_service_name_q(service: &Obj) -> Obj = "l_Lake_CacheService_name_x3f";
    /// `Lake.CacheService.isReservoir`
    fn cache_service_is_reservoir(service: &Obj) -> bool = "l_Lake_CacheService_isReservoir";
    /// `Lake.CacheServiceScope.isRepo`
    fn cache_scope_is_repo(scope: &Obj) -> bool = "l_Lake_CacheServiceScope_isRepo";
    /// `Lake.CacheServiceScope.toString`
    fn cache_scope_to_string(scope: &Obj) -> LString = "l_Lake_CacheServiceScope_toString";
    /// `Lake.CacheService.downloadArtifacts descrs cache service scope force` (LoggerIO)
    fn cache_download_artifacts(descrs: &Obj, cache: Obj, service: Obj, scope: Obj, force: bool, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_CacheService_downloadArtifacts";
    /// `Lake.CacheService.downloadRevisionOutputs? rev cache service localScope remoteScope
    /// platform toolchain force` (LoggerIO)
    fn cache_download_revision_outputs_q(rev: LString, cache: Obj, service: Obj, local_scope: LString, remote_scope: Obj, platform: &Obj, toolchain: &Obj, force: bool, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_CacheService_downloadRevisionOutputs_x3f";
    /// `Lake.GitRepo.resolveRevision rev repo` (LogIO)
    fn git_repo_resolve_revision(rev: LString, repo: Obj, log: Obj) -> Obj = "l_Lake_GitRepo_resolveRevision";
    /// `Lake.GitRepo.getHeadRevisions repo n` (LogIO)
    fn git_repo_get_head_revisions(repo: Obj, n: Nat, log: Obj) -> Obj = "l_Lake_GitRepo_getHeadRevisions";
    /// `Lake.Package.prettyName`
    fn package_pretty_name(pkg: Obj) -> LString = "l_Lake_Package_prettyName";
    /// `Lake.Package.reservoirScope?`
    fn package_reservoir_scope_q(pkg: Obj) -> Obj = "l_Lake_Package_reservoirScope_x3f";
}

/// `Lake.lake.cache.endpointDeprecation` (private).
const ENDPOINT_DEPRECATION: &str =
    "configuring the cache service via environment variables is deprecated; use --service instead";

/// `Lake.lake.cache.get.invalidEndpointConfig artifactEndpoint revisionEndpoint` (private).
fn get_invalid_endpoint_config(art: &str, rev: &str) -> String {
    format!(
        "invalid endpoint configuration:\n  LAKE_CACHE_ARTIFACT_ENDPOINT={art}\n  LAKE_CACHE_REVISION_ENDPOINT={rev}\nTo use `cache get` with a custom endpoint, both environment variables must be set to non-empty strings. To use Reservoir, neither should be set."
    )
}

/// `error msg` at `LoggerIO`: the message logged, then a failure.
fn logger_error<T>(lg: &Obj, msg: &str) -> Result<T, Obj> {
    logger_log(lg, ERROR, msg);
    Err(Obj::boxed(0))
}

/// An I/O action at `LoggerIO`: its error logged, then a failure.
fn logger_io_ex<T>(lg: &Obj, r: Result<T, IoError>) -> Result<T, Obj> {
    r.or_else(|e| logger_error(lg, &io_error_string(e)))
}

/// `Lake.lake.cache.get.fetchOutputs cache service pkg remoteScope opts platform toolchain
/// overwrite` (private, `LoggerIO`): the package's outputs for its revision (or the latest of
/// its recent revisions with outputs) downloaded.
#[allow(clippy::too_many_arguments)]
fn fetch_outputs(
    cache: &Obj,
    service: &Obj,
    pkg: &Obj,
    remote_scope: &Obj,
    opts: &Obj,
    platform: Obj,
    toolchain: Obj,
    overwrite: bool,
    lg: &Obj,
) -> Result<Obj, Obj> {
    let empty = || LArray::<Obj>::new().into_obj();
    let platform = cache_platform(pkg, platform);
    let toolchain = cache_toolchain(pkg, toolchain);
    let force = byte(opts, lob::FORCE_DOWNLOAD) != 0;
    // `GitRepo.mk pkg.dir`
    let repo = field(pkg, 4).clone();
    let download = |rev: LString| {
        cache_download_revision_outputs_q(
            rev,
            cache.clone(),
            service.clone(),
            crate::config::package::cache_scope(pkg.clone()),
            remote_scope.clone(),
            &platform,
            &toolchain,
            force,
            lg,
        )
    };
    let scope_str = cache_scope_to_string(remote_scope);
    let map = if let Some(rev) = opt(field(opts, lo::REV)) {
        let rev = log_to_logger(
            lg,
            git_repo_resolve_revision(LString::cast_ref(rev).clone(), repo, empty()),
        )?;
        let rev = LString::cast_ref(&rev).clone();
        match opt(&download(rev.clone())?) {
            Some(m) => m.clone(),
            None => {
                return logger_error(
                    lg,
                    &format!(
                        "{}: outputs not found for revision {}",
                        scope_str.as_str(),
                        rev.as_str()
                    ),
                );
            }
        }
    } else {
        if git_repo_has_diff(repo.clone()) {
            logger_log(
                lg,
                WARNING,
                &format!(
                    "{}: package has changes; only artifacts for committed code will be downloaded",
                    package_pretty_name(pkg.clone()).as_str()
                ),
            );
            if byte(opts, lob::FAIL_LV) <= WARNING {
                return Err(Obj::boxed(0));
            }
        }
        let n = Nat::cast_ref(field(opts, lo::MAX_REVS)).clone();
        let revs = log_to_logger(lg, git_repo_get_head_revisions(repo, n.clone(), empty()))?;
        let revs = LArray::<LString>::cast_ref(&revs).clone();
        let mut found = None;
        for rev in revs.iter() {
            if let Some(m) = opt(&download(rev.clone())?) {
                found = Some(m.clone());
                break;
            }
        }
        match found {
            Some(m) => m,
            None => {
                let n64 = n.to_u64();
                let revisions = if n64 == Some(0) || n64.is_some_and(|n| (revs.len() as u64) < n) {
                    "for any revision".to_string()
                } else {
                    format!("in {} revisions from HEAD", n)
                };
                return logger_error(
                    lg,
                    &format!("{}: no outputs found {revisions}", scope_str.as_str()),
                );
            }
        }
    };
    logger_io_ex(
        lg,
        cache_write_map(
            cache.clone(),
            crate::config::package::cache_scope(pkg.clone()).into_obj(),
            &map,
            cache_service_name_q(service),
            some(remote_scope.clone()),
            u8::from(overwrite),
        ),
    )?;
    if byte(opts, lob::MAPPINGS_ONLY) == 0 {
        let descrs = log_to_logger(lg, cache_map_collect_output_descrs(map, empty()))?;
        cache_download_artifacts(
            &descrs,
            cache.clone(),
            service.clone(),
            remote_scope.clone(),
            force,
            lg,
        )?;
    }
    Ok(Obj::boxed(0))
}

/// `ws.findCacheService? service` or the not-found error (in either monad's error).
fn find_service_or_msg(ws: &Obj, service: &str) -> Result<Obj, String> {
    ws_find_cache_service(ws, service)
        .ok_or_else(|| service_not_found(service, ws_configured_services(ws)))
}

/// `Lake.lake.cache.get` (private): artifacts downloaded for a mappings file, or for the
/// package's (or every Reservoir dependency's) revision.
fn lake_cache_get_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let mappings = c.take_arg_q();
    no_args_rem(c, |c| {
        let cfg = c.load_config()?;
        let ws = c.load_workspace(cfg)?;
        let cache = field(&ws, 2).clone();
        let overwrite = opt(field(&opts, lo::OVERWRITE)).map_or(true, |b| b.unbox() == Some(1));
        if !overwrite {
            // Artifacts of skipped mappings with `--no-overwrite` cannot be cleanly handled.
            return error("`--no-overwrite` is not supported for `cache get`");
        }
        let pkg_q = match opt(field(&opts, lo::PACKAGE)) {
            Some(p) => Some(cli_ex(parse_package_spec(
                &ws,
                LString::cast_ref(p).clone(),
            ))?),
            None => None,
        };
        let lake_env = field(&ws, 0).clone();
        let fail_on_warning = byte(&opts, lob::FAIL_LV) <= WARNING;
        let force = byte(&opts, lob::FORCE_DOWNLOAD) != 0;
        if let Some(file) = mappings {
            return c
                .logger_io(|lg| {
                    if byte(&opts, lob::MAPPINGS_ONLY) != 0 {
                        return logger_error(
                            lg,
                            "`--mappings-only` is not supported with a mappings file; use `lake cache add` instead",
                        );
                    }
                    if opt(field(&opts, lo::REV)).is_some() {
                        logger_log(lg, WARNING, "the `--rev` option does nothing for `cache get` with a mappings file");
                        if fail_on_warning {
                            return Err(Obj::boxed(0));
                        }
                    }
                    if opt(field(&opts, lo::PLATFORM)).is_some() || opt(field(&opts, lo::TOOLCHAIN)).is_some() {
                        logger_log(
                            lg,
                            WARNING,
                            "the `--platform` and `--toolchain` options do nothing for `cache get` with a mappings file",
                        );
                        if fail_on_warning {
                            return Err(Obj::boxed(0));
                        }
                    }
                    let Some(remote_scope) = opt(field(&opts, lo::SCOPE)).cloned() else {
                        return logger_error(
                            lg,
                            "to use `cache get` with a mappings file, `--scope` or `--repo` must be set",
                        );
                    };
                    let service = if let Some(s) = opt(field(&opts, lo::SERVICE)) {
                        match find_service_or_msg(&ws, lstr(s)) {
                            Ok(s) => s,
                            Err(msg) => return logger_error(lg, &msg),
                        }
                    } else if let Some(art) = opt(field(&lake_env, 12)) {
                        logger_log(lg, WARNING, ENDPOINT_DEPRECATION);
                        // `ws.lakeEnv.cacheService?` (field 14)
                        cache_download_arts_service(LString::cast_ref(art).clone(), field(&lake_env, 14).clone())
                    } else {
                        ws_default_cache_service(&ws)
                    };
                    let map = log_to_logger(
                        lg,
                        cache_map_load(path(file.as_str()).into_obj(), Obj::boxed(0), LArray::<Obj>::new().into_obj()),
                    )?;
                    let local_scope = match &pkg_q {
                        Some(p) => crate::config::package::cache_scope(p.clone()),
                        None => crate::config::package::cache_scope(crate::config::workspace::root(&ws)),
                    };
                    logger_io_ex(
                        lg,
                        cache_write_map(
                            cache.clone(),
                            local_scope.into_obj(),
                            &map,
                            cache_service_name_q(&service),
                            some(remote_scope.clone()),
                            u8::from(overwrite),
                        ),
                    )?;
                    let descrs = log_to_logger(lg, cache_map_collect_output_descrs(map, LArray::<Obj>::new().into_obj()))?;
                    cache_download_artifacts(&descrs, cache.clone(), service, remote_scope, force, lg)
                })
                .map(drop);
        }
        let platform = opt(field(&opts, lo::PLATFORM))
            .cloned()
            .unwrap_or_else(|| CACHE_PLATFORM_SYSTEM.get().clone());
        let toolchain = opt(field(&opts, lo::TOOLCHAIN))
            .cloned()
            .unwrap_or_else(|| ws_cache_toolchain(&ws));
        let service = if let Some(s) = opt(field(&opts, lo::SERVICE)) {
            match find_service_or_msg(&ws, lstr(s)) {
                Ok(s) => s,
                Err(msg) => return error(&msg),
            }
        } else {
            match (opt(field(&lake_env, 12)), opt(field(&lake_env, 13))) {
                (Some(art), Some(rev)) => {
                    log_warning(ENDPOINT_DEPRECATION);
                    if byte(&opts, lob::MAPPINGS_ONLY) != 0 {
                        return error(
                            "`--mappings-only` requires services to be configured\n              via the Lake system configuration (not environment variables)",
                        );
                    }
                    cache_download_service(
                        LString::cast_ref(art).clone(),
                        LString::cast_ref(rev).clone(),
                        field(&lake_env, 14).clone(),
                    )
                }
                (None, None) => ws_default_cache_service(&ws),
                (Some(art), None) => {
                    log_warning(ENDPOINT_DEPRECATION);
                    return error(&get_invalid_endpoint_config(lstr(art), ""));
                }
                (None, Some(rev)) => {
                    log_warning(ENDPOINT_DEPRECATION);
                    return error(&get_invalid_endpoint_config("", lstr(rev)));
                }
            }
        };
        if let Some(remote_scope) = opt(field(&opts, lo::SCOPE)).cloned() {
            if !cache_scope_is_repo(&remote_scope) && cache_service_is_reservoir(&service) {
                // `--scope` with Reservoir would download a different package's artifacts.
                return error(
                    "to use `cache get` with `--scope`, a custom endpoint must be set (not Reservoir); if you instead want to download artifacts for a fork of the package, use `--repo`",
                );
            }
            let pkg = pkg_q.unwrap_or_else(|| crate::config::workspace::root(&ws));
            return c
                .logger_io(|lg| {
                    fetch_outputs(
                        &cache,
                        &service,
                        &pkg,
                        &remote_scope,
                        &opts,
                        platform,
                        toolchain,
                        overwrite,
                        lg,
                    )
                })
                .map(drop);
        }
        if !cache_service_is_reservoir(&service) {
            return error(
                "to use `cache get` with a custom endpoint, the `--scope` or `--repo` option must be set",
            );
        }
        if let Some(pkg) = pkg_q {
            let Some(remote_scope) = opt(&package_reservoir_scope_q(pkg.clone())).cloned() else {
                return error(&format!(
                    "{}: not a Reservoir dependency and no `--scope` or `--repo` set",
                    package_pretty_name(pkg).as_str()
                ));
            };
            return c
                .logger_io(|lg| {
                    fetch_outputs(
                        &cache,
                        &service,
                        &pkg,
                        &remote_scope,
                        &opts,
                        platform,
                        toolchain,
                        overwrite,
                        lg,
                    )
                })
                .map(drop);
        }
        if opt(field(&opts, lo::REV)).is_some() {
            return error(
                "the `--rev` option is not supported for a multi-package Reservoir `cache get`",
            );
        }
        // Every dependency (the root, package 0, is skipped).
        let ok = c.logger_io(|lg| {
            let mut ok = true;
            for pkg in LArray::<Obj>::cast_ref(field(&ws, 4)).iter().skip(1) {
                let Some(remote_scope) = opt(&package_reservoir_scope_q(pkg.clone())).cloned()
                else {
                    logger_log(
                        lg,
                        INFO,
                        &format!(
                            "{}: skipping non-Reservoir dependency",
                            package_pretty_name(pkg.clone()).as_str()
                        ),
                    );
                    continue;
                };
                if fetch_outputs(
                    &cache,
                    &service,
                    pkg,
                    &remote_scope,
                    &opts,
                    platform.clone(),
                    toolchain.clone(),
                    overwrite,
                    lg,
                )
                .is_err()
                {
                    ok = false;
                }
            }
            Ok(ok)
        })?;
        if !ok {
            return error("failed to download artifacts for some dependencies");
        }
        Ok(())
    })
}

// ----- `lake query-kind`

lean_obj::import! {
    /// `Lake.PartialBuildKey.parse spec`
    fn partial_build_key_parse(spec: LString) -> Obj = "l_Lake_PartialBuildKey_parse";
    /// `Lake.PartialBuildKey.toString key`
    fn partial_build_key_to_string(key: Obj) -> LString = "l_Lake_PartialBuildKey_toString";
    /// `Lake.PartialBuildKey.fetchInCore defaultPkg key` (FetchM)
    fn partial_build_key_fetch_in_core(pkg: Obj, key: Obj, fetch: Obj, cur_pkg: &Obj, stack: &Obj, store: &Obj, ctx: &Obj, log: Obj) -> Obj = "l_Lake_PartialBuildKey_fetchInCore";
    /// `Lake.Job.toOpaque job`
    fn job_to_opaque(job: Obj) -> Obj = "l_Lake_Job_toOpaque___redArg";
    /// `Lake.maybeRegisterJob caption job` (FetchM)
    fn maybe_register_job(erased: Obj, caption: LString, job: Obj, fetch: &Obj, cur_pkg: &Obj, stack: &Obj, store: &Obj, ctx: &Obj, log: Obj) -> Obj = "l_Lake_maybeRegisterJob";
    /// `Lake.Workspace.runFetchM ws x cfg caption`
    fn ws_run_fetch_m(ws: Obj, x: Obj, cfg: Obj, caption: LString) -> Result<Obj, IoError> = "l_Lake_Workspace_runFetchM___redArg";
}

/// `Lake.lake.queryKind` (private): the data kind of each target, then a wait for their jobs.
fn lake_query_kind_cmd(c: &mut Cli) -> R<()> {
    process_options(c)?;
    let opts = c.opts().clone();
    let cfg = c.load_config()?;
    let ws = c.load_workspace(cfg)?;
    let specs = c.take_args();
    // `IO.ofExcept <| PartialBuildKey.parse spec`
    let mut keys = Vec::new();
    for spec in specs {
        let r = partial_build_key_parse(spec);
        let rc = r.ctor().expect("an Except");
        if rc.tag() == 0 {
            let e = slean_init::system::init::system::io_error::user_error(
                LString::cast_ref(rc.field(0)).clone(),
            );
            return io(Err(e));
        }
        keys.push(rc.field(0).clone());
    }
    let build_cfg = build_config(&opts);
    let root = lean_obj::Shared::new(crate::config::workspace::root(&ws));
    let keys: Vec<lean_obj::Shared<Obj>> = keys.into_iter().map(lean_obj::Shared::new).collect();
    // `keys.mapM fun key => do ...` (FetchM): the fetch function, four contexts, the log, the
    // world.
    let action = Closure::from_fn(7, move |args| {
        let [fetch, pkg, stack, store, ctx, mut log, _world]: [Obj; 7] =
            args.try_into().expect("a FetchM action's arguments");
        let mut out = Vec::new();
        for key in keys.iter().map(|k| k.get()) {
            let r = partial_build_key_fetch_in_core(
                root.get().clone(),
                key.clone(),
                fetch.clone(),
                &pkg,
                &stack,
                &store,
                &ctx,
                log,
            );
            let rc = r.ctor().expect("an EResult");
            if rc.tag() != 0 {
                return r;
            }
            // `⟨_, job⟩`: the job is the dependent pair's second.
            let job = field(rc.field(0), 1).clone();
            log = rc.field(1).clone();
            // `job.kind` (a trivial structure: its name)
            let kind = field(&job, 1).clone();
            let caption = partial_build_key_to_string(key.clone());
            let r = maybe_register_job(
                Obj::boxed(0),
                caption,
                job_to_opaque(job),
                &fetch,
                &pkg,
                &stack,
                &store,
                &ctx,
                log,
            );
            let rc = r.ctor().expect("an EResult");
            if rc.tag() != 0 {
                return r;
            }
            log = rc.field(1).clone();
            out.push(Obj::new_ctor(0, [kind, rc.field(0).clone()], 0).finish());
        }
        Obj::new_ctor(0, [LArray::from_vec(out).into_obj(), log], 0).finish()
    });
    let r = io(ws_run_fetch_m(
        ws.clone(),
        action.into_obj(),
        build_cfg,
        LString::new("job computation"),
    ))?;
    let r = LArray::<Obj>::cast_ref(&r).clone();
    for p in r.iter() {
        println(&name_string(Name::cast_ref(field(p, 0))))?;
    }
    for p in r.iter() {
        // `job.wait?`: the task's result, `none` for a failure.
        let task = lean_types::Task::<Obj>::from_obj(field(field(p, 1), 0).clone());
        let res: Obj = lean_calls::init::system::io::io_wait(task);
        if res.ctor().expect("a JobResult").tag() != 0 {
            return error("build failed");
        }
    }
    Ok(())
}

/// `Option.repr` (`src/Init/Data/Repr.lean`) with the element's `repr`: `none`, or
/// `Repr.addAppParen ("some " ++ reprArg a) prec`.
fn repr_option(x: Obj, prec: &Nat, repr: fn(Obj) -> Obj) -> Obj {
    use lean_types::init::data::format::basic::Format;
    use lean_types::prelude::*;
    match x.ctor() {
        None => Format::text(lean_obj::LString::new("none")).into_obj(),
        Some(c) => {
            let inner = <Format as lean_obj::Value>::from_obj(repr(c.field(0).clone()));
            let f = Format::append(Format::text(lean_obj::LString::new("some ")), inner);
            slean_init::core_data::init::data::repr::repr_add_app_paren(f, prec).into_obj()
        }
    }
}

/// `repr (opts.elanInstall? : Option ElanInstall)`.
fn repr_elan_install_q(x: Obj, prec: &Nat) -> Obj {
    repr_option(x, prec, repr_elan_install)
}

/// `repr (opts.leanInstall? : Option LeanInstall)`.
fn repr_lean_install_q(x: Obj, prec: &Nat) -> Obj {
    repr_option(x, prec, repr_lean_install)
}

/// `repr (opts.lakeInstall? : Option LakeInstall)`.
fn repr_lake_install_q(x: Obj, prec: &Nat) -> Obj {
    repr_option(x, prec, repr_lake_install)
}

/// `repr (i : ElanInstall)` (the derived instance's `repr`, precedence 0).
fn repr_elan_install(x: Obj) -> Obj {
    repr_elan_install_prec(x, &Nat::from_u64(0))
}

/// `repr (i : LeanInstall)`.
fn repr_lean_install(x: Obj) -> Obj {
    repr_lean_install_prec(x, &Nat::from_u64(0))
}

/// `repr (i : LakeInstall)`.
fn repr_lake_install(x: Obj) -> Obj {
    repr_lake_install_prec(x, &Nat::from_u64(0))
}

// Compiled Lake functions whose v4.37 versions take one more argument: `runComparator` and
// `runCheck` a `json` flag (`opts.outFormat matches .json`), the cache services
// `hasPackageScopes` (default `true`). The wrappers keep the call sites version-neutral.
slean_version::if_lt_4_37! {
    lean_obj::import! {
        /// `Lake.Check.runComparator` (IO UInt32)
        fn check_run_comparator_c(config: &Obj, challenge: Obj, solution: Obj, paranoid: bool, no_sandbox: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> = "l_Lake_Check_runComparator";
        /// `Lake.Check.runCheck` (IO UInt32)
        fn check_run_check_c(from_export: Obj, paranoid: bool, no_sandbox: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> = "l_Lake_Check_runCheck";
        /// `Lake.CacheService.uploadService key artifactEndpoint revisionEndpoint`
        fn cache_upload_service_c(key: LString, art: LString, rev: LString) -> Obj = "l_Lake_CacheService_uploadService";
        /// `Lake.CacheService.downloadService artifactEndpoint revisionEndpoint service?`
        fn cache_download_service_c(art: LString, rev: LString, service: Obj) -> Obj = "l_Lake_CacheService_downloadService";
        /// `Lake.CacheService.downloadArtsService artifactEndpoint service?`
        fn cache_download_arts_service_c(art: LString, service: Obj) -> Obj = "l_Lake_CacheService_downloadArtsService";
    }
    #[allow(clippy::too_many_arguments)]
    fn check_run_comparator(config: &Obj, challenge: Obj, solution: Obj, paranoid: bool, no_sandbox: bool, _json: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> {
        check_run_comparator_c(config, challenge, solution, paranoid, no_sandbox, lean, lake, ws_dir)
    }
    fn check_run_check(from_export: Obj, paranoid: bool, no_sandbox: bool, _json: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> {
        check_run_check_c(from_export, paranoid, no_sandbox, lean, lake, ws_dir)
    }
    fn cache_upload_service(key: LString, art: LString, rev: LString) -> Obj {
        cache_upload_service_c(key, art, rev)
    }
    fn cache_download_service(art: LString, rev: LString, service: Obj) -> Obj {
        cache_download_service_c(art, rev, service)
    }
    fn cache_download_arts_service(art: LString, service: Obj) -> Obj {
        cache_download_arts_service_c(art, service)
    }
}
slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Lake.Check.runComparator` (IO UInt32), v4.37: with `json`.
        fn check_run_comparator(config: &Obj, challenge: Obj, solution: Obj, paranoid: bool, no_sandbox: bool, json: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> = "l_Lake_Check_runComparator";
        /// `Lake.Check.runCheck` (IO UInt32), v4.37: with `json`.
        fn check_run_check(from_export: Obj, paranoid: bool, no_sandbox: bool, json: bool, lean: Obj, lake: &Obj, ws_dir: FilePath) -> Result<u32, IoError> = "l_Lake_Check_runCheck";
        /// `Lake.CacheService.uploadService key artifactEndpoint revisionEndpoint hasPackageScopes`
        fn cache_upload_service_c(key: LString, art: LString, rev: LString, scopes: bool) -> Obj = "l_Lake_CacheService_uploadService";
        /// `Lake.CacheService.downloadService artifactEndpoint revisionEndpoint name? hasPackageScopes`
        fn cache_download_service_c(art: LString, rev: LString, service: Obj, scopes: bool) -> Obj = "l_Lake_CacheService_downloadService";
        /// `Lake.CacheService.downloadArtsService artifactEndpoint name? hasPackageScopes`
        fn cache_download_arts_service_c(art: LString, service: Obj, scopes: bool) -> Obj = "l_Lake_CacheService_downloadArtsService";
    }
    fn cache_upload_service(key: LString, art: LString, rev: LString) -> Obj {
        cache_upload_service_c(key, art, rev, true)
    }
    fn cache_download_service(art: LString, rev: LString, service: Obj) -> Obj {
        cache_download_service_c(art, rev, service, true)
    }
    fn cache_download_arts_service(art: LString, service: Obj) -> Obj {
        cache_download_arts_service_c(art, service, true)
    }
}
