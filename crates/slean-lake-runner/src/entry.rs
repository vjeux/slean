//! `lake --slean-describe=<dir> build …` answered by the runner (spec 031 FR14, FR25, FR26; the
//! coordinator's Step 2B): the workspace loaded with Lake's own exported loader
//! (`Lake.loadWorkspace`, whichever code Lake's is: slean-lake's ports or Lake compiled from its
//! IR, spec 002 FR30), described ([`crate::describe`]) and offered to slean's native build
//! ([`crate::offer`]), slean's probe requests answered from Lake's exported functions too
//! ([`crate::probe`]). Lake's stock CLI knows no `--slean-describe`, so this entry is what lets it
//! run Lake's own code everywhere else.
//!
//! The load is silent: what it logs is kept. When slean builds (`native`), the entries are printed
//! first, as Lake's own load would have printed them; otherwise, and when the load fails, the
//! command goes to Lake's own CLI (`Lake.cli`) with its arguments unchanged but the offer, whose
//! own load prints what it logs, once.
//!
//! The entry runs behind slean-lake's CLI (`SLEAN_DEBUG=lake-runner-entry`) until the flip, and
//! declines (`None`) a command line it does not load exactly as Lake would: another command, an
//! option it does not know, or one whose effect on the load it does not reproduce (`-U`, `--old`).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;

lean_obj::import! {
    /// `Lake.cli args` (`BaseIO ExitCode`): Lake's own command line.
    fn lake_cli(args: Obj) -> u32 = "l_Lake_cli";
    /// `Lake.findInstall?` (`BaseIO`): the Elan, Lean and Lake installations.
    fn find_install_q() -> Obj = "l_Lake_findInstall_x3f";
    /// `Lake.Env.compute lake lean elan? noCache` (`EIO String`).
    fn env_compute(lake: Obj, lean: Obj, elan: Obj, no_cache: &Obj) -> Result<Obj, LString> = "l_Lake_Env_compute";
    /// `Lake.loadWorkspace cfg` (`LoggerIO`).
    fn load_workspace(cfg: Obj, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_loadWorkspace";
    /// `Lake.Manifest.loadEntries file`: the packages a `--packages` file names.
    fn manifest_load_entries(file: FilePath) -> Result<LArray<Obj>, IoError> = "l_Lake_Manifest_loadEntries";
    /// `Lake.OutStream.logEntry out e minLv ansiMode` (`BaseIO Unit`).
    fn out_stream_log_entry(out: &Obj, e: &Obj, min_lv: u8, ansi: u8) -> Obj = "l_Lake_OutStream_logEntry";
}

/// The option that makes a command line the offer's (`slean_build::lake::offer::OPTION`).
pub const OPTION: &str = "--slean-describe";

/// What the entry needs from a command line: the offer's directory, the options that shape the
/// load, and the command line Lake's own CLI gets (the offer taken out).
#[derive(Debug, Default, PartialEq)]
pub struct Invocation {
    pub dir: String,
    pub root_dir: String,
    pub config_file: String,
    pub packages: Option<String>,
    pub reconfigure: bool,
    pub keep_toolchain: bool,
    /// `--no-cache` (`Some(true)`), `--try-cache` (`Some(false)`).
    pub no_cache: Option<bool>,
    /// `-K key[=value]`: the configuration options (`lakeOpts`), in order.
    pub config_opts: Vec<(String, String)>,
    /// `Verbosity.minLogLv` (`-q`: warning, `-v`: trace, else info) and `--ansi`/`--no-ansi`
    /// (`AnsiMode`: 0 auto, 1 ansi, 2 noAnsi): how the kept entries print.
    pub min_lv: u8,
    pub ansi: u8,
    pub rest: Vec<String>,
}

/// Options without an argument that do not change the load (Lake/CLI/Main.lean,
/// `lakeLongOption`).
const PLAIN_LONG: [&str; 17] = [
    "--quiet",
    "--verbose",
    "--text",
    "--json",
    "--allow-empty",
    "--no-build",
    "--fail-fast",
    "--rehash",
    "--offline",
    "--wfail",
    "--iofail",
    "--no-overwrite",
    "--force-overwrite",
    "--ansi",
    "--no-ansi",
    "--no-cdn",
    "--olean",
];

/// Parses `lake --slean-describe=<dir> build …` (`None` when the entry declines it): the command
/// must be `build`, and every option one whose effect on the load the entry reproduces.
pub fn parse(args: &[String]) -> Option<Invocation> {
    let mut inv = Invocation {
        root_dir: ".".into(),
        config_file: "lakefile".into(),
        min_lv: 1,
        ..Invocation::default()
    };
    let mut command = None;
    let mut it = args.iter().peekable();
    let mut dir = None;
    while let Some(a) = it.next() {
        if let Some(d) = a.strip_prefix("--slean-describe=") {
            dir = Some(d.to_string());
            continue;
        }
        if a == OPTION {
            dir = Some(it.next()?.clone());
            continue;
        }
        inv.rest.push(a.clone());
        if a == "--" {
            inv.rest.extend(it.by_ref().cloned());
            break;
        }
        let mut arg = |rest: &mut Vec<String>| -> Option<String> {
            let v = it.next()?.clone();
            rest.push(v.clone());
            Some(v)
        };
        match a.as_str() {
            "-d" | "--dir" => inv.root_dir = arg(&mut inv.rest)?,
            "-f" | "--file" => inv.config_file = arg(&mut inv.rest)?,
            "--packages" => inv.packages = Some(arg(&mut inv.rest)?),
            "-o" | "--log-level" | "--fail-level" => {
                arg(&mut inv.rest)?;
            }
            "-R" | "--reconfigure" => inv.reconfigure = true,
            "-K" => {
                let kv = arg(&mut inv.rest)?;
                inv.config_opts.push(key_value(&kv));
            }
            o if o.starts_with("-K") => inv.config_opts.push(key_value(&o[2..])),
            "--keep-toolchain" => inv.keep_toolchain = true,
            "--no-cache" => inv.no_cache = Some(true),
            "--try-cache" => inv.no_cache = Some(false),
            "-q" | "--quiet" => inv.min_lv = 2,
            "-v" | "--verbose" => inv.min_lv = 0,
            "--ansi" => inv.ansi = 1,
            "--no-ansi" => inv.ansi = 2,
            "-H" | "-J" => {}
            o if PLAIN_LONG.contains(&o) => {}
            o if o.starts_with('-') && o.len() > 1 => return None,
            _ if command.is_none() => command = Some(a.clone()),
            _ => {}
        }
    }
    inv.dir = dir?;
    (command.as_deref() == Some("build")).then_some(inv)
}

/// `Lake.setConfigOpt kvPair`'s split: `key[=value]` (the value empty without one).
fn key_value(kv: &str) -> (String, String) {
    match kv.split_once('=') {
        None => (kv.to_string(), String::new()),
        Some((k, v)) => (k.to_string(), v.to_string()),
    }
}

/// `none`, and `some v`.
fn none() -> Obj {
    Obj::boxed(0)
}

fn some(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

/// `a / b` (`System.FilePath.join`: the separator between them, whatever `b` is).
fn join(a: &str, b: &str) -> String {
    format!("{a}/{b}")
}

/// `Lean.Options.empty` (Lean's own global).
fn empty_options() -> Obj {
    slean_data::lean_globals::lean::data::options::EMPTY
        .get()
        .clone()
        .into_obj()
}

/// The configuration options as Lake's `setConfigOpt` makes them: each key `String.toName`'d into
/// a `NameMap String` (a `Std.TreeMap` under `Name.quickCmp`), a later one replacing an earlier.
fn config_opts(kvs: &[(String, String)]) -> Obj {
    use lean_containers::TreeMapExt;
    type NameMap =
        lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;
    let mut m = NameMap::empty();
    for (k, v) in kvs {
        let key = lean_calls::init::meta::defs::string_to_name(LString::new(k));
        m = m.insert(
            lean_containers::name::quick_cmp,
            key,
            LString::new(v).into_obj(),
        );
    }
    m.into_obj()
}

/// The `LoadConfig` of `inv` (Lake/Load/Config.lean, v4.36: the objects `lakeEnv`, `lakeArgs?`,
/// `wsDir`, `pkgIdx`, `pkgName`, `relPkgDir`, `pkgDir`, `relConfigFile`, `configFile`,
/// `configLang?`, `relManifestFile`, `packageOverrides`, `lakeOpts`, `leanOpts`, `scope`,
/// `remoteUrl`, then the bytes `reconfigure`, `updateDeps`, `updateToolchain`), as
/// `LakeOptions.mkLoadConfig` makes it. `None` when the root directory does not resolve or the
/// environment cannot be computed (Lake's own CLI then says why).
fn load_config(inv: &Invocation, args: &[String]) -> Option<Obj> {
    let ws_dir = std::fs::canonicalize(&inv.root_dir).ok()?;
    let ws_dir = ws_dir.to_str()?.to_string();
    let installs = find_install_q();
    let field = |o: &Obj, i: usize| o.ctor().expect("a pair").field(i).clone();
    let (elan, rest) = (field(&installs, 0), field(&installs, 1));
    let (lean, lake) = (field(&rest, 0), field(&rest, 1));
    let unwrap = |o: Obj| o.ctor().map(|c| c.field(0).clone());
    let no_cache = match inv.no_cache {
        None => none(),
        Some(b) => some(Obj::boxed(usize::from(b))),
    };
    let env = env_compute(unwrap(lake)?, unwrap(lean)?, elan, &no_cache).ok()?;
    let overrides = match &inv.packages {
        None => LArray::<Obj>::new(),
        Some(file) => manifest_load_entries(path(file)).ok()?,
    };
    let lake_args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect::<Vec<_>>());
    let fields = [
        env,
        some(lake_args.into_obj()),
        path(&ws_dir).into_obj(),
        Nat::from_u64(0).into_obj(),
        // `Name.anonymous`.
        Obj::boxed(0),
        path(".").into_obj(),
        path(&ws_dir).into_obj(),
        path(&inv.config_file).into_obj(),
        path(&join(&ws_dir, &inv.config_file)).into_obj(),
        none(),
        path("lake-manifest.json").into_obj(),
        overrides.into_obj(),
        config_opts(&inv.config_opts),
        empty_options(),
        LString::new("").into_obj(),
        LString::new("").into_obj(),
    ];
    Some(
        Obj::new_ctor(0, fields, 3)
            .u8(0, u8::from(inv.reconfigure))
            .u8(1, 0)
            .u8(2, u8::from(!inv.keep_toolchain))
            .finish(),
    )
}

/// The entries a silent load logged (a `LogEntry`'s level byte and message).
static KEPT: std::sync::Mutex<Vec<(u8, String)>> = std::sync::Mutex::new(Vec::new());

/// A logger (`LogEntry → BaseIO Unit`) that keeps what it is given in [`KEPT`].
fn keeping_logger() -> Obj {
    Closure::from_fn(2, |a| {
        let c = a[0].ctor().expect("a LogEntry is a structure");
        let entry = (c.u8(0), LString::cast_ref(c.field(0)).as_str().to_string());
        KEPT.lock().expect("the kept log").push(entry);
        Obj::boxed(0)
    })
    .into_obj()
}

/// Prints the kept entries on standard error, as Lake's load prints them (`OutStream.stderr`).
fn print_kept(inv: &Invocation) {
    for (lv, msg) in KEPT.lock().expect("the kept log").iter() {
        let e = Obj::new_ctor(0, [LString::new(msg).into_obj()], 1)
            .u8(0, *lv)
            .finish();
        out_stream_log_entry(&Obj::boxed(1), &e, inv.min_lv, inv.ansi);
    }
}

/// The offer's command line handed to Lake's own CLI: its exit code.
fn lake(rest: &[String]) -> u32 {
    let list = rest.iter().rev().fold(Obj::boxed(0), |tail, a| {
        Obj::new_ctor(1, [LString::new(a).into_obj(), tail], 0).finish()
    });
    lake_cli(list)
}

/// The entry, `main`'s way (`args`: Lake's command line, a `List String`): `lake args` itself
/// when the entry declines the command line, else the offer of the silently loaded workspace,
/// then `254` when slean builds and Lake's own CLI otherwise. Its exit code (a boxed `UInt32`).
pub fn main(args: Obj) -> Result<Obj, Obj> {
    let mut list = Vec::new();
    let mut l = &args;
    while let Some(c) = l.ctor() {
        list.push(LString::cast_ref(c.field(0)).as_str().to_string());
        l = c.field(1);
    }
    Ok(Obj::boxed(run(&list, args) as usize))
}

fn run(list: &[String], args: Obj) -> u32 {
    let Some(inv) = parse(list) else {
        return lake_cli(args);
    };
    let Some(cfg) = load_config(&inv, list) else {
        return lake(&inv.rest);
    };
    let Ok(ws) = load_workspace(cfg, &keeping_logger()) else {
        return lake(&inv.rest);
    };
    let quiet = KEPT.lock().expect("the kept log").is_empty();
    let dir = path(&inv.dir);
    let probes = |req: &str| Some(crate::probe::probes(&ws, req));
    match crate::offer::slean_describe(&ws, &dir, None, quiet, probes) {
        Ok(crate::offer::Verdict::Native) => {
            print_kept(&inv);
            254
        }
        _ => lake(&inv.rest),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|a| a.to_string()).collect()
    }

    /// spec 031 FR25: the entry takes `lake --slean-describe=<dir> build …`, the options that shape
    /// the load read and the offer taken out of what Lake's own CLI gets.
    #[test]
    fn the_entry_reads_the_load_and_hands_the_rest_to_lake() {
        let inv = parse(&s(&[
            "--slean-describe=/tmp/d",
            "-d",
            "w",
            "-R",
            "-q",
            "--no-ansi",
            "build",
            "Foo",
        ]))
        .expect("taken");
        assert_eq!(inv.dir, "/tmp/d");
        assert_eq!(inv.root_dir, "w");
        assert!(inv.reconfigure);
        assert_eq!((inv.min_lv, inv.ansi), (2, 2));
        assert_eq!(
            inv.rest,
            s(&["-d", "w", "-R", "-q", "--no-ansi", "build", "Foo"])
        );
    }

    /// spec 031 FR25: a command line the entry would not load exactly as Lake does (`-U`, an
    /// unknown option, another command, no offer) stays Lake's; `-K` is read, attached or not.
    #[test]
    fn the_entry_declines_what_it_would_load_differently() {
        assert!(parse(&s(&["--slean-describe=/d", "-U", "build"])).is_none());
        assert!(parse(&s(&["--slean-describe=/d", "--zzz", "build"])).is_none());
        assert!(parse(&s(&["--slean-describe=/d", "setup-file", "F.lean"])).is_none());
        assert!(parse(&s(&["build"])).is_none());
        let inv = parse(&s(&[
            "--slean-describe=/d",
            "-Kenv=dev",
            "-K",
            "flag",
            "build",
        ]))
        .expect("taken");
        assert_eq!(
            inv.config_opts,
            vec![("env".into(), "dev".into()), ("flag".into(), String::new())]
        );
    }
}
