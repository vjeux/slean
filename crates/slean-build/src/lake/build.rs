//! Lake-compatible module builds: the module graph, Lake's traces for every module
//! (`lake/Lake/Build/Module.lean`), up-to-date checks against Lake's `.trace` files, and builds
//! that run the reference `lean` exactly as Lake does (`compileLeanModule`).

use super::config::{Glob, LeanExeConfig, LeanLibConfig, LeanOptions};
use super::exe;
use super::hash::{
    Hash, Name, pure_hash_bool, pure_hash_option_string, pure_hash_string_array, unmix_left,
    unmix_right,
};
use super::header::{Header, Import, parse_header};
use super::trace::{BuildTrace, LogEntry, TraceFile};
use super::workspace::{Workspace, join};
use crate::dag;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

/// The reference Lean toolchain that runs the builds.
#[derive(Clone, Debug)]
pub struct Toolchain {
    pub sysroot: PathBuf,
    pub lean: PathBuf,
    pub lake: PathBuf,
    pub version: String,
    pub githash: String,
    pub target: String,
}

impl Toolchain {
    /// `LeanInstall.ar`: `LEAN_AR`, else the toolchain's `bin/llvm-ar`, else `AR`, else `ar`.
    pub fn ar(&self) -> PathBuf {
        if let Some(a) = std::env::var_os("LEAN_AR") {
            return PathBuf::from(a);
        }
        let bundled = self.sysroot.join("bin").join("llvm-ar");
        if bundled.exists() {
            return bundled;
        }
        PathBuf::from(std::env::var_os("AR").unwrap_or_else(|| "ar".into()))
    }

    /// Finds the toolchain for the workspace at `dir`: `$LEAN_SYSROOT`, else the toolchain this
    /// executable is in (`<sysroot>/bin/<exe>` beside `<sysroot>/bin/lean`: elan starts the
    /// workspace's toolchain's `lake`), else the `lean` on `PATH` (an elan proxy picks the
    /// workspace's `lean-toolchain`) asked for its prefix.
    pub fn detect(dir: &Path) -> Result<Toolchain, String> {
        let own = std::env::current_exe()
            .ok()
            .and_then(|exe| exe.parent()?.parent().map(|r| r.to_path_buf()))
            .filter(|root| root.join("bin").join("lean").is_file());
        let sysroot = match std::env::var_os("LEAN_SYSROOT") {
            Some(s) => PathBuf::from(s),
            None if own.is_some() => own.unwrap_or_default(),
            None => {
                let out = std::process::Command::new("lean")
                    .arg("--print-prefix")
                    .current_dir(dir)
                    .output()
                    .map_err(|e| format!("running `lean --print-prefix`: {e}"))?;
                if !out.status.success() {
                    return Err(format!(
                        "`lean --print-prefix` failed: {}",
                        String::from_utf8_lossy(&out.stderr)
                    ));
                }
                PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
            }
        };
        Toolchain::at_sysroot(sysroot)
    }

    /// The toolchain installed at `sysroot` (its `bin/lean` asked for its version).
    pub fn at_sysroot(sysroot: PathBuf) -> Result<Toolchain, String> {
        let lean = sysroot.join("bin").join("lean");
        let lake = sysroot.join("bin").join("lake");
        // `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b..., Release)`
        let v = lean_version_line(&lean, Some(&slean_cache_dir().join("lean-version")))?;
        let inner = v
            .trim()
            .strip_prefix("Lean (version ")
            .and_then(|s| s.strip_suffix(')'))
            .ok_or_else(|| format!("unexpected `lean --version` output: {v}"))?;
        let parts: Vec<&str> = inner.split(", ").collect();
        let version = parts.first().copied().unwrap_or("").to_string();
        let target = parts.get(1).copied().unwrap_or("").to_string();
        let githash = parts
            .iter()
            .find_map(|p| p.strip_prefix("commit "))
            .unwrap_or("")
            .to_string();
        Ok(Toolchain {
            sysroot,
            lean,
            lake,
            version,
            githash,
            target,
        })
    }

    /// `BuildContext.leanTrace`.
    fn lean_trace(&self) -> BuildTrace {
        BuildTrace::of_hash(
            Hash::of_string(&self.githash),
            format!("Lean {}, commit {}", self.version, self.githash),
        )
    }
}

/// A module of the workspace (`Lake.Module`: a library and a name).
#[derive(Clone, Debug)]
pub struct Module {
    pub name: Name,
    pub pkg: usize,
    pub lib: usize,
    pub lean_file: PathBuf,
    pub olean: PathBuf,
    pub olean_server: PathBuf,
    pub olean_private: PathBuf,
    pub ilean: PathBuf,
    pub ir_sig: PathBuf,
    pub ir: PathBuf,
    pub c: PathBuf,
    pub ltar: PathBuf,
    pub trace_file: PathBuf,
    pub setup_file: PathBuf,
    /// spec 038 FR2: the module's own `.slean`, in native mode in place of its `.olean` files.
    pub slean: PathBuf,
}

impl Module {
    fn new(ws: &Workspace, pkg: usize, lib: usize, name: Name) -> Module {
        let p = &ws.packages[pkg];
        let l = &p.config.lean_libs[lib];
        let lib_dir = p.lean_lib_dir();
        let ir_dir = p.ir_dir();
        let at = |dir: &Path, ext: &str| join(dir, &name.to_rel_path(ext));
        Module {
            lean_file: at(&p.lib_src_dir(l), "lean"),
            olean: at(&lib_dir, "olean"),
            olean_server: at(&lib_dir, "olean.server"),
            olean_private: at(&lib_dir, "olean.private"),
            ilean: at(&lib_dir, "ilean"),
            ir_sig: at(&lib_dir, "ir.sig"),
            ir: at(&lib_dir, "ir"),
            ltar: at(&ir_dir, "ltar"),
            trace_file: at(&lib_dir, "trace"),
            c: at(&ir_dir, "c"),
            setup_file: at(&ir_dir, "setup.json"),
            slean: at(&lib_dir, "slean"),
            name,
            pkg,
            lib,
        }
    }
}

/// A module's source (`Lake.ModuleInput`): its trace, header and resolved imports.
#[derive(Clone, Debug)]
pub struct Input {
    pub trace: BuildTrace,
    pub header: Header,
    /// The header's imports with the workspace module each one resolves to (`findModule?`).
    pub imports: Vec<(Import, Option<usize>)>,
    /// spec 031 FR80: Lake's error reading the module's source when it does not exist
    /// (`IO.FS.readFile`): its job fails with it, and its importers' with `bad import`. The header
    /// is then empty.
    pub unreadable: Option<String>,
}

/// `ModuleImportInfo`.
#[derive(Clone, Debug)]
struct ImportInfo {
    direct_arts: HashMap<Name, Vec<Vec<PathBuf>>>,
    trace: BuildTrace,
    trans_trace: BuildTrace,
    meta_trans_trace: BuildTrace,
    all_trans_trace: BuildTrace,
    legacy_trans_trace: BuildTrace,
    ir_sig_trace: BuildTrace,
    ir_sig_trans_trace: BuildTrace,
}

impl ImportInfo {
    fn nil(m: &Name) -> ImportInfo {
        ImportInfo {
            direct_arts: HashMap::new(),
            trace: BuildTrace::nil("imports"),
            trans_trace: BuildTrace::nil(format!("{m} transitive imports (public)")),
            meta_trans_trace: BuildTrace::nil(format!("{m} transitive imports (meta)")),
            all_trans_trace: BuildTrace::nil(format!("{m} transitive imports (all)")),
            legacy_trans_trace: BuildTrace::nil(format!("{m} transitive imports (legacy)")),
            ir_sig_trace: BuildTrace::nil("imports (leanir)"),
            ir_sig_trans_trace: BuildTrace::nil(format!("{m} transitive imports (leanir)")),
        }
    }

    /// `ModuleImportInfo.addImport`.
    fn add_import(&mut self, non_module: bool, imp: &Import, e: &ExportInfo) {
        let wo = BuildTrace::without_inputs;
        let take = |t: &mut BuildTrace| std::mem::replace(t, BuildTrace::nil(""));
        if non_module {
            self.direct_arts
                .insert(imp.module.clone(), e.all_arts.clone());
            self.trace = take(&mut self.trace)
                .mix(e.legacy_trans_trace.clone())
                .mix(wo(&e.all_arts_trace));
        } else if imp.import_all {
            self.direct_arts
                .insert(imp.module.clone(), e.all_arts.clone());
            self.trace = take(&mut self.trace)
                .mix(e.all_trans_trace.clone())
                .mix(wo(&e.all_arts_trace));
        } else {
            self.direct_arts
                .entry(imp.module.clone())
                .or_insert_with(|| e.arts.clone());
            self.trace = if imp.is_meta {
                take(&mut self.trace)
                    .mix(e.meta_trans_trace.clone())
                    .mix(wo(&e.meta_arts_trace))
            } else {
                take(&mut self.trace)
                    .mix(e.trans_trace.clone())
                    .mix(wo(&e.arts_trace))
            };
        }
        self.legacy_trans_trace = wo(&take(&mut self.legacy_trans_trace)
            .mix(e.legacy_trans_trace.clone())
            .mix(wo(&e.all_arts_trace)));
        self.all_trans_trace = wo(&if imp.import_all {
            take(&mut self.all_trans_trace)
                .mix(e.all_trans_trace.clone())
                .mix(wo(&e.all_arts_trace))
        } else if imp.is_meta {
            take(&mut self.all_trans_trace)
                .mix(e.meta_trans_trace.clone())
                .mix(wo(&e.meta_arts_trace))
        } else {
            take(&mut self.all_trans_trace)
                .mix(e.trans_trace.clone())
                .mix(wo(&e.arts_trace))
        });
        self.meta_trans_trace = wo(&take(&mut self.meta_trans_trace)
            .mix(e.meta_trans_trace.clone())
            .mix(wo(&e.meta_arts_trace)));
        self.ir_sig_trace = if non_module || imp.import_all {
            take(&mut self.ir_sig_trace)
                .mix(e.all_trans_trace.clone())
                .mix(wo(&e.all_arts_trace))
        } else {
            take(&mut self.ir_sig_trace)
                .mix(e.ir_sig_trans_trace.clone())
                .mix(wo(&e.ir_sig_arts_trace))
        };
        if imp.is_exported {
            self.trans_trace = wo(&if imp.is_meta {
                take(&mut self.trans_trace)
                    .mix(e.meta_trans_trace.clone())
                    .mix(wo(&e.meta_arts_trace))
            } else {
                take(&mut self.trans_trace)
                    .mix(e.trans_trace.clone())
                    .mix(wo(&e.arts_trace))
            });
            self.ir_sig_trans_trace = wo(&take(&mut self.ir_sig_trans_trace)
                .mix(e.ir_sig_trans_trace.clone())
                .mix(wo(&e.ir_sig_arts_trace)));
        }
    }
}

/// The hashes of a module's outputs (`ModuleOutputArtifacts`).
#[derive(Clone, Debug)]
pub struct Outputs {
    pub is_module: bool,
    pub olean: Hash,
    pub olean_server: Option<Hash>,
    pub olean_private: Option<Hash>,
    pub ilean: Hash,
    pub ir_sig: Option<Hash>,
    pub ir: Option<Hash>,
    pub c: Option<Hash>,
    /// spec 031 FR57: its `.ltar` archive's hash when the archive exists (`computeArtifacts`'
    /// `ltar?`), for the artifact cache.
    pub ltar: Option<Hash>,
    /// spec 031 FR83: whether its IR is `leanir`'s files (code generation postponed), which a
    /// module held natively does not hold.
    pub ir_files: bool,
    /// spec 038 FR2: where the module is held natively (its own `.slean`, or a store holding it) and
    /// its content id; `None` for `.olean` files.
    pub slean: Option<(PathBuf, [u8; 16])>,
}

impl Outputs {
    /// spec 031 FR47: the outputs a cached descriptor names (`ModuleOutputDescrs`, each
    /// artifact's hash its name's stem); `None` for one without its `.olean` or `.ilean`.
    pub fn from_descrs(data: &Value) -> Option<Outputs> {
        let hash = |v: &Value| {
            v.as_str()
                .and_then(|s| s.split('.').next())
                .and_then(Hash::from_hex)
        };
        let oleans = data.get("o")?.as_array()?;
        let get = |k: &str| data.get(k).and_then(hash);
        Some(Outputs {
            is_module: data.get("m").and_then(Value::as_bool).unwrap_or(false),
            olean: hash(oleans.first()?)?,
            olean_server: oleans.get(1).and_then(hash),
            olean_private: oleans.get(2).and_then(hash),
            ilean: get("i")?,
            ir_sig: get("rs"),
            ir: get("r"),
            c: get("c"),
            ltar: get("l"),
            ir_files: false,
            slean: None,
        })
    }

    /// `ModuleOutputDescrs` as JSON, the `outputs` of a trace file.
    pub fn descrs_json(&self) -> Value {
        let d = |h: Hash, ext: &str| Value::String(format!("{}.{ext}", h.hex()));
        let mut o = Map::new();
        o.insert("m".into(), json!(self.is_module));
        let mut oleans = vec![d(self.olean, "olean")];
        if let Some(h) = self.olean_server {
            oleans.push(d(h, "olean.server"));
        }
        if let Some(h) = self.olean_private {
            oleans.push(d(h, "olean.private"));
        }
        o.insert("o".into(), Value::Array(oleans));
        o.insert("i".into(), d(self.ilean, "ilean"));
        if let Some(h) = self.ir_sig {
            o.insert("rs".into(), d(h, "ir.sig"));
        }
        if let Some(h) = self.ir {
            o.insert("r".into(), d(h, "ir"));
        }
        if let Some(h) = self.c {
            o.insert("c".into(), d(h, "c"));
        }
        if let Some(h) = self.ltar {
            o.insert("l".into(), d(h, "ltar"));
        }
        if let Some((_, id)) = &self.slean {
            o.insert(
                "s".into(),
                Value::String(format!("{}.slean", super::slean_files::hex_id(id))),
            );
        }
        Value::Object(o)
    }
}

/// `ModuleMetaExportInfo`: what importers of a module mix into their traces.
#[derive(Clone, Debug)]
struct ExportInfo {
    arts: Vec<Vec<PathBuf>>,
    all_arts: Vec<Vec<PathBuf>>,
    arts_trace: BuildTrace,
    meta_arts_trace: BuildTrace,
    ir_sig_arts_trace: BuildTrace,
    all_arts_trace: BuildTrace,
    trans_trace: BuildTrace,
    meta_trans_trace: BuildTrace,
    all_trans_trace: BuildTrace,
    legacy_trans_trace: BuildTrace,
    ir_sig_trans_trace: BuildTrace,
}

impl ExportInfo {
    /// spec 031 FR56: `ModuleMetaExportInfo.disambiguationHash nonModule imp`: what an import of the
    /// module (of its kind) depends on.
    fn disambiguation_hash(&self, non_module: bool, imp: &Import) -> Hash {
        let (trans, arts) = if non_module {
            (&self.legacy_trans_trace, &self.all_arts_trace)
        } else if imp.import_all {
            (&self.all_trans_trace, &self.all_arts_trace)
        } else if imp.is_meta {
            (&self.meta_trans_trace, &self.meta_arts_trace)
        } else {
            (&self.trans_trace, &self.arts_trace)
        };
        trans.hash.mix(arts.hash)
    }

    /// `computeExportInfo` and `computeMetaExportInfo`.
    /// [`ExportInfo::new`] for a module whose files `at` maps are read elsewhere (spec 031 FR47:
    /// in the artifact cache, where `restoreNeededArtifacts` leaves them).
    fn new_at(
        m: &Module,
        out: &Outputs,
        info: &ImportInfo,
        at: &HashMap<PathBuf, PathBuf>,
    ) -> Result<ExportInfo, String> {
        let mut m = m.clone();
        for f in [
            &mut m.olean,
            &mut m.olean_server,
            &mut m.olean_private,
            &mut m.ir_sig,
            &mut m.ir,
            &mut m.c,
        ] {
            if let Some(p) = at.get(f) {
                *f = p.clone();
            }
        }
        ExportInfo::new(&m, out, info)
    }

    fn new(m: &Module, out: &Outputs, info: &ImportInfo) -> Result<ExportInfo, String> {
        let t = |caption: &str, h: Hash| BuildTrace::of_hash(h, caption.to_string());
        let olean = t(&m.olean.display().to_string(), out.olean);
        let n = &m.name;
        let arts_trace = BuildTrace::nil(format!("{n}:importArts")).mix(olean.clone());
        let mut e = ExportInfo {
            arts: vec![vec![m.olean.clone()]],
            all_arts: vec![vec![m.olean.clone()]],
            arts_trace,
            meta_arts_trace: BuildTrace::nil(format!("{n}:importArts (meta)")).mix(olean.clone()),
            ir_sig_arts_trace: BuildTrace::nil(format!("{n}:importArts (leanir)"))
                .mix(olean.clone()),
            all_arts_trace: BuildTrace::nil(format!("{n}:importAllArts")).mix(olean.clone()),
            trans_trace: info.trans_trace.clone(),
            meta_trans_trace: info.meta_trans_trace.clone(),
            all_trans_trace: info.all_trans_trace.clone(),
            legacy_trans_trace: info.legacy_trans_trace.clone(),
            ir_sig_trans_trace: info.ir_sig_trans_trace.clone(),
        };
        if out.is_module {
            let missing = |what: &str| {
                format!("{n}: No {what} generated. Ensure the module system is enabled.")
            };
            let server = t(
                &m.olean_server.display().to_string(),
                out.olean_server.ok_or_else(|| missing("server olean"))?,
            );
            let private = t(
                &m.olean_private.display().to_string(),
                out.olean_private.ok_or_else(|| missing("private olean"))?,
            );
            let ir_sig = t(
                &m.ir_sig.display().to_string(),
                out.ir_sig.ok_or_else(|| missing("`.ir.sig`"))?,
            );
            let ir = t(
                &m.ir.display().to_string(),
                out.ir.ok_or_else(|| missing("`.ir`"))?,
            );
            e.arts = vec![
                vec![m.olean.clone(), m.olean_server.clone()],
                vec![m.ir_sig.clone(), m.ir.clone()],
            ];
            e.all_arts = vec![
                vec![
                    m.olean.clone(),
                    m.olean_server.clone(),
                    m.olean_private.clone(),
                ],
                vec![m.ir_sig.clone(), m.ir.clone()],
            ];
            e.meta_arts_trace = BuildTrace::nil(format!("{n}:importArts (meta)"))
                .mix(olean.clone())
                .mix(ir_sig.clone())
                .mix(ir.clone());
            e.ir_sig_arts_trace = BuildTrace::nil(format!("{n}:importArts (leanir)"))
                .mix(olean.clone())
                .mix(ir_sig.clone());
            e.all_arts_trace = BuildTrace::nil(format!("{n}:importAllArts"))
                .mix(olean)
                .mix(server)
                .mix(private)
                .mix(ir_sig)
                .mix(ir);
        }
        // spec 038 FR2: a module held natively is read from its one `.slean` (or the store holding
        // it), named in place of each of its files, so that importers' `--setup` keeps Lake's
        // shape (which parts an import reads) and the traces stay Lake's. (spec 031 FR83: not its
        // IR when that is `leanir`'s files.)
        if let Some((held, _)) = &out.slean {
            let held_groups = if out.ir_files { 1 } else { usize::MAX };
            for f in e
                .arts
                .iter_mut()
                .take(held_groups)
                .chain(e.all_arts.iter_mut().take(held_groups))
                .flatten()
            {
                *f = held.clone();
            }
        }
        Ok(e)
    }

    fn has_server(arts: &[Vec<PathBuf>]) -> bool {
        arts.first().is_some_and(|a| a.len() > 1)
    }

    fn has_private(arts: &[Vec<PathBuf>]) -> bool {
        arts.first().is_some_and(|a| a.len() > 2)
    }
}

/// How a module ended up up to date.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    UpToDate,
    Built,
    Failed,
    /// An import failed.
    Skipped,
}

struct Done {
    status: Status,
    export: Option<ExportInfo>,
    /// The C file's hash, for its object file (spec 031 FR17).
    c: Option<Hash>,
}

impl Done {
    /// A module whose job failed after it was elaborated (spec 031 FR83: its `irArts` job).
    fn failed() -> Done {
        Done {
            status: Status::Failed,
            export: None,
            c: None,
        }
    }
}

/// spec 031 FR29: how [`Plan::new_with`] fetches the build caches Lake's `extraDep` jobs would.
#[derive(Clone, Debug)]
pub struct FetchOpts {
    /// `Lean.toolchain` of the Lean slean implements (Lake's toolchain unless `ELAN_TOOLCHAIN`).
    pub lean_toolchain: String,
    /// `--wfail` (or a lower fail level): a failed GitHub release's warning fails the build.
    pub wfail: bool,
}

/// Options of `slean build`.
#[derive(Clone, Debug)]
pub struct BuildOptions {
    /// spec 031 FR49: Lake's `--old` (`getIsOldMode`): a module whose input hash changed is up to
    /// date when its artifacts are newer than its source.
    pub old: bool,
    pub jobs: usize,
    /// Rehash every output instead of trusting `.hash` files (Lake's `--rehash`).
    pub rehash: bool,
    /// Fail instead of building anything out of date (Lake's `--no-build`).
    pub no_build: bool,
    pub verbose: bool,
    /// Lake's `-q`: only warnings and errors, no progress and no success summary.
    pub quiet: bool,
    /// Only compute and report traces; never write or build.
    pub dry_run: bool,
    /// Print nothing: a dry run asked only which modules are out of date (Lake's artifact cache
    /// check, spec 031 FR15).
    pub silent: bool,
    /// Report jobs as Lake does (`Lake.Build.Run`'s monitor, on stdout): its job count, line
    /// format and times, and replayed logs; the caller prints Lake's summary.
    pub lake_output: bool,
    /// Lake's `BuildConfig.out` is stderr (`lake setup-file`) rather than stdout (`lake build`).
    pub lake_stderr: bool,
    /// spec 031 FR23: Lake's ANSI mode (`--ansi`, or a terminal): reports colored and only with
    /// output, and a spinner line of the running jobs.
    pub ansi: bool,
    /// spec 031 FR24: the rank of the level that fails a job (`failLv`: 3, error, by default;
    /// `--wfail` 2, `--iofail` 1), and of the lowest level shown when set (`--log-level`).
    pub fail_lv: u8,
    pub out_lv: Option<u8>,
    /// What runs each module's `lean` (spec 030 FR20); `None`: a fresh process each time.
    pub runner: Option<std::sync::Arc<dyn LeanRunner>>,
}

/// spec 030 FR20: what runs a module's `lean`. The module job hands it the toolchain's `lean`,
/// Lake's arguments and the environment the job sets (`LEAN_PATH`, and `SLEAN_INTERNAL_NATIVE_IMPORTS`
/// when set), and reads back the process's output; the files are written by then. A runner that
/// returns `None` declines, and the job starts `lean` itself. A runner that keeps `lean` warm must
/// give what a fresh process gives: the same files, stdout, stderr and exit status.
pub trait LeanRunner: Send + Sync + std::fmt::Debug {
    fn run(
        &self,
        lean: &Path,
        args: &[String],
        env: &[(String, String)],
    ) -> Option<std::io::Result<std::process::Output>>;
}

/// Writes Lake's monitor output to the stream `opts` names.
pub fn lake_write(opts: &BuildOptions, out: &str) {
    use std::io::Write;
    if opts.ansi {
        let text = super::ansi::render(out, opts.verbose);
        if opts.lake_stderr {
            super::ansi::write(&mut std::io::stderr().lock(), &text);
        } else {
            super::ansi::write(&mut std::io::stdout().lock(), &text);
        }
        return;
    }
    let _ = if opts.lake_stderr {
        std::io::stderr().lock().write_all(out.as_bytes())
    } else {
        std::io::stdout().lock().write_all(out.as_bytes())
    };
}

/// Lake's `formatTime` for a job's time in milliseconds.
pub fn lake_format_time(ms: u64) -> String {
    if ms > 10000 {
        format!("{}s", ms / 1000)
    } else if ms > 1000 {
        format!("{}.{}s", ms / 1000, (ms + 50) / 100 % 10)
    } else {
        format!("{ms}ms")
    }
}

/// A log entry level's rank (`LogLevel`'s order: trace, info, warning, error).
fn level_rank(level: &str) -> u8 {
    match level {
        "error" => 3,
        "warning" => 2,
        "info" => 1,
        _ => 0,
    }
}

impl BuildOptions {
    /// `outLv`: `--log-level`, else `Verbosity.minLogLv` (trace when verbose, warning when quiet).
    pub fn out_rank(&self) -> u8 {
        self.out_lv.unwrap_or(if self.verbose {
            0
        } else if self.quiet {
            2
        } else {
            1
        })
    }

    /// spec 031 FR24: `reportJob`'s `failed`: an entry at or above `failLv`.
    pub fn fails<'a>(&self, levels: impl IntoIterator<Item = &'a str>) -> bool {
        levels.into_iter().any(|l| level_rank(l) >= self.fail_lv)
    }
}

/// `JobAction.verb failed`: a job's verb when its log failed it (`Built` is `Building`).
fn failing_verb(verb: &str) -> &str {
    match verb {
        "Built" => "Building",
        "Replayed" => "Replaying",
        "Ran" => "Running",
        "Fetched" => "Fetching",
        "Unpacked" => "Unpacking",
        "Reused" => "Reusing",
        v => v,
    }
}

/// `LogLevel.icon` of the highest level among `levels` (`None` when there is none).
pub fn lake_icon<'a>(levels: impl Iterator<Item = &'a str>) -> Option<char> {
    let rank = |l: &str| match l {
        "error" => 3,
        "warning" => 2,
        "info" => 1,
        _ => 0,
    };
    let max = levels.filter(|l| rank(l) >= 1).map(rank).max()?;
    Some(match max {
        3 => '✖',
        2 => '⚠',
        _ => 'ℹ',
    })
}

/// The result of a build.
pub struct BuildReport {
    pub modules: usize,
    pub up_to_date: usize,
    pub built: usize,
    /// Modules that did not build: failed, or skipped after an import failed.
    pub failed: Vec<Name>,
    /// The object files and executables that did not build (spec 031 FR17).
    pub failed_jobs: Vec<String>,
    /// The jobs that logged an error (Lake's `failures`: not those skipped after an import
    /// failed), by caption, in the order they finished.
    pub logged_failures: Vec<String>,
    pub dep_hashes: Vec<(Name, Hash)>,
}

impl BuildReport {
    /// Whether every module, object file and executable built.
    pub fn ok(&self) -> bool {
        // spec 031 FR24: a job a warning failed (`--wfail`) built, but the build fails.
        self.failed.is_empty() && self.failed_jobs.is_empty() && self.logged_failures.is_empty()
    }
}

/// A build plan: the workspace, the modules to build and their inputs.
/// spec 031 FR47: Lake's artifact cache as a build uses it (`Workspace.lakeCache`): its directory
/// and each package's use of it.
#[derive(Clone, Debug)]
pub struct ArtCache {
    pub dir: PathBuf,
    pub pkgs: Vec<PkgCache>,
}

/// spec 031 FR47: a package's use of Lake's artifact cache.
#[derive(Clone, Debug)]
pub struct PkgCache {
    /// `Package.cacheScope`: its name, unescaped.
    pub scope: String,
    /// `Package.isArtifactCacheWritable`: its outputs are saved.
    pub writable: bool,
    /// `Package.isArtifactCacheReadable`: an out-of-date module is restored when the cache has
    /// its outputs.
    pub readable: bool,
    /// `Package.restoreAllArtifacts`: a restored module's artifacts all copied into the build
    /// directory, else only its `.ilean` (`restoreNeededArtifacts`; with `.olean` files only,
    /// slean's native mode restores them all).
    pub restore_all: bool,
}

pub struct Plan {
    pub ws: Workspace,
    pub toolchain: Toolchain,
    pub modules: Vec<Module>,
    pub by_name: HashMap<Name, usize>,
    /// spec 031 FR56: the other workspace modules providing an import that several packages
    /// provide, after the one `by_name` gives (`findModules`' order): Lake builds every provider and
    /// checks their disambiguation hashes agree (`fetchImportInfo`).
    pub alternates: HashMap<Name, Vec<usize>>,
    /// spec 031 FR80: per module, whether its transitive imports cannot be computed
    /// (`transImports`): its source, or a transitive import's, cannot be read.
    pub bad_headers: Vec<bool>,
    pub inputs: Vec<Input>,
    /// For each module, the workspace modules among its direct imports.
    pub deps: Vec<Vec<usize>>,
    /// Per library (package index, library index): its `extraDep` trace.
    extra_dep: HashMap<(usize, usize), ExtraDep>,
    /// The library targets the plan was made for (Lake counts a `default` job for each).
    pub lake_targets: usize,
    /// Those `default` jobs' captions (`pkg/Lib:default`), as Lake's verbose monitor shows them.
    pub lake_default_jobs: Vec<String>,
    /// The packages the plan's modules belong to (Lake counts an `extraDep` job for each).
    lake_pkgs: usize,
    /// The jobs Lake registers for the targets only Lake evaluates that the plan's libraries need
    /// (their probes', each caption once, packages' `extraDep` jobs left to `lake_pkgs`).
    lake_custom: Vec<ProbeJob>,
    /// The root modules, in the order the targets name them.
    root_order: Vec<usize>,
    /// The executable targets (spec 031 FR17).
    pub exes: Vec<PlanExe>,
    /// spec 031 FR57: the modules whose `ltar` facet is a target (`+M:ltar`), each packed into its
    /// `.ltar` archive after its build (`Module.recBuildLtar`).
    pub ltars: Vec<usize>,
    /// spec 031 FR81: the modules whose object file without exports is a target
    /// (`+M:c.o.noexport`, `+M:o.noexport`).
    pub nocos: Vec<usize>,
    /// spec 031 FR80: the library targets (package, library).
    pub lib_targets: Vec<(usize, usize)>,
    /// The static libraries the library targets' `static` facet builds (spec 031 FR28).
    pub statics: Vec<PlanStatic>,
    /// The modules whose object file a job builds (`M:c.o`), in the order the executables need them.
    pub cos: Vec<usize>,
    /// For each module, its object file job, if any.
    co_of: Vec<Option<usize>>,
    /// spec 038 FR2: modules are built as their own `.slean` files and read where they are held
    /// natively (the default, not with `SLEAN_OFF=native-slean`; never with `SLEAN_OLEAN=1`).
    pub native_slean: bool,
    /// spec 031 FR47: Lake's artifact cache, where the packages that write it save their modules'
    /// outputs (`None`: no package writes it).
    pub art_cache: Option<ArtCache>,
    /// spec 031 FR47: the modules restored with their needed artifacts alone: each build-directory
    /// file left in the cache, at its cache path (restored by a job that needs them all, the
    /// module's archive's: `packLtar`).
    restored_needed: std::sync::Mutex<HashMap<usize, HashMap<PathBuf, PathBuf>>>,
    /// The captions of the jobs the running build's logs failed, in the order they finished
    /// (`MonitorState.failures`: an error, or an entry at `failLv`, spec 031 FR24).
    failures: std::sync::Mutex<Vec<String>>,
    /// spec 030 FR29: the fork-server the root package's modules run their `lean` in
    /// (`SLEAN_DEBUG=fork-server`), set once it is ready (`None` when it failed to start), and the
    /// root package's module jobs so far, the `SLEAN_TUNE=fork-server-start`th of which starts it.
    fork_server: std::sync::Arc<OnceLock<Option<std::sync::Arc<super::fork_server::ForkServer>>>>,
    fork_jobs: AtomicUsize,
    /// spec 015 FR21, spec 031 FR18: for each module, Lake's `import dynlibs` trace when it mixes in
    /// shared libraries Lake built (`None`: none, the empty trace native precompilation leaves).
    import_dynlibs: Vec<Option<BuildTrace>>,
    /// The libraries whose shared libraries (Lake built them) those traces mix in: a native build
    /// rebuilds none of their modules, since Lake would link the library again
    /// (`lake_dynlibs_fresh`).
    pub lake_dynlib_libs: std::collections::BTreeSet<(usize, usize)>,
    /// spec 015 FR21: the precompiled libraries whose code needs C (an extern slean cannot call,
    /// `moreLinkObjs`, ...) and whose shared libraries Lake built: their importers load those
    /// libraries as Lake loads them (`module_loads`), their own modules never rebuilt natively.
    lake_loaded: std::collections::BTreeSet<(usize, usize)>,
    /// For each module, the shared libraries its `lean` loads as Lake's `computeModuleDeps` gives
    /// them (`dynlibs`, `plugins`, in load order), when it imports a library of `lake_loaded`.
    module_loads: Vec<Option<(Vec<PathBuf>, Vec<PathBuf>)>>,
    /// The libraries some module's `module_loads` loads: none of their modules' initializers is
    /// run natively (`native_imports`), the loaded library's running instead.
    loaded_libs: std::collections::BTreeSet<(usize, usize)>,
}

/// A library's static archive (`LeanLib.recBuildStatic` without exports, spec 031 FR28): `ar`
/// over the object files of the library's modules.
#[derive(Clone, Debug)]
pub struct PlanStatic {
    pub pkg: usize,
    pub lib: usize,
    pub name: Name,
    /// `LeanLib.staticLibFile`: `lib<libName>.a` in the package's `nativeLibDir`.
    pub file: PathBuf,
    /// The library's modules (`LeanLib.recCollectLocalModules`), whose object files it archives.
    pub objs: Vec<usize>,
}

/// An executable target of the plan (spec 031 FR17).
#[derive(Clone, Debug)]
pub struct PlanExe {
    pub pkg: usize,
    /// Its root module's library: the executable as a library (`LeanExeConfig.toLeanLibConfig`),
    /// appended to its package's libraries in the plan's workspace.
    pub lib: usize,
    pub name: Name,
    pub file: PathBuf,
    pub support_interpreter: bool,
    /// The modules whose object files it links: its root, then the root's transitive imports
    /// (`recComputeModuleLinkInfo`).
    pub objs: Vec<usize>,
}

/// Lake's probe of a library that needs targets only Lake evaluates (custom `target`s: its `needs`,
/// its `extraDepTargets` or its package's; spec 031 FR20, lean-patches/0071): its `extraDep` job
/// fetched with nothing built, the jobs that fetch registered, and whether one of them needs
/// building (or failed).
#[derive(Clone, Debug, PartialEq)]
pub struct LakeProbe {
    pub lib: String,
    pub stale: bool,
    /// The library's `extraDep` trace's hash, which every module of the library mixes into its
    /// `depHash` (`Module.recFetchPreSetup`).
    pub trace: Hash,
    pub jobs: Vec<ProbeJob>,
}

/// A job a probe registered, as Lake's monitor would report it.
#[derive(Clone, Debug, PartialEq)]
pub struct ProbeJob {
    pub caption: String,
    /// `JobAction.verb`: `Ran`, `Replayed`, `Fetched`, ….
    pub verb: String,
    pub log: Vec<LogEntry>,
    /// `JobState.buildTime`: the milliseconds it spent building (0 when it built nothing).
    pub ms: u64,
}

/// A shared library Lake links for importers (spec 015 FR21): a module's own (`Module.dynlib`) or a
/// library's (`LeanLib.shared`, by package and library index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LibNode {
    Module(usize),
    Shared(usize, usize),
}

/// A library's `extraDep` trace: computed by slean, or recovered from Lake on first use.
enum ExtraDep {
    Native(BuildTrace),
    Delegated(OnceLock<Result<BuildTrace, String>>),
}

/// Whether `SLEAN_TUNE=precompile=<value>` asks for Lake's precompilation with clang (`.so` files
/// and the traces stock Lake writes, spec 031 DEC-6): `clang` does.
fn precompile_clang_wanted(value: Option<&str>) -> bool {
    value == Some("clang")
}

/// spec 015 FR21, spec 031 DEC-6: whether a library Lake precompiles (`precompileModules`,
/// `precompileLibrary`, `precompileImports`) builds natively: its modules planned as any other
/// library's, run by slean's JIT/AOT, with no `.so` and no `--load-dynlib` for importers (job counts
/// and importers' traces are then slean's own, not stock Lake's). `Err` says why it goes to Lake
/// instead: `clang` asked (`SLEAN_TUNE=precompile=clang`), native code linked in (`moreLinkArgs`),
/// or an extern symbol slean cannot call in one of its modules (perf-jit's detector: every
/// module's source, and the IR of the modules built, for externs a macro generates).
/// `f` over `items`, in order, on scoped threads: one per 64 items, up to the machine's
/// parallelism, none for fewer (a header is read in microseconds, and a thread costs its
/// allocator heaps: rayon's pool of `available_parallelism` threads made a 192-core machine's
/// `lake` no-op take 330 MB).
fn map_bounded<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    const PER_THREAD: usize = 64;
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    let threads = (items.len() / PER_THREAD).clamp(1, cores);
    if threads == 1 {
        return items.iter().map(&f).collect();
    }
    let chunk = items.len().div_ceil(threads);
    std::thread::scope(|s| {
        let parts: Vec<_> = items
            .chunks(chunk)
            .map(|c| s.spawn(|| c.iter().map(&f).collect::<Vec<R>>()))
            .collect();
        parts
            .into_iter()
            .flat_map(|h| h.join().expect("a header reader panicked"))
            .collect()
    })
}

/// `LeanLib.precompileModules`: the package's or the library's.
fn lib_precompile_modules(p: &super::workspace::Package, l: &LeanLibConfig) -> bool {
    p.config.precompile_modules || l.precompile_modules
}

/// `LeanLib.shouldPrecompile`: its modules precompiled, or `precompileLibrary`.
fn lib_should_precompile(p: &super::workspace::Package, l: &LeanLibConfig) -> bool {
    lib_precompile_modules(p, l) || l.precompile_library
}

/// `LeanLib.precompileImports` (what `Module.shouldPrecompileImports` reads): precompiled modules,
/// or the package's or the library's `precompileImports`.
fn lib_precompile_imports(p: &super::workspace::Package, l: &LeanLibConfig) -> bool {
    lib_precompile_modules(p, l) || p.config.lean.precompile_imports || l.lean.precompile_imports
}

/// `System.Platform`'s shared library extension (`sharedLibExt`).
fn shared_lib_ext() -> &'static str {
    if cfg!(target_os = "macos") {
        "dylib"
    } else if cfg!(windows) {
        "dll"
    } else {
        "so"
    }
}

/// `Module.dynlibFile`: the module's own shared library, in its package's `leanLibDir`.
fn module_dynlib_file(p: &super::workspace::Package, module: &Name) -> PathBuf {
    let stem = super::mangle::module_initialization_stem(module, p.id().as_deref());
    p.lean_lib_dir()
        .join(format!("{stem}.{}", shared_lib_ext()))
}

/// `LeanLib.sharedLibFile`: the library's shared library (`nameToSharedLib libName`), in its
/// package's `sharedLibDir`.
fn lib_shared_file(p: &super::workspace::Package, l: &LeanLibConfig) -> PathBuf {
    let name = if l.lib_name.is_empty() {
        super::mangle::module_initialization_stem(&l.name, p.id().as_deref())
    } else {
        l.lib_name.clone()
    };
    let file = if cfg!(windows) {
        format!("{name}.dll")
    } else {
        format!("lib{name}.{}", shared_lib_ext())
    };
    join(&p.build_dir(), &p.config.native_lib_dir).join(file)
}

/// spec 015 FR21: whether Lake built shared libraries for package `p`: a `.so`, `.dylib` or `.dll`
/// trace file in its library directories (a module's library in `leanLibDir`, a library's in
/// `nativeLibDir`). Native precompilation writes none, and a natively built workspace has no
/// `extern_lib` (Lake's loader alone describes those).
fn lake_built_shared_libraries(p: &super::workspace::Package) -> bool {
    let dirs = [
        p.lean_lib_dir(),
        super::workspace::join(&p.build_dir(), &p.config.native_lib_dir),
    ];
    dirs.iter().any(|d| {
        std::fs::read_dir(d)
            .into_iter()
            .flatten()
            .flatten()
            .any(|e| {
                let name = e.file_name();
                let name = name.to_string_lossy();
                [".so.trace", ".dylib.trace", ".dll.trace"]
                    .iter()
                    .any(|x| name.ends_with(x))
            })
    })
}

fn precompile_natively(
    p: &super::workspace::Package,
    l: &LeanLibConfig,
    mods: &[&Module],
    clang: bool,
) -> Result<(), String> {
    if clang {
        return Err("SLEAN_TUNE=precompile=clang".into());
    }
    if !p.config.lean.more_link_args.is_empty() || !l.lean.more_link_args.is_empty() {
        return Err("moreLinkArgs".into());
    }
    let sources: Vec<PathBuf> = mods.iter().map(|m| m.lean_file.clone()).collect();
    let mut externs = slean_ir::custom_externs_in_sources(&sources)?;
    let built: Vec<PathBuf> = mods
        .iter()
        .filter_map(|m| [&m.ir, &m.olean].into_iter().find(|f| f.is_file()).cloned())
        .collect();
    externs.extend(slean_ir::custom_externs(&built)?);
    externs.sort();
    externs.dedup();
    if externs.is_empty() {
        Ok(())
    } else {
        let shown: Vec<&str> = externs.iter().take(3).map(String::as_str).collect();
        Err(format!("externs needing C: {}", shown.join(", ")))
    }
}

/// Lean's `addParenHeuristic`, as `ToString (Option α)` applies it to the value it shows: the
/// string unchanged when it starts with `(`, `[`, `{` or `#[`, or has no whitespace
/// (`Char.isWhitespace`: space, tab, carriage return, line feed), else in parentheses.
fn add_paren_heuristic(s: &str) -> String {
    let bracketed = ["(", "[", "{", "#["].iter().any(|p| s.starts_with(p));
    if bracketed || !s.chars().any(|c| matches!(c, ' ' | '\t' | '\r' | '\n')) {
        s.to_string()
    } else {
        format!("({s})")
    }
}

/// Adds a probe's jobs to the plan's (spec 031 FR20): each caption once (a target several
/// libraries need is one job in Lake's build), the packages' `extraDep` jobs (`pkg_extra`) left
/// out, as the plan counts them already.
fn add_probe_jobs(custom: &mut Vec<ProbeJob>, jobs: Vec<ProbeJob>, pkg_extra: &[String]) {
    for j in jobs {
        if !pkg_extra.contains(&j.caption) && !custom.iter().any(|c| c.caption == j.caption) {
            custom.push(j);
        }
    }
}

/// Serializes updates of the delegated `extraDep` cache (`solve_extra_dep`).
static DELEGATED_CACHE_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A hash of the metadata (path, size, modification time) of every file of a package outside
/// its `.lake`, `.git` and `node_modules` directories, and of the toolchain.
fn package_fingerprint(dir: &Path, githash: &str) -> Hash {
    fn walk(dir: &Path, rel: &str, out: &mut Vec<String>) {
        let Ok(rd) = std::fs::read_dir(dir) else {
            return;
        };
        for e in rd.filter_map(Result::ok) {
            let name = e.file_name().to_string_lossy().to_string();
            if rel.is_empty() && (name == ".lake" || name == ".git") || name == "node_modules" {
                continue;
            }
            let path = e.path();
            let r = format!("{rel}/{name}");
            let Ok(md) = std::fs::symlink_metadata(&path) else {
                continue;
            };
            if md.is_dir() {
                walk(&path, &r, out);
            } else {
                let mtime = md
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map_or(0, |d| d.as_nanos());
                out.push(format!("{r} {} {mtime}", md.len()));
            }
        }
    }
    let mut entries = Vec::new();
    walk(dir, "", &mut entries);
    entries.sort();
    entries
        .iter()
        .fold(Hash::of_string(githash), |h, e| h.mix(Hash::of_string(e)))
}

/// `Glob.forEachModuleIn`: the modules a glob selects in a source directory.
fn glob_modules(dir: &Path, glob: &Glob, out: &mut Vec<Name>) {
    fn walk(dir: &Path, prefix: &Name, out: &mut Vec<Name>) {
        let Ok(rd) = std::fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<_> = rd.filter_map(Result::ok).collect();
        entries.sort_by_key(|e| e.file_name());
        for e in entries {
            let path = e.path();
            let fname = e.file_name().to_string_lossy().to_string();
            if path.is_dir() {
                walk(&path, &prefix.clone().str(&fname), out);
            } else if let Some(stem) = fname.strip_suffix(".lean") {
                out.push(prefix.clone().str(stem));
            }
        }
    }
    match glob {
        Glob::One(n) => out.push(n.clone()),
        Glob::Submodules(n) => walk(&join(dir, &n.to_rel_path("")), n, out),
        Glob::AndSubmodules(n) => {
            out.push(n.clone());
            walk(&join(dir, &n.to_rel_path("")), n, out);
        }
    }
}

fn read_input(m: &Module) -> Result<Input, String> {
    let bytes = match std::fs::read(&m.lean_file) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Ok(Input {
                trace: BuildTrace::nil(m.lean_file.display().to_string()),
                header: Header {
                    imports: Vec::new(),
                    is_module: false,
                },
                imports: Vec::new(),
                unreadable: Some(format!(
                    "no such file or directory (error code: 2)\n  file: {}",
                    m.lean_file.display()
                )),
            });
        }
        Err(e) => return Err(format!("{}: {e}", m.lean_file.display())),
    };
    let text = String::from_utf8(bytes)
        .map_err(|_| format!("{}: invalid UTF-8", m.lean_file.display()))?;
    let trace = BuildTrace::of_hash(Hash::of_text(&text), m.lean_file.display().to_string());
    let header = parse_header(&text).map_err(|e| {
        format!(
            "{}:{}:{}: {}",
            m.lean_file.display(),
            e.line,
            e.column,
            e.message
        )
    })?;
    let imports = header
        .imports
        .iter()
        .map(|imp| (imp.clone(), None))
        .collect::<Vec<_>>();
    Ok(Input {
        trace,
        header,
        imports,
        unreadable: None,
    })
}

/// A build target: `Lib`, `pkg/Lib`, `@pkg`, `+Module`, or a module name (Lake's target syntax,
/// without facets).
/// Gives each executable target a library for its root module (`LeanExeConfig.toLeanLibConfig`),
/// appended to its package's libraries, and refuses what the native build does not reproduce
/// (spec 031 FR17). Returns (package, library, executable) in `exes`'s order.
fn add_exe_libs(
    ws: &mut Workspace,
    toolchain: &Toolchain,
    exes: &[(usize, usize)],
) -> Result<Vec<(usize, usize, LeanExeConfig)>, String> {
    let mut out = Vec::new();
    for &(pi, ei) in exes {
        let p = &ws.packages[pi];
        let e = p.config.lean_exes[ei].clone();
        let refuse = |why: &str| {
            Err(format!(
                "target '{}': {why}: not supported by slean build yet",
                e.name
            ))
        };
        // The flags slean writes are those of the official Linux toolchain, whose C compiler
        // Lake uses unless `LEAN_CC` names another.
        if !cfg!(target_os = "linux") {
            return refuse("executables outside Linux");
        }
        if std::env::var_os("LEAN_CC").is_some() {
            return refuse("LEAN_CC");
        }
        if !exe::cc(&toolchain.sysroot).is_file() {
            return refuse("a toolchain without its C compiler");
        }
        if e.lean.backend.as_deref() == Some("llvm")
            || p.config.lean.backend.as_deref() == Some("llvm")
        {
            return refuse("the LLVM backend");
        }
        // A delegated `extraDep` is recovered from a module target, which an executable's root
        // is not (`lake query +M`).
        if !e.needs.is_empty() || !e.extra_dep_targets.is_empty() {
            return refuse("needs or extraDepTargets");
        }
        if !p.config.extra_dep_targets.is_empty() {
            return refuse("its package's extraDepTargets");
        }
        let lib = LeanLibConfig {
            name: e.name.clone(),
            src_dir: e.src_dir.clone(),
            roots: Vec::new(),
            globs: Vec::new(),
            lean: e.lean.clone(),
            extra_dep_targets: Vec::new(),
            needs: Vec::new(),
            precompile_modules: false,
            precompile_library: false,
            allow_import_all: false,
            default_facets: None,
            lib_name: String::new(),
        };
        let libs = &mut ws.packages[pi].config.lean_libs;
        libs.push(lib);
        out.push((pi, libs.len() - 1, e));
    }
    Ok(out)
}

/// A root's library index for executable `k` of `resolve_target`'s list until the plan gives the
/// executable its library.
const EXE_LIB: usize = usize::MAX / 2;

fn resolve_target(
    ws: &Workspace,
    t: &str,
    roots: &mut Vec<(usize, usize, Name)>,
    exes: &mut Vec<(usize, usize)>,
) -> Result<(), String> {
    let (pkg, rest) = match t.split_once('/') {
        Some((p, r)) => (Some(p.trim_start_matches('@')), r),
        None if t.starts_with('@') => (Some(&t[1..]), ""),
        None => (None, t),
    };
    let pkgs: Vec<usize> = match pkg {
        Some(p) => {
            let found: Vec<usize> = ws
                .packages
                .iter()
                .filter(|pk| pk.base_name.to_string() == p)
                .map(|pk| pk.ws_idx)
                .collect();
            if found.is_empty() {
                return Err(format!("unknown package '{p}'"));
            }
            found
        }
        None => vec![0],
    };
    if rest.is_empty() {
        // A package: its default targets, which must be libraries.
        for &pi in &pkgs {
            for d in ws.packages[pi].config.default_targets.clone() {
                let t = format!("{}/{d}", ws.packages[pi].base_name);
                resolve_name(ws, &t, &[pi], d, false, roots, exes)?;
            }
        }
        return Ok(());
    }
    // spec 031 FR80: a facet the native build does not know (`Foo.Bar:print_src`) is not part of a
    // name (outside its `«»` escapes).
    if has_facet(rest) {
        return Err(format!("unknown target '{t}'"));
    }
    if let Some(m) = rest.strip_prefix('+') {
        // `String.toName`, escapes included (`Challenge.«12.34».«5»`).
        let name = super::config::string_to_name(m);
        if name.is_anonymous() {
            return Err(format!("unknown module '{m}'"));
        }
        let found = match pkg {
            Some(_) => pkgs
                .iter()
                .find_map(|&pi| ws.packages[pi].find_module(&name).map(|li| (pi, li))),
            None => ws.find_modules(&name).first().copied(),
        };
        let (pi, li) = found.ok_or_else(|| format!("unknown module '{m}'"))?;
        roots.push((pi, li, name));
        return Ok(());
    }
    resolve_name(
        ws,
        t,
        &pkgs,
        super::config::legal_or_simple_name(rest),
        pkg.is_none(),
        roots,
        exes,
    )
}

/// Whether the library `li` of package `pi` is precompiled in Lake (`precompileModules`, its own or its
/// package's, or `precompileLibrary`): its importers outside it load its shared library.
fn precompiled(ws: &Workspace, pi: usize, li: usize) -> bool {
    let p = &ws.packages[pi];
    p.config.lean_libs.get(li).is_some_and(|l| {
        p.config.precompile_modules || l.precompile_modules || l.precompile_library
    })
}

/// The modules of the library `li` of package `pi` (its globs).
fn library_modules(ws: &Workspace, pi: usize, li: usize) -> Vec<Name> {
    let p = &ws.packages[pi];
    let lib = &p.config.lean_libs[li];
    let mut names = Vec::new();
    for g in &lib.globs {
        glob_modules(&p.lib_src_dir(lib), g, &mut names);
    }
    names
}

/// The target `name` (written `t`) of the first of `pkgs` that declares it: a library's modules
/// or an executable's root module; else, with `modules`, the module of that name. Default
/// targets come here as names, since one like `lean-svm` reads differently once escaped.
fn resolve_name(
    ws: &Workspace,
    t: &str,
    pkgs: &[usize],
    name: Name,
    modules: bool,
    roots: &mut Vec<(usize, usize, Name)>,
    exes: &mut Vec<(usize, usize)>,
) -> Result<(), String> {
    let lib_modules = |pi: usize, li: usize, roots: &mut Vec<(usize, usize, Name)>| {
        let p = &ws.packages[pi];
        let lib = &p.config.lean_libs[li];
        let mut names = Vec::new();
        for g in &lib.globs {
            glob_modules(&p.lib_src_dir(lib), g, &mut names);
        }
        roots.extend(names.into_iter().map(|n| (pi, li, n)));
    };
    for &pi in pkgs {
        let p = &ws.packages[pi];
        if let Some(li) = p.config.lean_libs.iter().position(|l| l.name == name) {
            // A library target builds its `defaultFacets`; slean-build builds `leanArts`, and
            // `static` (spec 031 FR28: the library's static archive, which needs `leanArts`).
            if let Some(f) = &p.config.lean_libs[li].default_facets
                && (f.is_empty()
                    || !f
                        .iter()
                        .all(|n| matches!(n.to_string().as_str(), "leanArts" | "static")))
            {
                return Err(format!(
                    "target '{t}': default facets {} are not supported by slean build yet",
                    f.iter()
                        .map(|n| n.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            lib_modules(pi, li, roots);
            return Ok(());
        }
        if let Some(ei) = p.config.lean_exes.iter().position(|e| e.name == name) {
            // An executable (spec 031 FR17): its root module, whose library the plan supplies.
            let k = match exes.iter().position(|&x| x == (pi, ei)) {
                Some(k) => k,
                None => {
                    exes.push((pi, ei));
                    exes.len() - 1
                }
            };
            roots.push((pi, EXE_LIB + k, p.config.lean_exes[ei].root.clone()));
            return Ok(());
        }
    }
    if modules && let Some(&(pi, li)) = ws.find_modules(&name).first() {
        roots.push((pi, li, name));
        return Ok(());
    }
    Err(format!("unknown target '{t}'"))
}

impl Plan {
    /// The modules of the given targets (library names, or `pkg/lib`), or of the root package's
    /// default targets when `targets` is empty, with all their workspace imports.
    pub fn new(ws: Workspace, toolchain: Toolchain, targets: &[String]) -> Result<Plan, String> {
        Plan::new_with(ws, toolchain, targets, None)
    }

    /// [`Plan::new`], first fetching the build caches of the plan's dependencies without a build
    /// directory as Lake's `extraDep` jobs would (spec 031 FR29) when `fetch` is given: a build
    /// that builds (not `--no-build`).
    pub fn new_with(
        ws: Workspace,
        toolchain: Toolchain,
        targets: &[String],
        fetch: Option<&FetchOpts>,
    ) -> Result<Plan, String> {
        let mut roots: Vec<(usize, usize, Name)> = Vec::new();
        let mut exes: Vec<(usize, usize)> = Vec::new();
        let mut ltars: Vec<Name> = Vec::new();
        // spec 031 FR81: built-in facets as targets: objects (module, with exports), explicit
        // static libraries.
        let mut objects: Vec<(Name, bool)> = Vec::new();
        let mut static_targets: Vec<(usize, usize)> = Vec::new();
        if targets.is_empty() {
            // No default targets: Lake builds nothing ("Nothing to build.", an empty plan here).
            let defaults = ws.root().config.default_targets.clone();
            for d in defaults {
                let t = d.to_string();
                resolve_name(&ws, &t, &[0], d, true, &mut roots, &mut exes)?;
            }
        } else {
            for t in targets {
                match facet_target(&ws, t) {
                    Some(FacetTarget::Module(name)) => {
                        resolve_target(&ws, &format!("+{name}"), &mut roots, &mut exes)?;
                        continue;
                    }
                    Some(FacetTarget::Object(name, export)) => {
                        // (The C compiler the official Linux toolchain uses, and its flags, as for
                        // executables; the LLVM backend's `bc.o` is Lake's.)
                        if !cfg!(target_os = "linux")
                            || std::env::var_os("LEAN_CC").is_some()
                            || !exe::cc(&toolchain.sysroot).is_file()
                            || ws.packages.iter().any(|p| {
                                p.config.lean.backend.as_deref() == Some("llvm")
                                    || p.config
                                        .lean_libs
                                        .iter()
                                        .any(|l| l.lean.backend.as_deref() == Some("llvm"))
                            })
                        {
                            return Err(format!(
                                "target '{t}': an object file here: not supported by slean build yet"
                            ));
                        }
                        resolve_target(&ws, &format!("+{name}"), &mut roots, &mut exes)?;
                        objects.push((name, export));
                        continue;
                    }
                    Some(FacetTarget::Static(base, pi, li)) => {
                        resolve_target(&ws, &base, &mut roots, &mut exes)?;
                        static_targets.push((pi, li));
                        continue;
                    }
                    Some(FacetTarget::Exe(base)) => {
                        resolve_target(&ws, &base, &mut roots, &mut exes)?;
                        continue;
                    }
                    None => {}
                }
                // spec 031 FR57: a module's `ltar` facet (`+M:ltar`, or `M:ltar` for a module that
                // is not a library or executable): the module, then its archive.
                if let Some(m) = t.strip_suffix(":ltar")
                    && let Some(name) = ltar_module(&ws, m)
                {
                    resolve_target(&ws, &format!("+{name}"), &mut roots, &mut exes)?;
                    ltars.push(name);
                    continue;
                }
                resolve_target(&ws, t, &mut roots, &mut exes)?;
            }
        }
        let mut libs: Vec<(usize, usize)> = roots.iter().map(|(p, l, _)| (*p, *l)).collect();
        libs.sort_unstable();
        libs.dedup();
        // Lake counts a `default` job for a library target, none for a module target.
        let names: Vec<String> = if targets.is_empty() {
            ws.root()
                .config
                .default_targets
                .iter()
                .map(|d| d.to_string())
                .collect()
        } else {
            targets.to_vec()
        };
        let lib_jobs: Vec<String> = names
            .iter()
            .filter_map(|t| {
                let (pkg, base) = match t.rsplit_once('/') {
                    Some((p, b)) => (Some(p), b),
                    None => (None, t.as_str()),
                };
                ws.packages
                    .iter()
                    .filter(|p| pkg.is_none_or(|n| p.config.orig_name.to_string() == n))
                    .find_map(|p| {
                        p.config
                            .lean_libs
                            .iter()
                            .find(|l| l.name.to_string() == base)
                            .map(|l| format!("{}/{}:default", p.config.orig_name, l.name))
                    })
            })
            .collect();
        let _ = libs;
        // spec 031 FR80: those libraries (package, library), whose module collection Lake checks.
        let lib_targets: Vec<(usize, usize)> = names
            .iter()
            .filter_map(|t| {
                let (pkg, base) = match t.rsplit_once('/') {
                    Some((p, b)) => (Some(p), b),
                    None => (None, t.as_str()),
                };
                ws.packages
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| pkg.is_none_or(|n| p.config.orig_name.to_string() == n))
                    .find_map(|(pi, p)| {
                        let li = p
                            .config
                            .lean_libs
                            .iter()
                            .position(|l| l.name.to_string() == base)?;
                        Some((pi, li))
                    })
            })
            .collect();
        // spec 031 FR28: the library targets whose default facets include `static`.
        let static_libs: Vec<(usize, usize)> = names
            .iter()
            .filter_map(|t| {
                let (pkg, base) = match t.rsplit_once('/') {
                    Some((p, b)) => (Some(p), b),
                    None => (None, t.as_str()),
                };
                ws.packages
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| pkg.is_none_or(|n| p.config.orig_name.to_string() == n))
                    .find_map(|(pi, p)| {
                        let li = p
                            .config
                            .lean_libs
                            .iter()
                            .position(|l| l.name.to_string() == base)?;
                        let facets = p.config.lean_libs[li].default_facets.as_ref()?;
                        facets
                            .iter()
                            .any(|f| f.to_string() == "static")
                            .then_some((pi, li))
                    })
            })
            .collect();
        let mut ws = ws;
        let exe_libs = add_exe_libs(&mut ws, &toolchain, &exes)?;
        for r in roots.iter_mut().filter(|r| r.1 >= EXE_LIB) {
            r.1 = exe_libs[r.1 - EXE_LIB].1;
        }
        let mut plan = Plan::from_roots_with(ws, toolchain, roots, fetch)?;
        for n in &ltars {
            let i = plan.by_name[n];
            if !plan.ltars.contains(&i) {
                plan.ltars.push(i);
            }
        }
        plan.lake_targets = lib_jobs.len();
        plan.lib_targets = lib_targets;
        plan.lake_default_jobs = lib_jobs;
        plan.add_exes(exe_libs)?;
        let mut static_libs = static_libs;
        for s in static_targets {
            if !static_libs.contains(&s) {
                static_libs.push(s);
            }
        }
        plan.add_statics(&static_libs)?;
        for (n, export) in objects {
            let i = plan.by_name[&n];
            if export {
                if plan.co_of.len() != plan.modules.len() {
                    plan.co_of = vec![None; plan.modules.len()];
                }
                if plan.co_of[i].is_none() {
                    plan.co_of[i] = Some(plan.cos.len());
                    plan.cos.push(i);
                }
            } else if !plan.nocos.contains(&i) {
                plan.nocos.push(i);
            }
        }
        // spec 015 FR21: a library whose code needs C links what only Lake links
        // (`moreLinkObjs`, its C): an executable or static library of its modules is Lake's.
        let linked = plan
            .exes
            .iter()
            .flat_map(|e| e.objs.iter())
            .chain(plan.statics.iter().flat_map(|s| s.objs.iter()))
            .find(|&&m| {
                let m = &plan.modules[m];
                plan.lake_loaded.contains(&(m.pkg, m.lib))
            });
        if let Some(&m) = linked {
            return Err(format!(
                "{}: linked from a library whose code needs C, which Lake links",
                plan.modules[m].name
            ));
        }
        Ok(plan)
    }

    /// The plan's static libraries (spec 031 FR28) and the object files they archive, each built
    /// once (an executable's are shared).
    fn add_statics(&mut self, libs: &[(usize, usize)]) -> Result<(), String> {
        for &(pi, li) in libs {
            let p = &self.ws.packages[pi];
            let l = &p.config.lean_libs[li];
            // A `lakefile.lean` package may give a library `moreLinkObjs` its TOML cannot express.
            if !p.config.described_targets.is_empty() {
                return Err(format!(
                    "target '{}': the static library of a package with targets only Lake evaluates: not supported by slean build yet",
                    l.name
                ));
            }
            // `LeanLib.recCollectLocalModules`: each root (in the library's order), its imports
            // within the library first (depth first, each once).
            let mut objs: Vec<usize> = Vec::new();
            let mut seen = vec![false; self.modules.len()];
            let roots: Vec<usize> = library_modules(&self.ws, pi, li)
                .iter()
                .filter_map(|n| self.by_name.get(n).copied())
                .collect();
            for r in roots {
                self.collect_local(r, pi, li, &mut seen, &mut objs);
            }
            let lib_name = if l.lib_name.is_empty() {
                super::mangle::module_initialization_stem(&l.name, p.id().as_deref())
            } else {
                l.lib_name.clone()
            };
            let file = super::workspace::join(&p.build_dir(), &p.config.native_lib_dir)
                .join(format!("lib{lib_name}.a"));
            self.statics.push(PlanStatic {
                pkg: pi,
                lib: li,
                name: l.name.clone(),
                file,
                objs,
            });
        }
        if self.co_of.len() != self.modules.len() {
            self.co_of = vec![None; self.modules.len()];
        }
        for s in &self.statics {
            for &m in &s.objs {
                if self.co_of[m].is_none() {
                    self.co_of[m] = Some(self.cos.len());
                    self.cos.push(m);
                }
            }
        }
        Ok(())
    }

    /// [`Self::add_statics`]'s walk: `m`'s imports in library `li` of package `pi` (header order),
    /// then `m`.
    fn collect_local(
        &self,
        m: usize,
        pi: usize,
        li: usize,
        seen: &mut Vec<bool>,
        out: &mut Vec<usize>,
    ) {
        if seen[m] {
            return;
        }
        seen[m] = true;
        let imports: Vec<usize> = self.inputs[m]
            .imports
            .iter()
            .filter_map(|(_, r)| *r)
            .filter(|&j| self.modules[j].pkg == pi && self.modules[j].lib == li)
            .collect();
        for j in imports {
            self.collect_local(j, pi, li, seen, out);
        }
        out.push(m);
    }

    /// The plan's executables (spec 031 FR17) and the object files they link, each built once.
    fn add_exes(&mut self, exes: Vec<(usize, usize, LeanExeConfig)>) -> Result<(), String> {
        for (pkg, lib, e) in exes {
            let root = self.by_name[&e.root];
            // Lake keys a module's jobs by its name, so a root that the plan also builds as a
            // library's module (a library target, or an import) is built with whichever library
            // Lake fetched it through first.
            if self.modules[root].lib != lib
                || self
                    .inputs
                    .iter()
                    .any(|inp| inp.imports.iter().any(|(_, r)| *r == Some(root)))
            {
                return Err(format!(
                    "target '{}': a root module that a library's target or an import also builds: not supported by slean build yet",
                    e.name
                ));
            }
            // spec 031 FR80: a root whose transitive imports cannot be computed fails the link before
            // its imports' object files are fetched (`recComputeModuleLinkInfo`): only its own.
            let objs = if self.bad_headers[root] {
                vec![root]
            } else {
                self.link_order(root)
            };
            let file = self.ws.packages[pkg].bin_dir().join(&e.exe_name);
            self.exes.push(PlanExe {
                pkg,
                lib,
                name: e.name,
                file,
                support_interpreter: e.support_interpreter,
                objs,
            });
        }
        // spec 031 FR25: an executable links the `extern_lib`s of the packages of the modules it
        // links (`LeanExe.recBuildExe`), whose native code only Lake builds.
        for e in &self.exes {
            let mut pkgs: Vec<usize> = e.objs.iter().map(|&i| self.modules[i].pkg).collect();
            pkgs.push(e.pkg);
            pkgs.sort_unstable();
            pkgs.dedup();
            let externs: Vec<&str> = pkgs
                .into_iter()
                .flat_map(|pi| self.extern_libs(pi))
                .collect();
            if !externs.is_empty() {
                return Err(format!(
                    "{}: not supported by slean build yet: extern_lib {} (Lake builds its native code)",
                    e.name,
                    externs.join(", ")
                ));
            }
        }
        self.co_of = vec![None; self.modules.len()];
        for e in &self.exes {
            for &m in &e.objs {
                if self.co_of[m].is_none() {
                    self.co_of[m] = Some(self.cos.len());
                    self.cos.push(m);
                }
            }
        }
        Ok(())
    }

    /// `root`, then its transitive imports in Lake's order (`computeTransImportsAux`: each
    /// direct import's transitive imports, then the import itself, the first occurrence kept),
    /// which is a depth-first post-order over the imports in header order.
    fn link_order(&self, root: usize) -> Vec<usize> {
        let mut seen = vec![false; self.modules.len()];
        seen[root] = true;
        let mut out = vec![root];
        let direct = |i: usize| -> Vec<usize> {
            let mut d: Vec<usize> = Vec::new();
            for (_, r) in &self.inputs[i].imports {
                if let Some(j) = *r
                    && !d.contains(&j)
                {
                    d.push(j);
                }
            }
            d
        };
        // (module, its direct imports, the next one to visit)
        let mut stack: Vec<(usize, Vec<usize>, usize)> = vec![(root, direct(root), 0)];
        while let Some((i, ds, next)) = stack.last_mut() {
            if *next < ds.len() {
                let j = ds[*next];
                *next += 1;
                if !seen[j] {
                    seen[j] = true;
                    stack.push((j, direct(j), 0));
                }
            } else {
                let i = *i;
                stack.pop();
                if i != root {
                    out.push(i);
                }
            }
        }
        out
    }

    /// A plan for the given modules (package, library, name) and all their workspace imports.
    pub fn from_roots(
        ws: Workspace,
        toolchain: Toolchain,
        roots: Vec<(usize, usize, Name)>,
    ) -> Result<Plan, String> {
        Plan::from_roots_with(ws, toolchain, roots, None)
    }

    /// [`Plan::from_roots`], fetching build caches first when `fetch` says how (spec 031 FR29,
    /// [`Plan::new_with`]).
    fn from_roots_with(
        ws: Workspace,
        toolchain: Toolchain,
        roots: Vec<(usize, usize, Name)>,
        fetch: Option<&FetchOpts>,
    ) -> Result<Plan, String> {
        let mut modules: Vec<Module> = Vec::new();
        let mut by_name: HashMap<Name, usize> = HashMap::new();
        let mut alternates: HashMap<Name, Vec<usize>> = HashMap::new();
        let mut frontier = Vec::new();
        for (pi, li, n) in roots {
            match by_name.get(&n) {
                None => {
                    by_name.insert(n.clone(), modules.len());
                    frontier.push(modules.len());
                    modules.push(Module::new(&ws, pi, li, n));
                }
                // spec 031 FR56: another package's module of that name (`setup-file`'s imports
                // several packages provide) is one of its alternates.
                Some(&first) if (modules[first].pkg, modules[first].lib) != (pi, li) => {
                    let alts = alternates.entry(n.clone()).or_default();
                    if !alts
                        .iter()
                        .any(|&a| (modules[a].pkg, modules[a].lib) == (pi, li))
                    {
                        alts.push(modules.len());
                        frontier.push(modules.len());
                        modules.push(Module::new(&ws, pi, li, n));
                    }
                }
                Some(_) => {}
            }
        }
        let root_order = frontier.clone();
        let mut inputs: Vec<Option<Input>> = vec![None; modules.len()];
        // spec 015 FR21 (spec 031 DEC-6): the precompiled libraries whose every module the plan builds.
        let mut whole: HashSet<(usize, usize)> = HashSet::new();
        while !frontier.is_empty() {
            let read: Vec<(usize, Result<Input, String>)> =
                map_bounded(&frontier, |&i| (i, read_input(&modules[i])));
            frontier.clear();
            for (i, r) in read {
                let mut input = r?;
                for (imp, resolved) in input.imports.iter_mut() {
                    // `findModule?`: the first package in workspace order that builds it.
                    let found = ws.find_modules(&imp.module);
                    let Some(&(pi, li)) = found.first() else {
                        continue;
                    };
                    let id = match by_name.get(&imp.module) {
                        Some(&id) => id,
                        None => {
                            let id = modules.len();
                            by_name.insert(imp.module.clone(), id);
                            modules.push(Module::new(&ws, pi, li, imp.module.clone()));
                            inputs.push(None);
                            frontier.push(id);
                            id
                        }
                    };
                    // spec 031 FR56: Lake builds every provider and compares their disambiguation
                    // hashes (`fetchImportInfo`): the others are planned too, once.
                    if found.len() > 1 && !alternates.contains_key(&imp.module) {
                        let mut alts = Vec::new();
                        for &(pj, lj) in &found[1..] {
                            let id = modules.len();
                            modules.push(Module::new(&ws, pj, lj, imp.module.clone()));
                            inputs.push(None);
                            frontier.push(id);
                            alts.push(id);
                        }
                        alternates.insert(imp.module.clone(), alts);
                    }
                    *resolved = Some(id);
                    // spec 015 FR21: an import from outside a precompiled library loads its shared
                    // library in Lake, which compiles every module of it: the plan builds them all
                    // (an error in any of them fails Lake's build), though no shared library.
                    let importer = (modules[i].pkg, modules[i].lib);
                    if importer != (pi, li) && precompiled(&ws, pi, li) && whole.insert((pi, li)) {
                        for n in library_modules(&ws, pi, li) {
                            if !by_name.contains_key(&n) {
                                let id = modules.len();
                                by_name.insert(n.clone(), id);
                                modules.push(Module::new(&ws, pi, li, n));
                                inputs.push(None);
                                frontier.push(id);
                            }
                        }
                    }
                }
                inputs[i] = Some(input);
            }
        }
        let inputs: Vec<Input> = inputs.into_iter().map(Option::unwrap).collect();
        let bad_headers = bad_headers(&inputs);
        let deps = inputs
            .iter()
            .map(|inp| {
                let mut d: Vec<usize> = inp.imports.iter().filter_map(|(_, r)| *r).collect();
                // An import's other providers are built before its importer too.
                for (imp, _) in &inp.imports {
                    if let Some(alts) = alternates.get(&imp.module) {
                        d.extend(alts.iter().copied());
                    }
                }
                d.sort_unstable();
                d.dedup();
                d
            })
            .collect();
        let lake_pkgs = {
            let mut pkgs: Vec<usize> = modules.iter().map(|m| m.pkg).collect();
            pkgs.sort_unstable();
            pkgs.dedup();
            pkgs.len()
        };
        // spec 038 FR2: native unless `.olean` files are asked for, with a slean toolchain.
        let native_slean = super::slean_files::from_env_for(&toolchain.sysroot);
        let mut plan = Plan {
            ws,
            toolchain,
            modules,
            by_name,
            alternates,
            bad_headers,
            inputs,
            deps,
            extra_dep: HashMap::new(),
            lake_targets: 0,
            lake_default_jobs: Vec::new(),
            lake_pkgs,
            lake_custom: Vec::new(),
            root_order,
            exes: Vec::new(),
            ltars: Vec::new(),
            nocos: Vec::new(),
            lib_targets: Vec::new(),
            statics: Vec::new(),
            cos: Vec::new(),
            co_of: Vec::new(),
            native_slean,
            art_cache: None,
            restored_needed: Default::default(),
            failures: Default::default(),
            fork_server: Default::default(),
            fork_jobs: AtomicUsize::new(0),
            import_dynlibs: Vec::new(),
            lake_dynlib_libs: Default::default(),
            lake_loaded: Default::default(),
            module_loads: Vec::new(),
            loaded_libs: Default::default(),
        };
        if let Some(f) = fetch {
            plan.fetch_build_caches(f)?;
        }
        plan.check_supported()?;
        plan.check_acyclic()?;
        plan.compute_import_dynlibs()?;
        plan.compute_extra_deps()?;
        Ok(plan)
    }

    /// Lake's `Module.imports`: the workspace modules among module `i`'s direct imports, in the
    /// header's order.
    fn direct_imports(&self, i: usize) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        for j in self.inputs[i].imports.iter().filter_map(|(_, r)| *r) {
            if !out.contains(&j) {
                out.push(j);
            }
        }
        out
    }

    /// `collectImportsAux` (Lake/Build/Module.lean): module `i`'s `transImports` (`trans`: every
    /// transitive import) or `precompileImports` (those of libraries that `shouldPrecompile`), in
    /// Lake's order: each direct import's own, then the import itself, each module once.
    fn collect_imports(
        &self,
        i: usize,
        trans: bool,
        memo: &mut HashMap<(usize, bool), std::rc::Rc<Vec<usize>>>,
    ) -> std::rc::Rc<Vec<usize>> {
        if let Some(v) = memo.get(&(i, trans)) {
            return v.clone();
        }
        let mut set: Vec<usize> = Vec::new();
        let mut seen: HashSet<usize> = HashSet::new();
        for j in self.direct_imports(i) {
            for &k in self.collect_imports(j, trans, memo).iter() {
                if seen.insert(k) {
                    set.push(k);
                }
            }
            let m = &self.modules[j];
            let p = &self.ws.packages[m.pkg];
            if (trans || lib_should_precompile(p, &p.config.lean_libs[m.lib])) && seen.insert(j) {
                set.push(j);
            }
        }
        let set = std::rc::Rc::new(set);
        memo.insert((i, trans), set.clone());
        set
    }

    /// spec 015 FR21, spec 031 FR18: each module's `import dynlibs` as Lake's
    /// `Module.recFetchPreSetup` mixes it in (`fetchImportLibs`: each imported library's shared
    /// library once, or each imported module's own when the module's library precompiles its
    /// modules), for the shared libraries Lake built (here, by Lean's Lake, or in a downloaded
    /// archive whose traces and hashes unpacking keeps): each one's hash, from its `.hash` file. A
    /// natively precompiled library has no shared library, and native precompilation leaves it
    /// out, as it leaves out one Lake has not built.
    fn compute_import_dynlibs(&mut self) -> Result<(), String> {
        let built: Vec<bool> = self
            .ws
            .packages
            .iter()
            .map(lake_built_shared_libraries)
            .collect();
        if !built.iter().any(|b| *b) {
            return Ok(());
        }
        let mut memo = HashMap::new();
        let mut out: Vec<Option<BuildTrace>> = vec![None; self.modules.len()];
        let mut used = std::collections::BTreeSet::new();
        let mut loads: Vec<Option<(Vec<PathBuf>, Vec<PathBuf>)>> = vec![None; self.modules.len()];
        let mut loaded = std::collections::BTreeSet::new();
        for (i, slot) in out.iter_mut().enumerate() {
            let m = &self.modules[i];
            let p = &self.ws.packages[m.pkg];
            let l = &p.config.lean_libs[m.lib];
            let precompile_modules = lib_precompile_modules(p, l);
            let precompile_imports = lib_precompile_imports(p, l);
            let imps = self.collect_imports(i, precompile_imports, &mut memo);
            let mut libs: HashSet<&Name> = HashSet::new();
            let mut files: Vec<(usize, usize, PathBuf)> = Vec::new();
            let mut nodes: Vec<LibNode> = Vec::new();
            for &j in imps.iter() {
                let mj = &self.modules[j];
                let pj = &self.ws.packages[mj.pkg];
                let lj = &pj.config.lean_libs[mj.lib];
                if libs.contains(&lj.name) {
                    continue;
                }
                if l.name == lj.name {
                    // The library as a whole includes the module itself.
                    if precompile_modules {
                        files.push((mj.pkg, mj.lib, module_dynlib_file(pj, &mj.name)));
                        nodes.push(LibNode::Module(j));
                    }
                } else if precompile_imports || lib_should_precompile(pj, lj) {
                    files.push((mj.pkg, mj.lib, lib_shared_file(pj, lj)));
                    nodes.push(LibNode::Shared(mj.pkg, mj.lib));
                    libs.insert(&lj.name);
                }
            }
            // spec 015 FR21: a module importing a library whose code needs C (`lake_loaded`)
            // loads what Lake would load: every library it imports, in Lake's order.
            if files
                .iter()
                .any(|(pk, lb, _)| self.lake_loaded.contains(&(*pk, *lb)))
            {
                let (dynlibs, plugins, libs_loaded) = self.load_order(&nodes, &mut memo)?;
                if !(dynlibs.is_empty() && plugins.is_empty()) {
                    loaded.extend(libs_loaded);
                    loads[i] = Some((dynlibs, plugins));
                }
            }
            let mut trace = BuildTrace::nil("import dynlibs");
            let mut any = false;
            for (pk, lb, file) in files {
                if !built[pk] {
                    continue;
                }
                // A shared library Lake has not built (a library's own, which Lake links only for
                // an importer outside it: a release archive often lacks it) is left out, as native
                // precompilation leaves out its own: the importer's trace is slean's then, and the
                // importer is built natively when it must be.
                let hash_file = PathBuf::from(format!("{}.hash", file.display()));
                let Some(hash) = std::fs::read_to_string(&hash_file)
                    .ok()
                    .and_then(|s| Hash::from_hex(s.trim()))
                else {
                    continue;
                };
                trace = trace.mix(BuildTrace::of_hash(hash, file.display().to_string()));
                used.insert((pk, lb));
                any = true;
            }
            if any {
                *slot = Some(trace);
            }
        }
        self.import_dynlibs = out;
        // A library whose code needs C is never rebuilt natively, imported or not.
        used.extend(self.lake_loaded.iter().copied());
        self.lake_dynlib_libs = used;
        self.module_loads = loads;
        self.loaded_libs = loaded;
        Ok(())
    }

    /// The shared library of a [`LibNode`] (`Module.dynlibFile`, `LeanLib.sharedLibFile`) and
    /// whether it is a plugin (a module's always; a library's when `LeanLib.isPlugin`: one root,
    /// whose initialization stem is the library's name).
    fn lib_node_file(&self, n: LibNode) -> (PathBuf, bool, (usize, usize)) {
        match n {
            LibNode::Module(j) => {
                let m = &self.modules[j];
                let p = &self.ws.packages[m.pkg];
                (module_dynlib_file(p, &m.name), true, (m.pkg, m.lib))
            }
            LibNode::Shared(pk, lb) => {
                let p = &self.ws.packages[pk];
                let l = &p.config.lean_libs[lb];
                let name = if l.lib_name.is_empty() {
                    super::mangle::module_initialization_stem(&l.name, p.id().as_deref())
                } else {
                    l.lib_name.clone()
                };
                let plugin = l.roots.len() == 1
                    && name
                        == super::mangle::module_initialization_stem(
                            &l.roots[0],
                            p.id().as_deref(),
                        );
                (lib_shared_file(p, l), plugin, (pk, lb))
            }
        }
    }

    /// `Dynlib.deps` of a [`LibNode`], as Lake links it: a module's (`Module.recBuildDynlib`:
    /// `fetchImportLibs` of its direct imports, with precompiled modules and imports) or a
    /// library's (`LeanLib.recBuildShared`: the shared library of each other library its modules'
    /// transitive imports belong to).
    fn lib_node_deps(
        &self,
        n: LibNode,
        memo: &mut HashMap<(usize, bool), std::rc::Rc<Vec<usize>>>,
    ) -> Vec<LibNode> {
        let mut out = Vec::new();
        let mut libs: HashSet<(usize, usize)> = HashSet::new();
        match n {
            LibNode::Module(j) => {
                let own = (self.modules[j].pkg, self.modules[j].lib);
                for k in self.direct_imports(j) {
                    let key = (self.modules[k].pkg, self.modules[k].lib);
                    if key == own {
                        out.push(LibNode::Module(k));
                    } else if libs.insert(key) {
                        out.push(LibNode::Shared(key.0, key.1));
                    }
                }
            }
            LibNode::Shared(pk, lb) => {
                libs.insert((pk, lb));
                let mods: Vec<usize> = (0..self.modules.len())
                    .filter(|&j| self.modules[j].pkg == pk && self.modules[j].lib == lb)
                    .collect();
                for j in mods {
                    for &k in self.collect_imports(j, true, memo).iter() {
                        let key = (self.modules[k].pkg, self.modules[k].lib);
                        if libs.insert(key) {
                            out.push(LibNode::Shared(key.0, key.1));
                        }
                    }
                }
            }
        }
        out
    }

    /// `computeModuleDeps` over a module's imported libraries (`mkLoadOrder`: each library after
    /// its dependencies, depth first): the `dynlibs` and the `plugins` of its setup, the toolchain's
    /// `libLake_shared` first among the plugins on Linux and macOS, and the libraries loaded. `Err`
    /// when one of them is not there to load (Lake would build it), or is a library unpacked from
    /// a downloaded archive or linked with one (spec 031 FR18: never loaded, and Lake's own build
    /// links the latter without the archive's, so their importers' traces are Lake's).
    #[allow(clippy::type_complexity)]
    fn load_order(
        &self,
        nodes: &[LibNode],
        memo: &mut HashMap<(usize, bool), std::rc::Rc<Vec<usize>>>,
    ) -> Result<(Vec<PathBuf>, Vec<PathBuf>, Vec<(usize, usize)>), String> {
        fn go(
            plan: &Plan,
            n: LibNode,
            seen: &mut HashSet<PathBuf>,
            order: &mut Vec<LibNode>,
            memo: &mut HashMap<(usize, bool), std::rc::Rc<Vec<usize>>>,
        ) {
            let (file, _, _) = plan.lib_node_file(n);
            if !seen.insert(file) {
                return;
            }
            for d in plan.lib_node_deps(n, memo) {
                go(plan, d, seen, order, memo);
            }
            order.push(n);
        }
        let mut seen = HashSet::new();
        let mut order = Vec::new();
        for &n in nodes {
            go(self, n, &mut seen, &mut order, memo);
        }
        // spec 031 FR18: an archive's libraries, and those linked with one (their initializers
        // would call the archive's), are never loaded, and Lake's build links the latter without
        // the archive's: their importers' traces are Lake's to compute (veil, whose lean-smt links
        // lean-cvc5's release: a native no-op rebuilt 39 modules).
        for &n in &order {
            let (file, _, _) = self.lib_node_file(n);
            // (Its dependencies come first in `order`: one of them archived returned already.)
            if super::archive::in_archive(&file) {
                return Err(format!(
                    "{}: a downloaded archive's library, or one linked with it, which is never loaded (FR18)",
                    file.display()
                ));
            }
        }
        let (mut dynlibs, mut plugins, mut libs) = (Vec::new(), Vec::new(), Vec::new());
        for n in order {
            let (file, plugin, key) = self.lib_node_file(n);
            if !file.is_file() {
                return Err(format!(
                    "{}: a shared library Lake would build to load is missing",
                    file.display()
                ));
            }
            if plugin {
                plugins.push(file);
            } else {
                dynlibs.push(file);
            }
            libs.push(key);
        }
        if (cfg!(target_os = "linux") || cfg!(target_os = "macos"))
            && !(plugins.is_empty() && dynlibs.is_empty())
        {
            let ext = if cfg!(target_os = "macos") {
                "dylib"
            } else {
                "so"
            };
            plugins.insert(
                0,
                self.toolchain
                    .sysroot
                    .join("lib")
                    .join("lean")
                    .join(format!("libLake_shared.{ext}")),
            );
        }
        Ok((dynlibs, plugins, libs))
    }

    /// spec 031 FR29: the build caches Lake's `extraDep` job of each package the plan reaches would
    /// fetch first (`Package.maybeFetchBuildCache`: a dependency without a build directory that
    /// prefers its GitHub release or has a Reservoir scope), fetched at once, each in a thread of
    /// its own as Lake's jobs run. A GitHub release that fails to fetch warns in `extraDep`, which
    /// `--wfail` makes a failure: Lake's build reports it.
    fn fetch_build_caches(&mut self, f: &FetchOpts) -> Result<(), String> {
        let no_cache = lake_no_cache();
        let toolchain = super::build_cache::lake_toolchain(&f.lean_toolchain);
        let mut reached: Vec<usize> = self.modules.iter().map(|m| m.pkg).collect();
        reached.sort_unstable();
        reached.dedup();
        let wanted: Vec<usize> = reached
            .into_iter()
            .filter(|&p| {
                super::build_cache::should_fetch(&self.ws.packages[p], no_cache, &toolchain)
            })
            .collect();
        if wanted.is_empty() {
            return Ok(());
        }
        let target = self.toolchain.target.clone();
        let fetched: Vec<(usize, Option<super::build_cache::Fetched>)> = std::thread::scope(|s| {
            let handles: Vec<_> = wanted
                .iter()
                .map(|&p| {
                    let pkg = &self.ws.packages[p];
                    let (target, toolchain) = (&target, &toolchain);
                    (
                        p,
                        s.spawn(move || super::build_cache::fetch(pkg, target, toolchain)),
                    )
                })
                .collect();
            handles
                .into_iter()
                .map(|(p, h)| (p, h.join().ok()))
                .collect()
        });
        for (p, ft) in fetched {
            let Some(ft) = ft else {
                return Err(format!(
                    "{}: its build cache fetch panicked",
                    self.ws.packages[p].pretty_name()
                ));
            };
            if !ft.ok && ft.release && f.wfail {
                return Err(format!(
                    "{}: a GitHub release that failed to fetch, with --wfail",
                    self.ws.packages[p].pretty_name()
                ));
            }
            self.ws.packages[p].build_cache = Some(ft);
        }
        Ok(())
    }

    /// Refuses a plan whose imports form a cycle (a module importing itself included): Lake
    /// reports it in the module's job (`module imports itself`, `build cycle detected`), which
    /// the native report does not reproduce.
    fn check_acyclic(&self) -> Result<(), String> {
        let n = self.modules.len();
        let mut indegree: Vec<usize> = self.deps.iter().map(|d| d.len()).collect();
        let mut rdeps: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, ds) in self.deps.iter().enumerate() {
            for &d in ds {
                rdeps[d].push(i);
            }
        }
        let mut ready: Vec<usize> = (0..n).filter(|&i| indegree[i] == 0).collect();
        let mut done = 0;
        while let Some(i) = ready.pop() {
            done += 1;
            for &r in &rdeps[i] {
                indegree[r] -= 1;
                if indegree[r] == 0 {
                    ready.push(r);
                }
            }
        }
        match (0..n).find(|&i| indegree[i] > 0) {
            Some(i) if done < n => Err(format!("import cycle through {}", self.modules[i].name)),
            _ => Ok(()),
        }
    }

    /// The number of jobs Lake's monitor counts for building this plan (`lake build`'s
    /// `Build completed successfully (N jobs).`): each package's `extraDep`, the jobs of the targets
    /// only Lake evaluates that the libraries need (spec 031 FR20), two per module (the
    /// module and its `irArts`), each object file and executable (spec 031 FR17), and each library
    /// target's `default` facet.
    /// spec 031 FR56: counts package `pkg`'s `extraDep` job among Lake's when no module of the plan
    /// already does (a `setup-file` of a file whose package builds none of its imports).
    pub fn count_package_job(&mut self, pkg: usize) {
        if !self.modules.iter().any(|m| m.pkg == pkg) {
            self.lake_pkgs += 1;
        }
    }

    pub fn lake_job_count(&self) -> usize {
        self.lake_pkg_count()
            + 2 * self.modules.len()
            + self.cos.len()
            + self.exes.len()
            + self.statics.len()
            + self.ltars.len()
            + self.nocos.len()
            + self.lake_targets
    }

    /// Reserves the next `n` job numbers (Lake's `[k/N]`, which count the packages' `extraDep`
    /// jobs first) and returns the first; without Lake's output, counts one module instead.
    fn take_index(&self, counter: &AtomicUsize, opts: &BuildOptions, n: usize) -> usize {
        if opts.lake_output {
            self.lake_pkg_count() + counter.fetch_add(n, Ordering::Relaxed) + 1
        } else {
            counter.fetch_add(1, Ordering::Relaxed) + 1
        }
    }

    /// The jobs Lake numbers before any module's: each package's `extraDep`, then the jobs of the
    /// targets only Lake evaluates (spec 031 FR20).
    fn lake_pkg_count(&self) -> usize {
        self.lake_pkgs + self.lake_fetch_jobs() + self.lake_custom.len()
    }

    /// spec 031 FR29: the optional jobs of the build caches the plan fetched (each before its
    /// package's `extraDep`).
    fn lake_fetch_jobs(&self) -> usize {
        self.ws
            .packages
            .iter()
            .filter(|p| p.build_cache.is_some())
            .count()
    }

    /// A failed module job as Lake reports it: `✖ [k/N] Building M (time)`, then its whole log,
    /// which starts with `fetchImportInfo`'s module-system warnings (logged before `lean` runs).
    /// `index` is the module job's ([`Plan::take_index`]).
    fn lake_report_failed(
        &self,
        index: usize,
        name: &str,
        ms: u64,
        log: &[LogEntry],
        opts: &BuildOptions,
    ) {
        let pre = self
            .by_name
            .get(&super::config::legal_or_simple_name(name))
            .map(|&i| self.module_system_warnings(i))
            .unwrap_or_default();
        let log: Vec<&LogEntry> = pre.iter().chain(log.iter()).collect();
        let icon = lake_icon(log.iter().map(|e| e.level.as_str())).unwrap_or('✖');
        let time = if ms > 0 {
            format!(" ({})", lake_format_time(ms))
        } else {
            String::new()
        };
        let mut out = format!(
            "{icon} [{index}/{}] Building {name}{time}\n",
            self.lake_job_count()
        );
        for e in log {
            out.push_str(&format!("{}: {}\n", e.level, e.message));
        }
        if opts.verbose {
            out.push_str(&self.lake_ran(index + 1, &format!("{name}:irArts")));
        }
        lake_write(opts, &out);
    }

    /// `fetchImportInfo`'s module-system warnings for module `i` (Lake logs them in the module's
    /// job and its `irArts` job on every build): a file without a `module` header importing a
    /// module designed for the module system, unless non-modules are allowed.
    fn module_system_warnings(&self, i: usize) -> Vec<LogEntry> {
        let inp = &self.inputs[i];
        let m = &self.modules[i];
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        if inp.header.is_module || l.lean.allow_non_modules || p.config.lean.allow_non_modules {
            return Vec::new();
        }
        let file = m
            .lean_file
            .strip_prefix(&p.dir)
            .unwrap_or(&m.lean_file)
            .display()
            .to_string();
        let mut out = Vec::new();
        for (imp, target) in &inp.imports {
            let Some(j) = *target else { continue };
            let mj = &self.modules[j];
            let pj = &self.ws.packages[mj.pkg];
            let lj = &pj.config.lean_libs[mj.lib];
            if !(lj.lean.requires_module_system || pj.config.lean.requires_module_system) {
                continue;
            }
            let message = if mj.pkg == m.pkg {
                format!(
                    "{file}: missing `module` header as required by the `requiresModuleSystem` option"
                )
            } else {
                format!(
                    "{file}: imports `{}` from package `{}`, which is designed for use with the module system; consider adding `module` to the start of this file",
                    imp.module, pj.config.orig_name
                )
            };
            out.push(LogEntry {
                level: "warning".into(),
                message,
            });
        }
        out
    }

    /// A module job as Lake's monitor reports it (`reportJob`): shown when it was built (with
    /// its time) or its log has entries at `info` or above (`trace` too when verbose), then the
    /// log. `index` is the module job's ([`Plan::take_index`]); its `irArts` job follows it.
    /// Notes `caption` among the build's failed jobs (`MonitorState.failures`).
    fn note_failure(&self, caption: &str) {
        self.failures
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(caption.to_string());
    }

    fn lake_report(
        &self,
        index: usize,
        verb: &str,
        name: &str,
        ms: Option<u64>,
        log: &[LogEntry],
        opts: &BuildOptions,
    ) {
        let i = self
            .by_name
            .get(&super::config::legal_or_simple_name(name))
            .copied();
        let pre = i
            .map(|i| self.module_system_warnings(i))
            .unwrap_or_default();
        // spec 031 FR24: a log with an entry at `failLv` fails the job: shown whole (`outLv` is
        // trace then), its verb the failing one, its caption among the failures.
        let failed = opts.fails(pre.iter().chain(log.iter()).map(|e| e.level.as_str()));
        let verb = if failed {
            self.note_failure(name);
            failing_verb(verb)
        } else {
            verb
        };
        let out_rank = if failed { 0 } else { opts.out_rank() };
        let shown: Vec<&LogEntry> = pre
            .iter()
            .chain(log.iter())
            .filter(|e| level_rank(&e.level) >= out_rank)
            .collect();
        // Without output, a job shows only as progress, which quiet turns off.
        // Without output, a job shows only as progress, which quiet turns off; verbose shows every
        // job (`minAction := .unknown`).
        if shown.is_empty() && (ms.is_none() || opts.quiet) && !opts.verbose {
            return;
        }
        // A trace entry (shown when verbose) has Lake's info icon too.
        let icon = lake_icon(shown.iter().map(|e| e.level.as_str()))
            .unwrap_or(if shown.is_empty() { '✔' } else { 'ℹ' });
        let time = ms
            .filter(|ms| *ms > 0)
            .map(|ms| format!(" ({})", lake_format_time(ms)))
            .unwrap_or_default();
        let mut out = format!(
            "{icon} [{index}/{}] {verb} {name}{time}\n",
            self.lake_job_count()
        );
        for e in shown {
            out.push_str(&format!("{}: {}\n", e.level, e.message));
        }
        // The `irArts` job logs the same import warnings, so Lake shows it too (and every job
        // when verbose); they fail it as they fail the module's. (spec 031 FR83: a postponed
        // module's `irArts` job runs `leanir` and shows itself.)
        let postponed = i.is_some_and(|i| self.postponed(i));
        let ir_failed = !postponed && opts.fails(pre.iter().map(|e| e.level.as_str()));
        let ir_rank = if ir_failed { 0 } else { opts.out_rank() };
        let ir_shown: Vec<&LogEntry> = pre
            .iter()
            .filter(|e| level_rank(&e.level) >= ir_rank)
            .collect();
        if postponed {
        } else if !ir_shown.is_empty() {
            let caption = format!("{name}:irArts");
            let verb = if ir_failed {
                self.note_failure(&caption);
                "Running"
            } else {
                "Ran"
            };
            let icon = lake_icon(ir_shown.iter().map(|e| e.level.as_str())).unwrap_or('ℹ');
            out.push_str(&format!(
                "{icon} [{}/{}] {verb} {caption}\n",
                index + 1,
                self.lake_job_count()
            ));
            for e in ir_shown {
                out.push_str(&format!("{}: {}\n", e.level, e.message));
            }
        } else if opts.verbose {
            out.push_str(&self.lake_ran(index + 1, &format!("{name}:irArts")));
        }
        lake_write(opts, &out);
    }

    /// A job other than a module's (an object file, an executable) as Lake's monitor reports it
    /// (`reportJob`): shown when it built (with its time), when its log has entries at the output
    /// level, and always when verbose.
    fn lake_report_job(
        &self,
        index: usize,
        verb: &str,
        caption: &str,
        ms: Option<u64>,
        log: &[LogEntry],
        opts: &BuildOptions,
    ) {
        // spec 031 FR24: as a module job's (`lake_report`).
        let failed = opts.fails(log.iter().map(|e| e.level.as_str()));
        let verb = if failed {
            self.note_failure(caption);
            failing_verb(verb)
        } else {
            verb
        };
        let out_rank = if failed { 0 } else { opts.out_rank() };
        let shown: Vec<&LogEntry> = log
            .iter()
            .filter(|e| level_rank(&e.level) >= out_rank)
            .collect();
        if shown.is_empty() && (ms.is_none() || opts.quiet) && !opts.verbose {
            return;
        }
        let icon = lake_icon(shown.iter().map(|e| e.level.as_str()))
            .unwrap_or(if shown.is_empty() { '✔' } else { 'ℹ' });
        let time = ms
            .filter(|ms| *ms > 0)
            .map(|ms| format!(" ({})", lake_format_time(ms)))
            .unwrap_or_default();
        let mut out = format!(
            "{icon} [{index}/{}] {verb} {caption}{time}\n",
            self.lake_job_count()
        );
        for e in shown {
            out.push_str(&format!("{}: {}\n", e.level, e.message));
        }
        lake_write(opts, &out);
    }

    /// A failed job other than a module's: `✖ [k/N] Building caption (time)`, then its whole log.
    fn lake_report_job_failed(
        &self,
        index: usize,
        caption: &str,
        ms: u64,
        log: &[LogEntry],
        opts: &BuildOptions,
    ) {
        let icon = lake_icon(log.iter().map(|e| e.level.as_str())).unwrap_or('✖');
        let time = if ms > 0 {
            format!(" ({})", lake_format_time(ms))
        } else {
            String::new()
        };
        let mut out = format!(
            "{icon} [{index}/{}] Building {caption}{time}\n",
            self.lake_job_count()
        );
        for e in log {
            out.push_str(&format!("{}: {}\n", e.level, e.message));
        }
        lake_write(opts, &out);
    }

    /// A job without output, as Lake's verbose monitor shows it.
    fn lake_ran(&self, index: usize, caption: &str) -> String {
        format!("✔ [{index}/{}] Ran {caption}\n", self.lake_job_count())
    }

    /// The jobs Lake's verbose monitor shows before any module's: the job computation (`[0/N]`)
    /// and each package's `extraDep`, in the order Lake registers them (a package when the walk
    /// from the targets first reaches one of its modules, before their imports), each preceded by
    /// its package's build cache fetch (spec 031 FR29: optional, shown when verbose); an `extraDep`
    /// whose fetch failed shows its warning without `-v` too.
    fn lake_report_start(&self, opts: &BuildOptions) {
        if !opts.lake_output {
            return;
        }
        let mut out = String::new();
        // spec 031 FR80: a library target whose module collection reaches a module whose source
        // cannot be read (`recCollectLocalModules`): the job computation fails with Lake's error.
        let bad_libs: Vec<String> = self
            .lib_targets
            .iter()
            .filter(|&&(pi, li)| {
                self.modules
                    .iter()
                    .zip(&self.inputs)
                    .any(|(m, inp)| m.pkg == pi && m.lib == li && inp.unreadable.is_some())
            })
            .map(|&(pi, li)| self.ws.packages[pi].config.lean_libs[li].name.to_string())
            .collect();
        if !bad_libs.is_empty() {
            self.note_failure("job computation");
            out.push_str(&format!(
                "✖ [0/{}] Running job computation\n",
                self.lake_job_count()
            ));
            for l in bad_libs {
                out.push_str(&format!(
                    "error: {l}: some modules have bad imports or could not be read\n"
                ));
            }
        } else if opts.verbose {
            out.push_str(&self.lake_ran(0, "job computation"));
        }
        let mut seen = vec![false; self.modules.len()];
        let mut pkgs: Vec<usize> = Vec::new();
        let mut stack: Vec<usize> = self.root_order.iter().rev().copied().collect();
        while let Some(i) = stack.pop() {
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            if !pkgs.contains(&self.modules[i].pkg) {
                pkgs.push(self.modules[i].pkg);
            }
            stack.extend(self.deps[i].iter().rev());
        }
        let mut k = 1;
        for p in pkgs {
            let pkg = &self.ws.packages[p];
            let caption = format!("{}:extraDep", pkg.base_name);
            let mut entry = None;
            if let Some(f) = &pkg.build_cache {
                if opts.verbose {
                    out.push_str(&self.lake_optional_job(k, f));
                }
                k += 1;
                entry = f.extra_dep_entry(opts.verbose);
            }
            match entry {
                Some(e) => {
                    if !out.is_empty() {
                        lake_write(opts, &out);
                        out.clear();
                    }
                    self.lake_report_job(k, "Ran", &caption, None, &[e], opts);
                }
                None if opts.verbose => out.push_str(&self.lake_ran(k, &caption)),
                None => {}
            }
            k += 1;
        }
        if !out.is_empty() {
            lake_write(opts, &out);
        }
        self.lake_report_custom(opts);
    }

    /// spec 031 FR29: a build cache fetch's optional job as Lake's verbose monitor shows it
    /// (`(Optional) Fetched dep:optRelease`, `✖ … (Optional) Fetching …` when it failed), its time
    /// the download's, then its whole log.
    fn lake_optional_job(&self, index: usize, f: &super::build_cache::Fetched) -> String {
        let (icon, verb) = if f.ok {
            (if f.log.is_empty() { '✔' } else { 'ℹ' }, f.verb)
        } else {
            ('✖', "Fetching")
        };
        let time = if f.ms > 0 {
            format!(" ({})", lake_format_time(f.ms))
        } else {
            String::new()
        };
        let mut s = format!(
            "{icon} [{index}/{}] (Optional) {verb} {}{time}\n",
            self.lake_job_count(),
            f.caption
        );
        for e in &f.log {
            s.push_str(&format!("{}: {}\n", e.level, e.message));
        }
        s
    }

    /// The jobs of the targets only Lake evaluates that the plan's libraries need, as Lake reported
    /// them in its probe (spec 031 FR20), numbered after the packages' `extraDep` jobs.
    fn lake_report_custom(&self, opts: &BuildOptions) {
        for (j, c) in self.lake_custom.iter().enumerate() {
            // Lake's monitor shows a job without output when its action is at least `unpack`
            // (`minAction`), with its build time (spec 031 FR20: a probe that built).
            let progress = matches!(
                c.verb.as_str(),
                "Built" | "Building" | "Fetched" | "Fetching" | "Unpacked" | "Unpacking"
            );
            self.lake_report_job(
                self.lake_pkgs + self.lake_fetch_jobs() + j + 1,
                &c.verb,
                &c.caption,
                progress.then_some(c.ms),
                &c.log,
                opts,
            );
        }
    }

    /// The jobs Lake's verbose monitor shows after the modules': each library target's
    /// `default`.
    fn lake_report_end(&self, opts: &BuildOptions) {
        if !(opts.lake_output && opts.verbose) {
            return;
        }
        let first = self.lake_pkg_count()
            + 2 * self.modules.len()
            + self.cos.len()
            + self.exes.len()
            + self.statics.len()
            + self.ltars.len()
            + self.nocos.len();
        let out: String = self
            .lake_default_jobs
            .iter()
            .enumerate()
            .map(|(j, caption)| self.lake_ran(first + j + 1, caption))
            .collect();
        lake_write(opts, &out);
    }

    fn check_supported(&mut self) -> Result<(), String> {
        let mut lake_loaded = std::collections::BTreeSet::new();
        let mut seen = HashSet::new();
        for m in &self.modules {
            if !seen.insert((m.pkg, m.lib)) {
                continue;
            }
            let p = &self.ws.packages[m.pkg];
            let l = &p.config.lean_libs[m.lib];
            let mut bad: Vec<String> = p.config.lean.unsupported.clone();
            bad.extend(l.lean.unsupported.iter().cloned());
            // spec 015 FR21, spec 031 DEC-6: a library Lake precompiles is built as any other when its
            // code is pure Lean; slean runs it on its JIT/AOT (no `.so`, no `--load-dynlib`).
            let precompiled: Vec<&str> = [
                (
                    p.config.precompile_modules || l.precompile_modules,
                    "precompileModules",
                ),
                (l.precompile_library, "precompileLibrary"),
                (
                    p.config.lean.precompile_imports || l.lean.precompile_imports,
                    "precompileImports",
                ),
            ]
            .into_iter()
            .filter_map(|(on, what)| on.then_some(what))
            .collect();
            // spec 015 FR21, spec 031 FR18: a library precompiled by a package whose shared
            // libraries Lake built (Lake's own build, Lean's Lake, or a downloaded archive's, whose
            // traces and hashes unpacking keeps) is built natively too: its importers' traces mix
            // in the hashes Lake recorded (`compute_import_dynlibs`), and a build that would
            // rebuild one of its modules goes to Lake (`lake_dynlibs_fresh`), which links the
            // library again.
            // spec 031 FR25: a precompiled library of a package that declares an `extern_lib`:
            // Lake links the library's native code into its shared libraries
            // (`Module.recBuildDynlib`), from a recipe only Lake evaluates.
            let externs = self.extern_libs(m.pkg);
            if !precompiled.is_empty() && !externs.is_empty() {
                bad.push(format!(
                    "{} with extern_lib {} (Lake builds its native code)",
                    precompiled.join(", "),
                    externs.join(", ")
                ));
            }
            if !precompiled.is_empty() {
                let mods: Vec<&Module> = self
                    .modules
                    .iter()
                    .filter(|x| x.pkg == m.pkg && x.lib == m.lib)
                    .collect();
                let clang =
                    precompile_clang_wanted(slean_config::tune::<String>("precompile").as_deref());
                if let Err(why) = precompile_natively(p, l, &mods, clang) {
                    // spec 015 FR21: code that needs C, in shared libraries Lake built: its
                    // importers load them as Lake does (`compute_import_dynlibs`), and its
                    // modules are never rebuilt natively (`lake_dynlibs_fresh`). What only
                    // linking reads (`moreLinkObjs`, `moreLinkLibs`, `dynlibs`, `plugins`) Lake
                    // has used then.
                    if !clang && externs.is_empty() && lake_built_shared_libraries(p) {
                        lake_loaded.insert((m.pkg, m.lib));
                        bad.retain(|b| {
                            !matches!(
                                b.as_str(),
                                "moreLinkObjs" | "moreLinkLibs" | "dynlibs" | "plugins"
                            )
                        });
                    } else {
                        bad.push(format!("{} ({why})", precompiled.join(", ")));
                    }
                }
            }
            // spec 031 FR15, FR47: a package whose artifact cache Lake writes (its own
            // `enableArtifactCache`, else the workspace's) is built natively and its modules'
            // outputs saved in the cache (`cache_module`). What the cache holds that Lake would
            // restore still sends a build to Lake (`artifact_cache_unconsulted`).
            // Lake's `extraDep` job of a dependency without a build directory fetches its build
            // cache first (`Package.maybeFetchBuildCache`; `LAKE_NO_CACHE` turns it off): its
            // cloud release under `preferReleaseBuild`, ...
            let no_cache = lake_no_cache();
            // (spec 031 FR29: unless the native path fetched it, `fetch_build_caches`.)
            if p.config.prefer_release_build
                && p.ws_idx != 0
                && !no_cache
                && !p.build_dir().exists()
                && p.build_cache.is_none()
            {
                bad.push("preferReleaseBuild (a release Lake fetches first)".into());
            }
            // ... else the Reservoir build of a dependency required with scope `leanprover` or
            // `leanprover-community`: medovina/natural's aesop came from its barrel in Lake and
            // from source natively.
            if p.ws_idx != 0
                && (p.scope == "leanprover" || p.scope == "leanprover-community")
                && !no_cache
                && !p.build_dir().exists()
                && p.build_cache.is_none()
            {
                bad.push("a Reservoir build Lake fetches first".into());
            }
            if !bad.is_empty() {
                return Err(format!(
                    "{}/{}: not supported by slean build yet: {}",
                    p.pretty_name(),
                    l.name,
                    bad.join(", ")
                ));
            }
        }
        self.lake_loaded = lake_loaded;
        Ok(())
    }

    /// spec 031 FR25: the `extern_lib`s package `pi` declares (as Lake's description lists them).
    fn extern_libs(&self, pi: usize) -> Vec<&str> {
        self.ws.packages[pi]
            .config
            .described_targets
            .iter()
            .filter(|t| t.kind == "extern_lib")
            .map(|t| t.name.as_str())
            .collect()
    }

    /// `LeanLib.recBuildExtraDepTargets` for every library with modules in the plan. A library
    /// that needs other targets (`needs`, `extraDepTargets`, or its package's `extraDepTargets`)
    /// may depend on custom targets defined in Lean code, which only Lake can evaluate: its trace
    /// is delegated to Lake (see `solve_extra_dep`).
    fn compute_extra_deps(&mut self) -> Result<(), String> {
        let mut libs: Vec<(usize, usize)> = self.modules.iter().map(|m| (m.pkg, m.lib)).collect();
        libs.sort_unstable();
        libs.dedup();
        for (pi, li) in libs {
            let p = &self.ws.packages[pi];
            let l = &p.config.lean_libs[li];
            let delegated = !p.config.extra_dep_targets.is_empty()
                || !l.extra_dep_targets.is_empty()
                || !l.needs.is_empty();
            let e = if delegated {
                ExtraDep::Delegated(OnceLock::new())
            } else {
                let pkg_extra = BuildTrace::nil(format!("@{}:extraDep", p.base_name));
                ExtraDep::Native(
                    BuildTrace::nil(format!("{}/{}:extraDep", p.base_name, l.name)).mix(pkg_extra),
                )
            };
            self.extra_dep.insert((pi, li), e);
        }
        Ok(())
    }

    /// The captions of the jobs the plan runs itself: its modules' (and their `irArts`), their
    /// object files', its executables' and static libraries'.
    fn native_captions(&self) -> HashSet<String> {
        let mut out = HashSet::new();
        for m in &self.modules {
            out.insert(m.name.to_string());
            out.insert(format!("{}:irArts", m.name));
        }
        for &m in self.cos.iter().chain(&self.nocos) {
            out.insert(format!("{}:c.o", self.modules[m].name));
        }
        for e in &self.exes {
            out.insert(format!("{}:exe", e.name));
        }
        for s in &self.statics {
            out.insert(format!("{}:static", s.name));
        }
        out
    }

    /// The libraries of the plan whose `extraDep` only Lake evaluates (they need custom targets),
    /// to probe (spec 031 FR20): each package's directory (canonical) and the library's name.
    pub fn probes_needed(&self) -> Vec<(PathBuf, String)> {
        let mut libs: Vec<(usize, usize)> = self
            .extra_dep
            .iter()
            .filter(|(_, e)| matches!(e, ExtraDep::Delegated(_)))
            .map(|(k, _)| *k)
            .collect();
        libs.sort_unstable();
        libs.into_iter()
            .map(|(pi, li)| {
                let p = &self.ws.packages[pi];
                let dir = std::fs::canonicalize(&p.dir).unwrap_or_else(|_| p.dir.clone());
                (dir, p.config.lean_libs[li].name.to_string())
            })
            .collect()
    }

    /// Lake's probes of those libraries (spec 031 FR20): each library takes its probed `extraDep`
    /// trace, and the plan counts and reports the probed jobs (each caption once). `Err` when a
    /// probe is stale (a target only Lake builds needs building, or a job failed): Lake's own build
    /// decides then.
    pub fn apply_probes(&mut self, probes: Vec<(PathBuf, LakeProbe)>) -> Result<(), String> {
        let pkg_extra: Vec<String> = self
            .ws
            .packages
            .iter()
            .map(|q| format!("{}:extraDep", q.base_name))
            .collect();
        for (dir, probe) in probes {
            let key = self.extra_dep.keys().copied().find(|&(pi, li)| {
                let p = &self.ws.packages[pi];
                std::fs::canonicalize(&p.dir).unwrap_or_else(|_| p.dir.clone()) == dir
                    && p.config.lean_libs[li].name.to_string() == probe.lib
            });
            let Some((pi, li)) = key else {
                return Err(format!(
                    "{}: a probe of a library not in the plan",
                    probe.lib
                ));
            };
            let p = &self.ws.packages[pi];
            let l = &p.config.lean_libs[li];
            if probe.stale {
                return Err(format!(
                    "{}/{}: a target only Lake builds needs building",
                    p.pretty_name(),
                    l.name
                ));
            }
            let caption = format!("{}/{}:extraDep", p.base_name, l.name);
            // spec 031 FR58: a job the plan runs itself (a module, its object file, an executable
            // or static library the build also asks for) is one job in Lake (memoized by its key):
            // the probe's fetch of it is not another.
            let native = self.native_captions();
            let jobs = probe
                .jobs
                .into_iter()
                .filter(|j| {
                    let c = j
                        .caption
                        .trim_end_matches(" (with exports)")
                        .trim_end_matches(" (without exports)");
                    !native.contains(c)
                })
                .collect();
            add_probe_jobs(&mut self.lake_custom, jobs, &pkg_extra);
            self.extra_dep.insert(
                (pi, li),
                ExtraDep::Native(BuildTrace::of_hash(probe.trace, caption)),
            );
        }
        Ok(())
    }

    /// The library's `extraDep` trace, solving a delegated one on first use.
    fn extra_dep_trace(&self, i: usize, info: &ImportInfo) -> Result<BuildTrace, String> {
        let m = &self.modules[i];
        match &self.extra_dep[&(m.pkg, m.lib)] {
            ExtraDep::Native(t) => Ok(t.clone()),
            ExtraDep::Delegated(cell) => cell.get_or_init(|| self.solve_extra_dep(i, info)).clone(),
        }
    }

    /// Recovers a delegated `extraDep` trace from one module's `depHash` as Lake computes it
    /// (`lake query +M:depHash`): every other input of that hash is known, and `mixHash` is a
    /// bijection in each argument, so the one unknown hash is determined exactly. The result is
    /// cached by the package directory's file metadata, the lakefile and the toolchain, since
    /// custom targets read files of their package; every other module of the library then checks
    /// it against its own trace.
    fn solve_extra_dep(&self, i: usize, info: &ImportInfo) -> Result<BuildTrace, String> {
        let m = &self.modules[i];
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        let key = format!("{}/{}", p.base_name, l.name);
        let caption = format!("{key}:extraDep (delegated to Lake)");
        let fingerprint = package_fingerprint(&p.dir, &self.toolchain.githash);
        // In the user's cache directory, keyed by the workspace root: `lake` writes only what Lake
        // writes in the workspace (spec 031 FR3).
        let cache_file = slean_cache_dir().join("delegated").join(format!(
            "{}.json",
            Hash::of_text(&self.ws.root_dir.to_string_lossy()).hex()
        ));
        let _guard = DELEGATED_CACHE_LOCK.lock().unwrap();
        let mut cache: Map<String, Value> = std::fs::read_to_string(&cache_file)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default();
        if let Some(e) = cache.get(&key)
            && e.get("fingerprint").and_then(Value::as_str) == Some(&fingerprint.hex())
            && let Some(h) = e
                .get("hash")
                .and_then(Value::as_str)
                .and_then(Hash::from_hex)
        {
            return Ok(BuildTrace::of_hash(h, caption));
        }
        let out = std::process::Command::new(&self.toolchain.lake)
            .arg("query")
            .arg(format!("+{}:depHash", m.name))
            .arg("--json")
            .current_dir(&self.ws.root_dir)
            .output()
            .map_err(|e| format!("running {}: {e}", self.toolchain.lake.display()))?;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let lake_hash = stdout
            .lines()
            .rev()
            .find_map(|l| serde_json::from_str::<String>(l.trim()).ok())
            .and_then(|s| Hash::from_hex(&s))
            .ok_or_else(|| {
                format!(
                    "{key}: `lake query +{}:depHash` gave no hash:\n{stdout}{}",
                    m.name,
                    String::from_utf8_lossy(&out.stderr)
                )
            })?;
        // depHash = fold mix [deps, rest...] from nil, with deps = mix(mix(nil, extraDep), imports).
        let t = self.dep_trace_with(i, info, BuildTrace::nil("<unknown>"));
        let mut acc = lake_hash;
        for rest in t.inputs[1..].iter().rev() {
            acc = unmix_left(acc, rest.hash);
        }
        let deps = unmix_right(acc, Hash::NIL);
        let extra = unmix_right(unmix_left(deps, info.trace.hash), Hash::NIL);
        cache.insert(
            key,
            json!({"fingerprint": fingerprint.hex(), "hash": extra.hex()}),
        );
        if let Some(d) = cache_file.parent() {
            let _ = std::fs::create_dir_all(d);
        }
        let _ = std::fs::write(
            &cache_file,
            serde_json::to_string_pretty(&Value::Object(cache)).unwrap(),
        );
        Ok(BuildTrace::of_hash(extra, caption))
    }

    /// `Module.recFetchPreSetup`'s trace: the module's `depHash` and its inputs.
    fn dep_trace(&self, i: usize, info: &ImportInfo) -> Result<BuildTrace, String> {
        let extra = self.extra_dep_trace(i, info)?;
        Ok(self.dep_trace_with(i, info, extra))
    }

    fn dep_trace_with(&self, i: usize, info: &ImportInfo, extra: BuildTrace) -> BuildTrace {
        let m = &self.modules[i];
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        let input = &self.inputs[i];
        let deps = BuildTrace::nil("deps").mix(extra).mix(info.trace.clone());
        // spec 015 FR21, spec 031 FR18: the shared libraries Lake built that the module's imports
        // need (`compute_import_dynlibs`).
        let import_dynlibs = self
            .import_dynlibs
            .get(i)
            .cloned()
            .flatten()
            .unwrap_or_else(|| BuildTrace::nil("import dynlibs"));
        let libs = BuildTrace::nil("libs")
            .mix(import_dynlibs)
            .mix(BuildTrace::nil("package external libraries"))
            .mix(BuildTrace::nil("module dynlibs"))
            .mix(BuildTrace::nil("module plugins"));
        let mut t = BuildTrace::nil(m.name.to_string()).mix(deps).mix(libs);
        if p.lib_platform_independent(l) == Some(false) {
            t = t.mix(BuildTrace::of_hash(
                Hash::of_string(&self.toolchain.target),
                self.toolchain.target.clone(),
            ));
        }
        t = t.mix(self.toolchain.lean_trace());
        t = t.mix(input.trace.clone());
        let opts = p.lib_lean_options(l);
        let mut ot = BuildTrace::nil("options");
        for (n, v) in &opts.0 {
            let s = format!("-D{n}={}", v.as_cli_flag_value());
            ot = ot.mix(BuildTrace::of_hash(Hash::of_string(&s), s));
        }
        t = t.mix(ot);
        let is_module = input.header.is_module;
        t = t.mix(BuildTrace::of_hash(
            pure_hash_bool(is_module),
            format!("isModule: {is_module}"),
        ));
        t = t.mix(BuildTrace::of_hash(
            m.name.pure_hash(),
            format!("Module.name: {}", m.name),
        ));
        let id = p.id();
        t = t.mix(BuildTrace::of_hash(
            pure_hash_option_string(id.as_deref()),
            format!(
                "Package.id?: {}",
                match &id {
                    Some(s) => format!("(some {})", add_paren_heuristic(s)),
                    None => "none".into(),
                }
            ),
        ));
        let args = p.lib_lean_args(l);
        t.mix(BuildTrace::of_hash(
            pure_hash_string_array(&args),
            format!("Module.leanArgs: #[{}]", args.join(", ")),
        ))
    }

    /// `fetchImportInfo`.
    fn import_info(&self, i: usize, done: &[OnceLock<Done>]) -> Result<ImportInfo, String> {
        let m = &self.modules[i];
        // Lake names the module by `relLeanFile` (`relPathFrom pkg.dir leanFile`).
        let file = rel_path_from(&self.ws.packages[m.pkg].dir, &m.lean_file);
        self.import_info_for(&m.name, &file, &self.inputs[i].header, done)
    }

    fn import_info_for(
        &self,
        name: &Name,
        file: &Path,
        header: &Header,
        done: &[OnceLock<Done>],
    ) -> Result<ImportInfo, String> {
        let non_module = !header.is_module;
        let mut info = ImportInfo::nil(name);
        for imp in &header.imports {
            if &imp.module == name {
                return Err(format!("{}: module imports itself", file.display()));
            }
            let mods = self.ws.find_modules(&imp.module);
            if mods.is_empty() {
                continue;
            }
            let id = self.by_name[&imp.module];
            let export = |j: usize| -> Result<&ExportInfo, String> {
                let d = done[j].get().expect("imports are processed first");
                d.export
                    .as_ref()
                    .ok_or_else(|| format!("bad import '{}'", imp.module))
            };
            let e = export(id)?;
            // spec 031 FR56: every provider's disambiguation hash must agree; the first's
            // artifacts are imported.
            if mods.len() > 1 {
                let ids: Vec<usize> = std::iter::once(id)
                    .chain(
                        self.alternates
                            .get(&imp.module)
                            .into_iter()
                            .flatten()
                            .copied(),
                    )
                    .collect();
                let hashes = ids
                    .iter()
                    .map(|&j| Ok(export(j)?.disambiguation_hash(non_module, imp)))
                    .collect::<Result<Vec<Hash>, String>>()?;
                if hashes.iter().any(|h| *h != hashes[0]) {
                    let mut msg = format!(
                        "{}: could not disambiguate the module `{}`; multiple packages provide distinct definitions:",
                        file.display(),
                        imp.module
                    );
                    for (&j, h) in ids.iter().zip(&hashes) {
                        let p = &self.ws.packages[self.modules[j].pkg];
                        msg.push_str(&format!("\n  {} (hash: {h})", p.discriminant()));
                    }
                    return Err(msg);
                }
            }
            info.add_import(non_module, imp, e);
        }
        Ok(info)
    }

    /// `fetchTransImportArts`: the artifacts of every transitively imported module that the
    /// module needs, for its `setup.json`.
    fn trans_import_arts(
        &self,
        i: usize,
        direct: &HashMap<Name, Vec<Vec<PathBuf>>>,
        done: &[OnceLock<Done>],
    ) -> BTreeMap<String, Vec<Vec<PathBuf>>> {
        self.trans_import_arts_for(
            self.inputs[i].header.is_module,
            &self.inputs[i].imports,
            direct,
            done,
        )
    }

    fn trans_import_arts_for(
        &self,
        is_module: bool,
        direct_imports: &[(Import, Option<usize>)],
        direct: &HashMap<Name, Vec<Vec<PathBuf>>>,
        done: &[OnceLock<Done>],
    ) -> BTreeMap<String, Vec<Vec<PathBuf>>> {
        let non_module = !is_module;
        struct Entry {
            m: usize,
            import_all: bool,
            needs_meta: bool,
        }
        let enqueue = |import_all: bool, needs_meta: bool, input: &Input, q: &mut Vec<Entry>| {
            for (imp, r) in input.imports.iter().rev() {
                let Some(m) = *r else { continue };
                let reachable = import_all || imp.is_exported;
                let ia = non_module || (import_all && imp.import_all);
                let nm = needs_meta || (reachable && imp.is_meta);
                if reachable || nm {
                    q.push(Entry {
                        m,
                        import_all: ia,
                        needs_meta: nm,
                    });
                }
            }
        };
        let mut q: Vec<Entry> = Vec::new();
        // `foldr` over the direct imports, so the first import is enqueued last.
        let mut per_import: Vec<Vec<Entry>> = Vec::new();
        for (imp, r) in direct_imports.iter() {
            let Some(m) = *r else { continue };
            let mut sub = Vec::new();
            enqueue(
                non_module || imp.import_all,
                imp.is_meta,
                &self.inputs[m],
                &mut sub,
            );
            per_import.push(sub);
        }
        for sub in per_import.into_iter().rev() {
            q.extend(sub);
        }
        let mut s: HashMap<Name, Vec<Vec<PathBuf>>> = direct.clone();
        let mut all_visited: HashSet<usize> = HashSet::new();
        let mut meta_visited: HashSet<usize> = HashSet::new();
        while let Some(Entry {
            m,
            import_all,
            needs_meta,
        }) = q.pop()
        {
            let name = &self.modules[m].name;
            let do_all = import_all && !all_visited.contains(&m);
            let do_meta = needs_meta && !meta_visited.contains(&m);
            let existing_private = match s.get(name) {
                Some(arts) => {
                    if !(ExportInfo::has_server(arts) && (do_all || do_meta)) {
                        continue;
                    }
                    ExportInfo::has_private(arts)
                }
                None => false,
            };
            if import_all {
                all_visited.insert(m);
            }
            if needs_meta {
                meta_visited.insert(m);
            }
            let want_all = all_visited.contains(&m) || existing_private;
            let Some(e) = done[m].get().and_then(|d| d.export.as_ref()) else {
                continue;
            };
            s.insert(
                name.clone(),
                if want_all {
                    e.all_arts.clone()
                } else {
                    e.arts.clone()
                },
            );
            enqueue(import_all, needs_meta, &self.inputs[m], &mut q);
        }
        s.into_iter().map(|(k, v)| (k.to_string(), v)).collect()
    }

    fn setup_json(&self, i: usize, info: &ImportInfo, done: &[OnceLock<Done>]) -> Value {
        let m = &self.modules[i];
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        let arts = self.trans_import_arts(i, &info.direct_arts, done);
        let mut v = setup_value(
            &m.name.to_string(),
            p.id(),
            self.inputs[i].header.is_module,
            arts,
            &p.lib_lean_options(l),
        );
        // spec 015 FR21: the shared libraries Lake built that the module loads, as Lake's setup
        // lists them.
        if let Some(Some((dynlibs, plugins))) = self.module_loads.get(i)
            && let Some(o) = v.as_object_mut()
        {
            let list = |fs: &[PathBuf]| {
                Value::Array(
                    fs.iter()
                        .map(|f| json!({"path": f.display().to_string()}))
                        .collect(),
                )
            };
            o.insert("dynlibs".into(), list(dynlibs));
            o.insert("plugins".into(), list(plugins));
        }
        v
    }

    /// spec 030 FR29: the fork-server a root module's job runs in, if it is ready. The
    /// `SLEAN_TUNE=fork-server-start`th such job (default the second) starts it in the background;
    /// with `wait`, the first starts it and every job waits for it.
    fn fork_server_for_job(
        &self,
        done: &[OnceLock<Done>],
        lean_path: &str,
    ) -> Option<std::sync::Arc<super::fork_server::ForkServer>> {
        let tune = slean_config::tune::<String>("fork-server-start");
        let wait = tune.as_deref() == Some("wait");
        let start_at = if wait {
            1
        } else {
            tune.and_then(|t| t.parse::<usize>().ok())
                .unwrap_or(2)
                .max(1)
        };
        if self.fork_jobs.fetch_add(1, Ordering::Relaxed) + 1 == start_at {
            let cell = self.fork_server.clone();
            let lean = self.toolchain.lean.clone();
            let lean_path = lean_path.to_string();
            let preload = self.fork_server_preload(done);
            let start = move || {
                let _ = cell.set(
                    super::fork_server::ForkServer::start(&lean, &lean_path, &preload)
                        .map(std::sync::Arc::new),
                );
            };
            // On a thread of its own either way (`wait` included, so that its tests take the same
            // path): the server outlives the thread that started it.
            if std::thread::Builder::new()
                .name("slean-fork-server".into())
                .spawn(start)
                .is_err()
            {
                let _ = self.fork_server.set(None);
            }
        }
        if wait {
            return self.fork_server.wait().clone();
        }
        self.fork_server.get().cloned().flatten()
    }

    /// spec 030 FR29: the fork-server's preload, a module setup: the toolchain's `Init`, `Std` and
    /// `Lean` (from the search path, as a module's `lean` reads them) and every module of the
    /// dependency packages built so far, each imported with all its parts and IR (`import all`,
    /// `meta`), with their artifacts.
    fn fork_server_preload(&self, done: &[OnceLock<Done>]) -> Value {
        let mut arts = BTreeMap::new();
        let mut imports: Vec<Value> = ["Init", "Std", "Lean"]
            .iter()
            .map(|m| json!({ "module": m, "importAll": true, "isExported": true, "isMeta": true }))
            .collect();
        for (m, d) in done.iter().enumerate() {
            if self.modules[m].pkg == 0 {
                continue;
            }
            let Some(e) = d.get().and_then(|d| d.export.as_ref()) else {
                continue;
            };
            let name = self.modules[m].name.to_string();
            imports.push(json!({
                "module": name,
                "importAll": true,
                "isExported": true,
                "isMeta": true,
            }));
            arts.insert(name, e.all_arts.clone());
        }
        // Not a `module`: walked at the private level, every part, without the module system's
        // rules on what imports what.
        let mut v = setup_value(
            "_sleanForkServer",
            None,
            false,
            arts,
            &LeanOptions::default(),
        );
        if let Value::Object(o) = &mut v {
            o.insert("imports".into(), Value::Array(imports));
        }
        v
    }

    /// Hashes of the outputs, from `.hash` files unless `rehash` (`fetchFileHash`), writing the
    /// `.hash` files that are missing.
    fn outputs(&self, i: usize, rehash: bool, write: bool) -> Result<Outputs, String> {
        if let Some(held) = self.held(i) {
            return self.native_outputs(i, &held, rehash, write);
        }
        let m = &self.modules[i];
        let is_module = self.inputs[i].header.is_module;
        // spec 031 FR83: no IR or C from `lean` when code generation is postponed.
        let skip_ir = self.postponed(i);
        let h = |p: &Path| fetch_file_hash(p, rehash, write);
        Ok(Outputs {
            is_module,
            olean: h(&m.olean)?,
            olean_server: if is_module {
                Some(h(&m.olean_server)?)
            } else {
                None
            },
            olean_private: if is_module {
                Some(h(&m.olean_private)?)
            } else {
                None
            },
            ilean: h(&m.ilean)?,
            ir_sig: if is_module && !skip_ir {
                Some(h(&m.ir_sig)?)
            } else {
                None
            },
            ir: if is_module && !skip_ir {
                Some(h(&m.ir)?)
            } else {
                None
            },
            c: if skip_ir { None } else { Some(h(&m.c)?) },
            ltar: if m.ltar.exists() {
                Some(h(&m.ltar)?)
            } else {
                None
            },
            ir_files: false,
            slean: None,
        })
    }

    /// spec 031 FR83: whether module `i`'s code generation is postponed to `leanir`
    /// (`ModulePreSetup.postponeCompile`: under the module system, `compiler.postponeCompile`
    /// among its options).
    fn postponed(&self, i: usize) -> bool {
        let m = &self.modules[i];
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        self.inputs[i].header.is_module
            && matches!(
                p.lib_lean_options(l)
                    .get(&Name::from_dotted("compiler.postponeCompile")),
                Some(super::config::OptionValue::Bool(true))
            )
    }

    /// spec 038 FR2: the search-path directories natively held modules are looked up in (and a
    /// delta store's base): the workspace's library directories and the toolchain's.
    fn search_dirs(&self) -> Vec<PathBuf> {
        let mut dirs = self.ws.lean_path();
        dirs.push(self.toolchain.sysroot.join("lib").join("lean"));
        dirs
    }

    /// spec 038 FR2: where module `i` is held natively in native mode: its library directory's store
    /// or its own `.slean` when its `.olean` does not exist (slean-db's `native::find`, as `lean`
    /// reads it), else the store of another search-path directory holding it (a CDN install).
    fn held(&self, i: usize) -> Option<super::slean_files::Held> {
        if !self.native_slean {
            return None;
        }
        let m = &self.modules[i];
        let name = super::workspace::display_unescaped(&m.name);
        let lib_dir = self.ws.packages[m.pkg].lean_lib_dir();
        super::slean_files::held(&lib_dir, &name, &self.search_dirs())
    }

    /// spec 038 FR2: the outputs of module `i`, held natively at `held`: its parts' hashes (the bytes
    /// of its `.olean` files, hashed as Lake hashes them, so traces are the same in both modes), from
    /// its trace file unless `rehash` or the trace does not record them for its content id, and its
    /// `.ilean` and C files' hashes as Lake fetches them.
    fn native_outputs(
        &self,
        i: usize,
        held: &super::slean_files::Held,
        rehash: bool,
        write: bool,
    ) -> Result<Outputs, String> {
        let m = &self.modules[i];
        let is_module = self.inputs[i].header.is_module;
        let name = super::workspace::display_unescaped(&m.name);
        let dirs = self.search_dirs();
        let id = super::slean_files::module_id(held, &name, &dirs)?;
        let parts =
            super::slean_files::part_hashes(held, &name, &id, &dirs, &m.trace_file, rehash)?;
        let part = |s: &str| {
            parts
                .get(s)
                .copied()
                .ok_or_else(|| format!("{}: {name} has no {s} part", held.path().display()))
        };
        let h = |p: &Path| fetch_file_hash(p, rehash, write);
        // spec 031 FR83: a postponed module's `.slean` holds no IR (`leanir` writes files).
        let skip_ir = self.postponed(i);
        Ok(Outputs {
            is_module,
            olean: part(".olean")?,
            olean_server: if is_module {
                Some(part(".olean.server")?)
            } else {
                None
            },
            olean_private: if is_module {
                Some(part(".olean.private")?)
            } else {
                None
            },
            ilean: h(&m.ilean)?,
            ir_sig: if is_module && !skip_ir {
                Some(part(".ir.sig")?)
            } else {
                None
            },
            ir: if is_module && !skip_ir {
                Some(part(".ir")?)
            } else {
                None
            },
            c: if skip_ir { None } else { Some(h(&m.c)?) },
            ltar: if m.ltar.exists() {
                Some(h(&m.ltar)?)
            } else {
                None
            },
            ir_files: false,
            slean: Some((held.path().to_path_buf(), id)),
        })
    }

    /// `Module.checkArtifactsExist` (spec 031 FR83: no IR or C files when code generation is
    /// postponed, `skipIR`).
    fn artifacts_exist(&self, i: usize) -> bool {
        let m = &self.modules[i];
        let skip_ir = self.postponed(i);
        // spec 038 FR2: a module held natively has its parts in its `.slean` (or a store).
        if self.held(i).is_some() {
            return m.ilean.exists() && (skip_ir || m.c.exists());
        }
        let is_module = self.inputs[i].header.is_module;
        let mut files = vec![&m.olean, &m.ilean];
        if !skip_ir {
            files.push(&m.c);
        }
        if is_module {
            files.extend([&m.olean_server, &m.olean_private]);
            if !skip_ir {
                files.extend([&m.ir_sig, &m.ir]);
            }
        }
        files.iter().all(|f| f.exists())
    }

    /// Builds the plan: every module whose trace differs from its `.trace` file is rebuilt with
    /// the reference `lean`, in dependency order, longest remaining path first. With `edited`,
    /// also computes the setup of that file (for `setup-file`) into `setup_out`.
    pub fn build_for(
        &self,
        opts: &BuildOptions,
        edited: Option<&EditedFile>,
        setup_out: &mut Option<Result<Value, String>>,
    ) -> BuildReport {
        let n = self.modules.len();
        // spec 031 FR22: a signal stops the children this build starts.
        crate::children::stop_with_signals();
        let done: Vec<OnceLock<Done>> = (0..n).map(|_| OnceLock::new()).collect();
        let dep_hashes: Vec<OnceLock<Hash>> = (0..n).map(|_| OnceLock::new()).collect();
        let finished = AtomicUsize::new(0);
        let built = AtomicUsize::new(0);
        let lean_path = self
            .ws
            .lean_path()
            .iter()
            .map(|p| p.display().to_string())
            .collect::<Vec<_>>()
            .join(":");
        let costs = self.estimated_costs(opts.lake_output);
        // The DAG: the modules, then the object files (each after its module), then the
        // executables (each after its object files) (spec 031 FR17).
        // spec 031 FR28: then the static libraries (each after its object files).
        let (n_co, n_exe) = (self.cos.len(), self.exes.len());
        let mut deps = self.deps.clone();
        deps.extend(self.cos.iter().map(|&m| vec![m]));
        deps.extend(self.exes.iter().map(|e| {
            e.objs
                .iter()
                .filter_map(|&m| self.co_of[m].map(|j| n + j))
                .collect()
        }));
        deps.extend(self.statics.iter().map(|s| {
            s.objs
                .iter()
                .filter_map(|&m| self.co_of[m].map(|j| n + j))
                .collect()
        }));
        // spec 031 FR57: then the archives (each after its module).
        let n_static = self.statics.len();
        deps.extend(self.ltars.iter().map(|&m| vec![m]));
        // spec 031 FR81: then the object files without exports (each after its module).
        let n_ltar = self.ltars.len();
        deps.extend(self.nocos.iter().map(|&m| vec![m]));
        let mut cost: Vec<u64> = costs.iter().map(|c| c.0).collect();
        cost.extend(self.cos.iter().map(|&m| (costs[m].0 / 8).max(1)));
        cost.extend(std::iter::repeat_n(1000, n_exe + n_static));
        cost.extend(std::iter::repeat_n(1, self.ltars.len()));
        cost.extend(self.nocos.iter().map(|&m| (costs[m].0 / 8).max(1)));
        let order_prio = dag::critical_path(&deps, &cost);
        let measured: Vec<OnceLock<u64>> = (0..n).map(|_| OnceLock::new()).collect();
        let co_done: Vec<OnceLock<Option<Hash>>> = (0..n_co).map(|_| OnceLock::new()).collect();
        self.failures
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clear();
        let failed_jobs = std::sync::Mutex::new(Vec::new());
        // spec 031 FR23: the jobs running now, for the terminal's spinner line.
        let running = super::ansi::Running::default();
        let job = |i: usize| {
            let _running = (opts.ansi && opts.lake_output).then(|| {
                running.start(if i < n {
                    self.modules[i].name.to_string()
                } else if i < n + n_co {
                    format!("{}:c.o", self.modules[self.cos[i - n]].name)
                } else if i < n + n_co + n_exe {
                    format!("{}:exe", self.exes[i - n - n_co].name)
                } else if i < n + n_co + n_exe + n_static {
                    format!("{}:static", self.statics[i - n - n_co - n_exe].name)
                } else if i < n + n_co + n_exe + n_static + n_ltar {
                    format!(
                        "{}:ltar",
                        self.modules[self.ltars[i - n - n_co - n_exe - n_static]].name
                    )
                } else {
                    format!(
                        "{}:c.o",
                        self.modules[self.nocos[i - n - n_co - n_exe - n_static - n_ltar]].name
                    )
                })
            });
            if i >= n {
                // An object file or an executable: `None` when what it needs did not build.
                let (r, caption) = if i < n + n_co {
                    let r = self.build_co(i - n, opts, &done, &finished);
                    let _ = co_done[i - n].set(r.as_ref().and_then(|r| r.as_ref().ok()).copied());
                    (r, format!("{}:c.o", self.modules[self.cos[i - n]].name))
                } else if i < n + n_co + n_exe {
                    let k = i - n - n_co;
                    let r = self.build_exe(k, opts, &co_done, &finished);
                    (r, format!("{}:exe", self.exes[k].name))
                } else if i >= n + n_co + n_exe + n_static + n_ltar {
                    let k = i - n - n_co - n_exe - n_static - n_ltar;
                    let r = self.build_object(self.nocos[k], false, opts, &done, &finished);
                    (r, format!("{}:c.o", self.modules[self.nocos[k]].name))
                } else if i >= n + n_co + n_exe + n_static {
                    let k = i - n - n_co - n_exe - n_static;
                    let r = self.build_ltar(k, opts, &done, &finished);
                    (r, format!("{}:ltar", self.modules[self.ltars[k]].name))
                } else {
                    let k = i - n - n_co - n_exe;
                    let r = self.build_static(k, opts, &co_done, &finished);
                    let caption = if opts.verbose {
                        format!("{}:static (without exports)", self.statics[k].name)
                    } else {
                        format!("{}:static", self.statics[k].name)
                    };
                    (r, caption)
                };
                match r {
                    Some(Ok(_)) => {}
                    Some(Err(e)) => {
                        if !opts.lake_output && !opts.silent {
                            eprintln!("error: {e}");
                        }
                        let caption = if opts.verbose && i < n + n_co {
                            format!("{caption} (with exports)")
                        } else {
                            caption.clone()
                        };
                        self.note_failure(&caption);
                        failed_jobs.lock().unwrap().push(caption);
                    }
                    None => failed_jobs.lock().unwrap().push(caption),
                }
                return;
            }
            let r = self.build_one(i, opts, &done, &lean_path, &finished, &built, &measured[i]);
            match r {
                Ok((d, h)) => {
                    if let Some(h) = h {
                        let _ = dep_hashes[i].set(h);
                    }
                    let _ = done[i].set(d);
                }
                Err(e) => {
                    if !opts.lake_output && !opts.silent {
                        eprintln!("error: {}: {e}", self.modules[i].name);
                    }
                    self.note_failure(&self.modules[i].name.to_string());
                    let _ = done[i].set(Done {
                        status: Status::Failed,
                        export: None,
                        c: None,
                    });
                }
            }
        };
        self.lake_report_start(opts);
        // spec 031 FR23: Lake's monitor in ANSI mode rewrites a spinner line of the running jobs
        // every 100 ms (`renderProgress`, `showProgress`: not under `-q`).
        let stop = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|s| {
            if opts.ansi && opts.lake_output && !opts.quiet {
                s.spawn(|| {
                    let mut frame = 0;
                    while !stop.load(Ordering::Relaxed) {
                        std::thread::sleep(std::time::Duration::from_millis(100));
                        if stop.load(Ordering::Relaxed) {
                            break;
                        }
                        let done = finished.load(Ordering::Relaxed);
                        let total = self.lake_job_count();
                        let running = running.snapshot();
                        if opts.lake_stderr {
                            super::ansi::progress(
                                &mut std::io::stderr().lock(),
                                frame,
                                done,
                                total,
                                &running,
                            );
                        } else {
                            super::ansi::progress(
                                &mut std::io::stdout().lock(),
                                frame,
                                done,
                                total,
                                &running,
                            );
                        }
                        frame += 1;
                    }
                });
            }
            dag::run(&deps, &order_prio, opts.jobs, job);
            stop.store(true, Ordering::Relaxed);
        });
        if opts.ansi && opts.lake_output {
            if opts.lake_stderr {
                super::ansi::finish(&mut std::io::stderr().lock());
            } else {
                super::ansi::finish(&mut std::io::stdout().lock());
            }
        }
        self.lake_report_end(opts);
        let mut report = BuildReport {
            modules: n,
            up_to_date: 0,
            built: 0,
            failed: Vec::new(),
            failed_jobs: failed_jobs.into_inner().unwrap(),
            logged_failures: std::mem::take(
                &mut *self.failures.lock().unwrap_or_else(|e| e.into_inner()),
            ),
            dep_hashes: Vec::new(),
        };
        for (i, d) in done.iter().enumerate() {
            match d.get().map(|d| d.status) {
                Some(Status::UpToDate) => report.up_to_date += 1,
                Some(Status::Built) => report.built += 1,
                _ => report.failed.push(self.modules[i].name.clone()),
            }
            if let Some(h) = dep_hashes[i].get() {
                report.dep_hashes.push((self.modules[i].name.clone(), *h));
            }
        }
        if !opts.dry_run && measured.iter().any(|m| m.get().is_some()) {
            self.save_durations(&measured, opts.lake_output);
        }
        if let Some(e) = edited {
            // spec 031 FR80: `setupEditedModule`'s `transImports` of the file's imports, before
            // anything else: a `bad import` error for each whose transitive imports cannot be
            // computed (shown whatever else failed).
            let file_name = self.edited_file_name(e);
            let bad: Vec<String> = e
                .header
                .imports
                .iter()
                .filter(|imp| {
                    self.by_name
                        .get(&imp.module)
                        .is_some_and(|&j| self.bad_headers[j])
                })
                .map(|imp| format!("{}: bad import '{}'", file_name.display(), imp.module))
                .collect();
            let setup = if bad.is_empty() {
                self.edited_setup(e, &done)
            } else {
                Err(bad.join("\nerror: "))
            };
            // spec 031 FR56: `setupServerModule`'s job logs `fetchImportInfo`'s error (an
            // ambiguous import) and fails, the last of the build's jobs.
            if let Err(msg) = &setup
                && opts.lake_output
                && (report.ok() || !bad.is_empty())
            {
                let caption = format!("setup-file {}", e.given);
                let n = self.lake_job_count();
                // A failed job shows its whole log: `setupServerModule`'s `logVerbose` first.
                let identified = match &e.module {
                    Some((_, _, m)) => format!("trace: file identified as module: {m}\n"),
                    None => String::new(),
                };
                lake_write(
                    opts,
                    &format!("✖ [{n}/{n}] Running {caption}\n{identified}error: {msg}\n"),
                );
                report.logged_failures.push(caption);
            } else if setup.is_ok() && opts.lake_output && opts.verbose && report.ok() {
                // spec 031 FR82: verbosely, the setup job is shown, with `setupServerModule`'s
                // `logVerbose` for a workspace module.
                let n = self.lake_job_count();
                let out = match &e.module {
                    Some((_, _, m)) => format!(
                        "ℹ [{n}/{n}] Ran setup-file {}\ntrace: file identified as module: {m}\n",
                        e.given
                    ),
                    None => format!("✔ [{n}/{n}] Ran setup-file {}\n", e.given),
                };
                lake_write(opts, &out);
            }
            *setup_out = Some(setup);
        }
        report
    }

    /// Builds the plan. See [`Plan::build_for`].
    pub fn build(&self, opts: &BuildOptions) -> BuildReport {
        let mut unused = None;
        self.build_for(opts, None, &mut unused)
    }

    /// How Lake names an edited file in its errors: `setupEditedModule` a workspace module by its
    /// `relLeanFile`, `setupExternalModule` the file as given.
    fn edited_file_name(&self, e: &EditedFile) -> PathBuf {
        match &e.module {
            Some((pi, li, n)) => rel_path_from(
                &self.ws.packages[*pi].dir,
                &Module::new(&self.ws, *pi, *li, n.clone()).lean_file,
            ),
            None => PathBuf::from(&e.given),
        }
    }

    /// `setupEditedModule` / `setupExternalModule`: the setup of a file opened in the editor,
    /// once its imports are built.
    fn edited_setup(&self, e: &EditedFile, done: &[OnceLock<Done>]) -> Result<Value, String> {
        let name = match &e.module {
            Some((_, _, n)) => n.clone(),
            None => Name::from_dotted("_unknown"),
        };
        let file_name = self.edited_file_name(e);
        let info = self.import_info_for(&name, &file_name, &e.header, done)?;
        let imports: Vec<(Import, Option<usize>)> = e
            .header
            .imports
            .iter()
            .map(|imp| (imp.clone(), self.by_name.get(&imp.module).copied()))
            .collect();
        let arts =
            self.trans_import_arts_for(e.header.is_module, &imports, &info.direct_arts, done);
        Ok(match &e.module {
            Some((pi, li, n)) => {
                let p = &self.ws.packages[*pi];
                let l = &p.config.lean_libs[*li];
                setup_value(
                    &n.to_string(),
                    p.id(),
                    e.header.is_module,
                    arts,
                    &p.lib_server_options(l),
                )
            }
            None => setup_value(
                "_unknown",
                None,
                e.header.is_module,
                arts,
                &self.ws.root().server_options(),
            ),
        })
    }

    /// Where measured build times persist: `.lake/slean/` for slean's own commands; for
    /// `lake`, which must write only what Lake writes (spec 031 FR3), the user's cache directory,
    /// keyed by the workspace root.
    fn durations_file(&self, lake: bool) -> PathBuf {
        if lake {
            let cache = slean_cache_dir();
            let key = Hash::of_text(&self.ws.root_dir.to_string_lossy()).hex();
            return cache.join("durations").join(format!("{key}.json"));
        }
        self.ws
            .root_dir
            .join(".lake")
            .join("slean")
            .join("durations.json")
    }

    /// Each module's expected build time in milliseconds, and whether it was measured: the
    /// previous build's time, else half a millisecond per byte of source (on Mathlib, a rough
    /// median). Only relative values matter, for longest-path-first scheduling.
    fn estimated_costs(&self, lake: bool) -> Vec<(u64, bool)> {
        let known: HashMap<String, u64> = std::fs::read_to_string(self.durations_file(lake))
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default();
        self.modules
            .iter()
            .map(|m| match known.get(&m.name.to_string()) {
                Some(&ms) => (ms.max(1), true),
                None => (
                    std::fs::metadata(&m.lean_file).map_or(1, |md| (md.len() / 2).max(1)),
                    false,
                ),
            })
            .collect()
    }

    /// The longest chain of dependent modules weighted by their build times in the previous build
    /// (modules it did not build count zero): its length in milliseconds, the sum of all modules'
    /// times, and the chain with each module's time. A build on unlimited cores takes at least the
    /// length; on `j` cores, at least the sum over `j`.
    pub fn critical_path_report(&self) -> (u64, u64, Vec<(Name, u64)>) {
        let costs: Vec<u64> = self
            .estimated_costs(false)
            .iter()
            .map(|&(ms, measured)| if measured { ms } else { 0 })
            .collect();
        let len = dag::critical_path(&self.deps, &costs);
        let mut rdeps: Vec<Vec<usize>> = vec![Vec::new(); self.deps.len()];
        for (i, ds) in self.deps.iter().enumerate() {
            for &d in ds {
                rdeps[d].push(i);
            }
        }
        let mut chain = Vec::new();
        let mut cur = (0..len.len()).max_by_key(|&i| len[i]);
        while let Some(i) = cur {
            chain.push((self.modules[i].name.clone(), costs[i]));
            cur = rdeps[i].iter().copied().max_by_key(|&r| len[r]);
        }
        (
            len.iter().copied().max().unwrap_or(0),
            costs.iter().sum(),
            chain,
        )
    }

    fn save_durations(&self, measured: &[OnceLock<u64>], lake: bool) {
        let path = self.durations_file(lake);
        let mut known: BTreeMap<String, u64> = std::fs::read_to_string(&path)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default();
        for (m, d) in self.modules.iter().zip(measured) {
            if let Some(&ms) = d.get() {
                known.insert(m.name.to_string(), ms);
            }
        }
        if let Some(dir) = path.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let tmp = path.with_extension(format!("json.tmp.{}", std::process::id()));
        if std::fs::write(&tmp, serde_json::to_string(&known).unwrap()).is_ok() {
            let _ = std::fs::rename(&tmp, &path);
        }
    }

    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    fn build_one(
        &self,
        i: usize,
        opts: &BuildOptions,
        done: &[OnceLock<Done>],
        lean_path: &str,
        finished: &AtomicUsize,
        built: &AtomicUsize,
        measured: &OnceLock<u64>,
    ) -> Result<(Done, Option<Hash>), String> {
        let m = &self.modules[i];
        // spec 031 FR80: a module whose source cannot be read fails with Lake's error reading it; one
        // whose imports' transitive imports cannot be computed fails in `transImports`
        // (`collectImportsAux`) with a `bad import` error for each such import, before any build.
        let bad: Vec<String> = match &self.inputs[i].unreadable {
            Some(msg) => vec![msg.clone()],
            None => self.inputs[i]
                .imports
                .iter()
                .filter(|(_, r)| r.is_some_and(|j| self.bad_headers[j]))
                .map(|(imp, _)| {
                    let file = rel_path_from(&self.ws.packages[m.pkg].dir, &m.lean_file);
                    format!("{}: bad import '{}'", file.display(), imp.module)
                })
                .collect(),
        };
        if !bad.is_empty() {
            if !opts.lake_output && !opts.silent {
                for e in &bad {
                    eprintln!("error: {}: {e}", m.name);
                }
            }
            if opts.lake_output {
                let index = self.take_index(finished, opts, 2);
                let name = m.name.to_string();
                self.note_failure(&name);
                let mut out = format!("✖ [{index}/{}] Running {name}\n", self.lake_job_count());
                for e in &bad {
                    out.push_str(&format!("error: {e}\n"));
                }
                if opts.verbose {
                    out.push_str(&self.lake_ran(index + 1, &format!("{name}:irArts")));
                }
                lake_write(opts, &out);
            }
            return Ok((
                Done {
                    status: Status::Failed,
                    export: None,
                    c: None,
                },
                None,
            ));
        }
        if self.deps[i]
            .iter()
            .any(|&d| done[d].get().is_none_or(|d| d.export.is_none()))
        {
            if opts.lake_output {
                // Lake's job for a module whose import failed logs `fetchImportInfo`'s
                // module-system warnings (every import's, before the failed one is awaited) and
                // ends: counted, shown as run with them when there are any (its `irArts` job
                // never logs), and every job when verbose.
                let index = self.take_index(finished, opts, 2);
                let name = m.name.to_string();
                let warnings = self.module_system_warnings(i);
                // spec 031 FR24: a warning at `failLv` fails this job too.
                let failed = opts.fails(warnings.iter().map(|e| e.level.as_str()));
                let rank = if failed { 0 } else { opts.out_rank() };
                let shown: Vec<&LogEntry> = warnings
                    .iter()
                    .filter(|e| level_rank(&e.level) >= rank)
                    .collect();
                let mut out = String::new();
                if !shown.is_empty() {
                    let verb = if failed {
                        self.note_failure(&name);
                        "Running"
                    } else {
                        "Ran"
                    };
                    out.push_str(&format!(
                        "⚠ [{index}/{}] {verb} {name}\n",
                        self.lake_job_count()
                    ));
                    for e in shown {
                        out.push_str(&format!("{}: {}\n", e.level, e.message));
                    }
                } else if opts.verbose {
                    out.push_str(&self.lake_ran(index, &name));
                }
                if opts.verbose {
                    out.push_str(&self.lake_ran(index + 1, &format!("{name}:irArts")));
                }
                if !out.is_empty() {
                    lake_write(opts, &out);
                }
            }
            return Ok((
                Done {
                    status: Status::Skipped,
                    export: None,
                    c: None,
                },
                None,
            ));
        }
        let info = match self.import_info(i, done) {
            Ok(info) => info,
            // spec 031 FR56: Lake's module job logs `fetchImportInfo`'s error (a module importing
            // itself, an ambiguous import) after its module-system warnings, and fails.
            Err(msg) if opts.lake_output => {
                let index = self.take_index(finished, opts, 2);
                let name = m.name.to_string();
                self.note_failure(&name);
                let mut out = format!("✖ [{index}/{}] Running {name}\n", self.lake_job_count());
                for e in self.module_system_warnings(i) {
                    out.push_str(&format!("{}: {}\n", e.level, e.message));
                }
                out.push_str(&format!("error: {msg}\n"));
                if opts.verbose {
                    out.push_str(&self.lake_ran(index + 1, &format!("{name}:irArts")));
                }
                lake_write(opts, &out);
                return Ok((
                    Done {
                        status: Status::Failed,
                        export: None,
                        c: None,
                    },
                    None,
                ));
            }
            Err(e) => return Err(e),
        };
        let trace = self.dep_trace(i, &info)?;
        let saved = TraceFile::read(&m.trace_file)
            .map_err(|e| format!("{}: {e}", m.trace_file.display()))?;
        let hash_matches = matches!(&saved, Some(Ok(t)) if t.dep_hash == trace.hash);
        let mut up_to_date = hash_matches && self.artifacts_exist(i);
        // spec 031 FR57: `fetchCore` restores an up-to-date module whose artifacts are missing from
        // its `.ltar` archive (which `checkExists` counts) on a hash match (`unpackLtar`): its job
        // replays the saved trace, then logs the `leantar` command (`proc`).
        let mut unpacked = None;
        if hash_matches && !up_to_date && m.ltar.exists() && !opts.dry_run {
            unpacked = Some(LogEntry {
                level: "trace".into(),
                message: unpack_ltar(&self.toolchain, m, &m.ltar, trace.hash)?,
            });
            up_to_date = self.artifacts_exist(i);
        }
        // spec 031 FR49: `--old` (`checkHashUpToDate'`): artifacts newer than the source
        // (`MTime.checkUpToDate`), unless a package that writes the cache has the input's outputs
        // there (`fetchFromCache?` comes first).
        let mut mtime_up_to_date = false;
        let mut skip_restore = false;
        if !up_to_date && opts.old && self.newer_than_source(i) && !self.cache_maps(i, trace.hash) {
            if self.artifacts_exist(i) {
                up_to_date = true;
                mtime_up_to_date = true;
            } else {
                // Up to date by modification time (its archive's) without its artifacts: rebuilt,
                // never unpacked nor restored (`fetchCore`'s `buildLean`; a package that writes
                // the cache tried it first).
                skip_restore = true;
            }
        }
        let total = self.modules.len();
        if up_to_date {
            let k = self.take_index(finished, opts, 2);
            if let Some(Ok(t)) = &saved {
                let mut log = t.log.clone();
                log.extend(unpacked);
                let t = TraceFile { log, ..t.clone() };
                if opts.lake_output {
                    // spec 031 FR47: a fetch trace of a module whose outputs Lake's cache holds,
                    // in a package that writes it, is reused (`replayCachedIfUpToDate`).
                    let verb = if t.synthetic && t.log.is_empty() && self.cached_outputs(i, &t) {
                        "Reused"
                    } else {
                        "Replayed"
                    };
                    self.lake_report(k, verb, &m.name.to_string(), None, &t.log, opts);
                } else if !opts.silent {
                    for e in &t.log {
                        if e.level != "trace" {
                            eprintln!("{}: {}", e.level, e.message);
                        }
                    }
                }
            } else if opts.lake_output {
                // (Up to date by modification time without a trace: nothing replayed, the job's
                // action unknown.)
                self.lake_report(k, "Ran", &m.name.to_string(), None, &[], opts);
            }
            let out = self.outputs(i, opts.rehash, !opts.dry_run)?;
            if !opts.dry_run && !mtime_up_to_date {
                // Up to date by hash: Lake saves the outputs (`OutputStatus.isCacheable`; not when
                // up to date by modification time).
                self.cache_module(i, &out, trace.hash)?;
            }
            let Some(out) = self.with_ir(i, k + 1, &info, out, done, lean_path, opts)? else {
                return Ok((Done::failed(), Some(trace.hash)));
            };
            let export = ExportInfo::new(m, &out, &info)?;
            return Ok((
                Done {
                    status: Status::UpToDate,
                    export: Some(export),
                    c: out.c,
                },
                Some(trace.hash),
            ));
        }
        // spec 031 FR47: restored from Lake's artifact cache, when it has the module's outputs.
        let mut pre_log: Vec<LogEntry> = Vec::new();
        let restored = if opts.dry_run || skip_restore {
            Restore::Miss(Vec::new())
        } else {
            self.restore_from_cache(i, trace.hash, saved.as_ref().and_then(|s| s.as_ref().ok()))?
        };
        if let Restore::Miss(log) = restored {
            pre_log = log;
        } else if let Restore::Done(verb, log, save, cached) = restored {
            let k = self.take_index(finished, opts, 2);
            if opts.lake_output {
                self.lake_report(k, verb, &m.name.to_string(), None, &log, opts);
            }
            let (out, at) = match cached {
                // (Its other artifacts read where the cache holds them.)
                Some((out, at)) => (out, Some(at)),
                None => (self.outputs(i, false, true)?, None),
            };
            if save {
                self.cache_module(i, &out, trace.hash)?;
            }
            let Some(out) = self.with_ir(i, k + 1, &info, out, done, lean_path, opts)? else {
                return Ok((Done::failed(), Some(trace.hash)));
            };
            let export = match at {
                Some(at) => {
                    let export = ExportInfo::new_at(m, &out, &info, &at)?;
                    if let Ok(mut r) = self.restored_needed.lock() {
                        r.insert(i, at);
                    }
                    export
                }
                None => ExportInfo::new(m, &out, &info)?,
            };
            return Ok((
                Done {
                    status: Status::UpToDate,
                    export: Some(export),
                    c: out.c,
                },
                Some(trace.hash),
            ));
        }
        if opts.dry_run || opts.no_build {
            if opts.no_build && opts.lake_output {
                // `Lake.Build.Common`'s check under `--no-build`: the job fails with this error
                // (and Lake exits with `noBuildCode`).
                let k = self.take_index(finished, opts, 2);
                let mut log = pre_log.clone();
                log.push(LogEntry {
                    level: "error".into(),
                    message: "target is out-of-date and needs to be rebuilt".into(),
                });
                self.lake_report_failed(k, &m.name.to_string(), 0, &log, opts);
            }
            return Err(format!(
                "out of date (depHash {} != saved {})",
                trace.hash,
                match &saved {
                    Some(Ok(t)) => t.dep_hash.hex(),
                    Some(Err(e)) => format!("invalid trace: {e}"),
                    None => "missing".into(),
                }
            ));
        }
        let start = Instant::now();
        let mut fail_log = Vec::new();
        let log = match self.run_lean(i, &info, done, lean_path, opts, &mut fail_log) {
            Ok(log) => log,
            Err(e) => {
                if opts.lake_output && !fail_log.is_empty() {
                    // Lake's report of a failed job: its log replayed at trace level (what the
                    // cache lookup logged first).
                    let k = self.take_index(finished, opts, 2);
                    let ms = start.elapsed().as_millis() as u64;
                    let mut shown = pre_log.clone();
                    shown.extend(fail_log.iter().cloned());
                    self.lake_report_failed(k, &m.name.to_string(), ms, &shown, opts);
                }
                return Err(e);
            }
        };
        let _ = measured.set(start.elapsed().as_millis() as u64);
        let out = self.outputs(i, true, true)?;
        let tf = TraceFile {
            dep_hash: trace.hash,
            inputs: trace.inputs_json(),
            outputs: Some(out.descrs_json()),
            log,
            synthetic: false,
        };
        tf.write(&m.trace_file)
            .map_err(|e| format!("{}: {e}", m.trace_file.display()))?;
        self.cache_module(i, &out, trace.hash)?;
        let k = self.take_index(finished, opts, 2);
        built.fetch_add(1, Ordering::Relaxed);
        if opts.lake_output {
            // (What the cache lookup logged comes first; the trace keeps the build's log only.)
            let mut shown = pre_log;
            shown.extend(tf.log.iter().cloned());
            self.lake_report(
                k,
                "Built",
                &m.name.to_string(),
                Some(start.elapsed().as_millis() as u64),
                &shown,
                opts,
            );
        } else {
            eprintln!(
                "✔ [{k}/{total}] Built {} ({:.1}s)",
                m.name,
                start.elapsed().as_secs_f64()
            );
        }
        let Some(out) = self.with_ir(i, k + 1, &info, out, done, lean_path, opts)? else {
            return Ok((Done::failed(), Some(trace.hash)));
        };
        let export = ExportInfo::new(m, &out, &info)?;
        Ok((
            Done {
                status: Status::Built,
                export: Some(export),
                c: out.c,
            },
            Some(trace.hash),
        ))
    }

    /// spec 031 FR47: `Module.cacheOutputArtifacts` and `Cache.writeOutputs`, for a module of a
    /// package that writes Lake's artifact cache: each output saved as `artifacts/<hash>.<ext>`
    /// (hard-linked, else copied; both made read-only, as Lake makes them) and its descriptor
    /// recorded under the package's scope at the module's input hash. A module kept natively is
    /// saved as its own `.slean` file (spec 038 FR2, its content id: the descriptor's `s`), not
    /// as `.olean` files it does not have; a module held in a store is not saved.
    fn cache_module(&self, i: usize, out: &Outputs, input: Hash) -> Result<(), String> {
        let Some(ac) = &self.art_cache else {
            return Ok(());
        };
        let m = &self.modules[i];
        let Some(scope) = ac
            .pkgs
            .get(m.pkg)
            .filter(|c| c.writable)
            .map(|c| c.scope.clone())
        else {
            return Ok(());
        };
        let arts = ac.dir.join("artifacts");
        let save = |file: &Path, name: String| -> Result<(), String> {
            let dst = arts.join(&name);
            let read_only = |f: &Path| {
                if let Ok(md) = std::fs::metadata(f) {
                    let mut perms = md.permissions();
                    perms.set_readonly(true);
                    let _ = std::fs::set_permissions(f, perms);
                }
            };
            if !dst.exists() {
                std::fs::create_dir_all(&arts)
                    .map_err(|e| format!("failed to cache artifact: {}: {e}", arts.display()))?;
                if std::fs::hard_link(file, &dst).is_err() && !dst.exists() {
                    std::fs::copy(file, &dst)
                        .map_err(|e| format!("failed to cache artifact: {}: {e}", dst.display()))?;
                }
            }
            read_only(file);
            read_only(&dst);
            Ok(())
        };
        match &out.slean {
            Some((held, id)) if held == &m.slean => {
                save(held, format!("{}.slean", super::slean_files::hex_id(id)))?;
            }
            Some(_) => return Ok(()),
            None => {
                save(&m.olean, format!("{}.olean", out.olean.hex()))?;
                if let Some(h) = out.olean_server {
                    save(&m.olean_server, format!("{}.olean.server", h.hex()))?;
                }
                if let Some(h) = out.olean_private {
                    save(&m.olean_private, format!("{}.olean.private", h.hex()))?;
                }
            }
        }
        save(&m.ilean, format!("{}.ilean", out.ilean.hex()))?;
        if let Some(h) = out.ir_sig {
            save(&m.ir_sig, format!("{}.ir.sig", h.hex()))?;
        }
        if let Some(h) = out.ir {
            save(&m.ir, format!("{}.ir", h.hex()))?;
        }
        if let Some(h) = out.c {
            save(&m.c, format!("{}.c", h.hex()))?;
        }
        // (Its archive too, when one was packed: `ltar?`, spec 031 FR57.)
        if let Some(h) = out.ltar {
            save(&m.ltar, format!("{}.ltar", h.hex()))?;
        }
        let entry = super::cache_cmd::Entry {
            input: input.hex(),
            out: out.descrs_json(),
        };
        super::cache_cmd::write_map_as(&ac.dir, &scope, &[entry], None, None, true)
            .map_err(|e| format!("could not write outputs to cache: {e}"))
    }

    /// spec 031 FR49: `Module.getMTime` newer than the source's (`MTime.checkUpToDate`): the latest
    /// of the module's `.olean` files (natively its own `.slean`), `.ilean`, `.c`, and with the
    /// module system its `.ir.sig` and `.ir`, else its `.ltar` archive's; `false` when one is
    /// missing.
    fn newer_than_source(&self, i: usize) -> bool {
        let m = &self.modules[i];
        let mtime = |p: &Path| std::fs::metadata(p).and_then(|md| md.modified()).ok();
        let Some(src) = mtime(&m.lean_file) else {
            return false;
        };
        let is_module = self.inputs[i].header.is_module;
        let mut files: Vec<&PathBuf> = if self.native_slean && m.slean.exists() {
            vec![&m.slean, &m.ilean]
        } else {
            let mut f = vec![&m.olean, &m.ilean];
            if is_module {
                f.extend([&m.olean_server, &m.olean_private]);
            }
            f
        };
        files.push(&m.c);
        if is_module && !(self.native_slean && m.slean.exists()) {
            files.extend([&m.ir_sig, &m.ir]);
        }
        let latest = files
            .iter()
            .map(|f| mtime(f))
            .collect::<Option<Vec<_>>>()
            .and_then(|v| v.into_iter().max())
            .or_else(|| mtime(&m.ltar));
        latest.is_some_and(|t| src < t)
    }

    /// spec 031 FR49: whether a package that writes Lake's artifact cache has a mapping for the
    /// module's input hash (which `fetchFromCache?` tries before `--old`'s check).
    fn cache_maps(&self, i: usize, input: Hash) -> bool {
        let Some(ac) = &self.art_cache else {
            return false;
        };
        let Some(pc) = ac.pkgs.get(self.modules[i].pkg).filter(|c| c.writable) else {
            return false;
        };
        ac.dir
            .join("outputs")
            .join(&pc.scope)
            .join(format!("{}.json", input.hex()))
            .is_file()
    }

    /// spec 031 FR47: whether a module of a package that writes Lake's artifact cache has the
    /// outputs of its saved trace `t` there (`getArtifactsUsingTrace?`).
    fn cached_outputs(&self, i: usize, t: &TraceFile) -> bool {
        let Some(ac) = &self.art_cache else {
            return false;
        };
        if !ac.pkgs.get(self.modules[i].pkg).is_some_and(|c| c.writable) {
            return false;
        }
        let Some(data) = t.outputs.as_ref().and_then(Value::as_object) else {
            return false;
        };
        let arts = ac.dir.join("artifacts");
        let mut names: Vec<&str> = Vec::new();
        for (k, v) in data {
            match v {
                Value::String(s) if k != "m" => names.push(s),
                Value::Array(a) => names.extend(a.iter().filter_map(Value::as_str)),
                _ => {}
            }
        }
        // (A module kept natively is saved as its `.slean`, not its `.olean` files.)
        let native = data.contains_key("s");
        names
            .iter()
            .filter(|n| !(native && n.contains(".olean")))
            .all(|n| arts.join(n).is_file())
    }

    /// spec 031 FR47: an out-of-date module of a package that reads Lake's artifact cache, restored
    /// from it as `fetchFromCache?` restores it (`getArtifacts?`): its outputs found by the saved
    /// trace's (when its input hash is the module's and its artifacts are all in `artifacts/`;
    /// otherwise nothing is logged) or by the cache's mapping under the package's scope, whose
    /// missing artifacts its cache service, if any, is asked for (`resolveArtifact`: each logged
    /// as downloaded, checked against its hash, made read-only; the job then `Fetched`). A mapping
    /// whose outputs cannot all be had leaves Lake's note (`input '…' found in package artifact
    /// cache, but some output(s) have issues:`, trace level) and nothing restored. Restored: the
    /// module's old outputs cleared, the artifacts copied into the build directory (all of them:
    /// slean reads a module where its library directory holds it, DIFFERENCES.md), each with its
    /// `.hash` file, and a fetch trace written; each artifact logged as `found artifact in cache`
    /// and `restored artifact from cache to` (trace level). A module kept natively is restored from
    /// its `.slean` file (`s`, leftover `.olean` and `.ir` files of it removed, since they would
    /// shadow it), else from its `.olean` files.
    fn restore_from_cache(
        &self,
        i: usize,
        input: Hash,
        saved: Option<&TraceFile>,
    ) -> Result<Restore, String> {
        let Some(ac) = &self.art_cache else {
            return Ok(Restore::Miss(Vec::new()));
        };
        let m = &self.modules[i];
        let Some(pc) = ac.pkgs.get(m.pkg).filter(|c| c.readable) else {
            return Ok(Restore::Miss(Vec::new()));
        };
        let arts = ac.dir.join("artifacts");
        // `getArtifactsUsingTrace?`: the saved trace's outputs, all already in the cache.
        let mut found: Option<(Value, Vec<(String, PathBuf)>, bool)> = None;
        if let Some(t) = saved
            && t.dep_hash == input
            && let Some(data) = &t.outputs
            && let Some(plan) = self.cache_restore_plan(i, data)
        {
            if plan.iter().all(|(a, _)| arts.join(a).is_file()) {
                found = Some((data.clone(), plan, true));
            } else if let Some(ltar) = data.get("l").and_then(Value::as_str)
                && arts.join(ltar).is_file()
            {
                // (`resolveModuleOutputs`: the archive alone, when the other outputs are not.)
                return self.restore_ltar(i, input, ltar, None, None, Vec::new(), false);
            }
        }
        let mut log: Vec<LogEntry> = Vec::new();
        let mut fetched = false;
        if found.is_none() {
            // `getArtifactsUsingCache?`: the mapping, its service's artifacts downloaded.
            let file = ac
                .dir
                .join("outputs")
                .join(&pc.scope)
                .join(format!("{}.json", input.hex()));
            let Ok(text) = std::fs::read_to_string(&file) else {
                return Ok(Restore::Miss(log));
            };
            let Ok(v) = serde_json::from_str::<Value>(&text) else {
                return Ok(Restore::Miss(log));
            };
            let data = v.get("data").cloned().unwrap_or_default();
            let service = v.get("service").and_then(Value::as_str).map(str::to_string);
            let scope = match (
                v.get("scope").and_then(Value::as_str),
                v.get("repo").and_then(Value::as_str),
            ) {
                (Some(s), _) => Some(super::cache_service::Scope::Str(s.to_string())),
                (None, Some(r)) => Some(super::cache_service::Scope::Repo(r.to_string())),
                (None, None) => None,
            };
            // A module archive alone (`ModuleOutputs.ltar`): unpacked (spec 031 FR57).
            if let Some(ltar) = data.as_str() {
                return self.restore_ltar(
                    i,
                    input,
                    ltar,
                    service.as_deref(),
                    scope.as_ref(),
                    log,
                    false,
                );
            }
            let Some(plan) = self.cache_restore_plan(i, &data) else {
                return Ok(Restore::Miss(log));
            };
            for (art, _) in &plan {
                if let Err(issues) = resolve_artifact(
                    &arts,
                    art,
                    service.as_deref(),
                    scope.as_ref(),
                    &mut log,
                    &mut fetched,
                ) {
                    // `resolveModuleOutputs`: with an archive, its failure dropped
                    // (`dropLogFrom`), the archive alone.
                    if let Some(ltar) = data.get("l").and_then(Value::as_str) {
                        return self.restore_ltar(
                            i,
                            input,
                            ltar,
                            service.as_deref(),
                            scope.as_ref(),
                            log,
                            fetched,
                        );
                    }
                    let mut msg = format!(
                        "input '{}' found in package artifact cache, but some output(s) have issues:",
                        &input.hex()[..7]
                    );
                    for e in issues {
                        msg.push_str(&format!("\n- {}", e.message));
                    }
                    log.push(LogEntry {
                        level: "trace".into(),
                        message: msg,
                    });
                    return Ok(Restore::Miss(log));
                }
            }
            found = Some((data, plan, false));
        }
        let Some((data, plan, from_trace)) = found else {
            return Ok(Restore::Miss(log));
        };
        let native = plan.iter().any(|(a, _)| a.ends_with(".slean"));
        if pc.writable && from_trace {
            let entry = super::cache_cmd::Entry {
                input: input.hex(),
                out: data.clone(),
            };
            let _ = super::cache_cmd::write_map_as(&ac.dir, &pc.scope, &[entry], None, None, false);
        }
        // `replayCachedIfUpToDate`, else `clearOutputArtifacts` and the fetch trace.
        let up_to_date = saved.is_some_and(|t| t.dep_hash == input);
        if !up_to_date {
            for f in [
                &m.ltar,
                &m.olean,
                &m.olean_server,
                &m.olean_private,
                &m.ilean,
                &m.ir_sig,
                &m.ir,
                &m.c,
                &m.slean,
            ] {
                let _ = std::fs::remove_file(f);
                let _ = std::fs::remove_file(hash_file(f));
            }
            let tf = TraceFile {
                dep_hash: input,
                inputs: Value::Array(Vec::new()),
                outputs: Some(data.clone()),
                log: Vec::new(),
                synthetic: true,
            };
            tf.write(&m.trace_file)
                .map_err(|e| format!("{}: {e}", m.trace_file.display()))?;
        } else if native {
            // (Leftover `.olean` and `.ir` files would shadow the restored `.slean`.)
            for f in [
                &m.olean,
                &m.olean_server,
                &m.olean_private,
                &m.ir_sig,
                &m.ir,
            ] {
                let _ = std::fs::remove_file(f);
            }
        }
        // `restoreNeededArtifacts`: the `.ilean` alone, unless the package restores them all (or
        // the module is kept natively, read where its library directory holds it).
        let needed_only = !native && pc.writable && !pc.restore_all;
        let mut cached: Option<CachedArts> = None;
        if needed_only {
            let Some(out) = Outputs::from_descrs(&data) else {
                return Ok(Restore::Miss(log));
            };
            let at: HashMap<PathBuf, PathBuf> = plan
                .iter()
                .filter(|(_, f)| *f != m.ilean)
                .map(|(a, f)| (f.clone(), arts.join(a)))
                .collect();
            cached = Some((out, at));
        }
        for (art, file) in plan {
            let src = arts.join(&art);
            if file.exists() || (needed_only && file != m.ilean) {
                continue;
            }
            log.push(LogEntry {
                level: "trace".into(),
                message: format!("found artifact in cache: {}", src.display()),
            });
            if let Some(d) = file.parent() {
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            }
            if std::fs::hard_link(&src, &file).is_err() {
                std::fs::copy(&src, &file).map_err(|e| format!("{}: {e}", file.display()))?;
                if let Ok(md) = std::fs::metadata(&file) {
                    let mut perms = md.permissions();
                    perms.set_readonly(true);
                    let _ = std::fs::set_permissions(&file, perms);
                }
            }
            log.push(LogEntry {
                level: "trace".into(),
                message: format!("restored artifact from cache to: {}", file.display()),
            });
            // `writeFileHash file art.hash` (an `.slean`'s content id is no Lake hash: none).
            if let Some(h) = art.split('.').next().filter(|_| !art.ends_with(".slean")) {
                let _ = std::fs::write(hash_file(&file), h);
            }
        }
        // `replayCachedIfUpToDate` replays (or reuses) an up-to-date trace; a download fetched.
        let verb = if fetched {
            "Fetched"
        } else if up_to_date && saved.is_some_and(|t| !(t.synthetic && t.log.is_empty())) {
            "Replayed"
        } else {
            "Reused"
        };
        let mut log = log;
        if up_to_date
            && verb == "Replayed"
            && let Some(t) = saved
        {
            let mut replayed = t.log.clone();
            replayed.append(&mut log);
            log = replayed;
        }
        Ok(Restore::Done(verb, log, false, cached))
    }

    /// spec 031 FR47, FR57: `fetchFromCache?`'s archive branch: a mapping whose outputs are the
    /// module's archive alone (`ltar`, downloaded from its service if missing): the job
    /// `Unpacked` (or `Fetched`), the module's outputs cleared, the archive unpacked
    /// (`unpackLtar`, its command logged) with the module's input hash. Then the trace it held: its
    /// outputs restored from the cache when they are all there, else the archive restored into the
    /// build directory and the trace's log replayed; in a package that writes the cache, the
    /// outputs are then saved with the archive (`Restore::Done`'s flag).
    fn restore_ltar(
        &self,
        i: usize,
        input: Hash,
        ltar: &str,
        service: Option<&str>,
        scope: Option<&super::cache_service::Scope>,
        mut log: Vec<LogEntry>,
        fetched_before: bool,
    ) -> Result<Restore, String> {
        let Some(ac) = &self.art_cache else {
            return Ok(Restore::Miss(log));
        };
        let m = &self.modules[i];
        let writable = ac.pkgs.get(m.pkg).is_some_and(|c| c.writable);
        let arts = ac.dir.join("artifacts");
        let mut fetched = fetched_before;
        if let Err(issues) = resolve_artifact(&arts, ltar, service, scope, &mut log, &mut fetched) {
            let mut msg = format!(
                "input '{}' found in package artifact cache, but some output(s) have issues:",
                &input.hex()[..7]
            );
            for e in issues {
                msg.push_str(&format!("\n- {}", e.message));
            }
            log.push(LogEntry {
                level: "trace".into(),
                message: msg,
            });
            return Ok(Restore::Miss(log));
        }
        for f in [
            &m.ltar,
            &m.olean,
            &m.olean_server,
            &m.olean_private,
            &m.ilean,
            &m.ir_sig,
            &m.ir,
            &m.c,
            &m.slean,
        ] {
            let _ = std::fs::remove_file(f);
            let _ = std::fs::remove_file(hash_file(f));
        }
        let cmd = unpack_ltar(&self.toolchain, m, &arts.join(ltar), input)?;
        log.push(LogEntry {
            level: "trace".into(),
            message: cmd,
        });
        let verb = if fetched { "Fetched" } else { "Unpacked" };
        let unpacked = TraceFile::read(&m.trace_file)
            .ok()
            .flatten()
            .and_then(Result::ok);
        let restore_one = |log: &mut Vec<LogEntry>, art: &str, file: &Path| -> Result<(), String> {
            let src = arts.join(art);
            log.push(LogEntry {
                level: "trace".into(),
                message: format!("found artifact in cache: {}", src.display()),
            });
            if let Some(d) = file.parent() {
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            }
            let _ = std::fs::remove_file(file);
            if std::fs::hard_link(&src, file).is_err() {
                std::fs::copy(&src, file).map_err(|e| format!("{}: {e}", file.display()))?;
            }
            log.push(LogEntry {
                level: "trace".into(),
                message: format!("restored artifact from cache to: {}", file.display()),
            });
            if let Some(h) = art.split('.').next().filter(|_| !art.ends_with(".slean")) {
                let _ = std::fs::write(hash_file(file), h);
            }
            Ok(())
        };
        // `getArtifactsUsingTrace?` on the trace the archive held.
        if let Some(t) = &unpacked
            && t.dep_hash == input
            && let Some(data) = &t.outputs
            && let Some(plan) = self.cache_restore_plan(i, data)
            && plan.iter().all(|(a, _)| arts.join(a).is_file())
        {
            for (art, file) in &plan {
                if !file.exists() {
                    restore_one(&mut log, art, file)?;
                }
            }
            if !m.ltar.exists() {
                restore_one(&mut log, ltar, &m.ltar)?;
            }
            return Ok(Restore::Done(verb, log, writable, None));
        }
        // The archive restored (`restoreAll`), the trace's log replayed (`replayIfUpToDate'`).
        restore_one(&mut log, ltar, &m.ltar)?;
        if let Some(t) = &unpacked
            && t.dep_hash == input
        {
            log.extend(t.log.iter().cloned());
        }
        Ok(Restore::Done(verb, log, writable, None))
    }

    /// spec 031 FR47: what a module's cached outputs `data` restore, in `restoreAllArtifacts`'
    /// order: (artifact, build file) for its `.slean` (`s`, natively) or `.olean` files, its
    /// `.ilean`, its `.ir.sig` and `.ir` (not natively: the `.slean` holds them) and its `.c`;
    /// `None` when they lack the module's own file or its `.ilean`.
    fn cache_restore_plan(&self, i: usize, data: &Value) -> Option<Vec<(String, PathBuf)>> {
        let m = &self.modules[i];
        let name_of = |key: &str| data.get(key).and_then(Value::as_str).map(str::to_string);
        let oleans: Vec<String> = data
            .get("o")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        let mut plan: Vec<(String, PathBuf)> = Vec::new();
        let slean = name_of("s").filter(|_| self.native_slean);
        match &slean {
            Some(s) => plan.push((s.clone(), m.slean.clone())),
            None => {
                if oleans.is_empty() {
                    return None;
                }
                let files = [&m.olean, &m.olean_server, &m.olean_private];
                for (o, f) in oleans.iter().zip(files) {
                    plan.push((o.clone(), f.clone()));
                }
            }
        }
        plan.push((name_of("i")?, m.ilean.clone()));
        if slean.is_none() {
            if let Some(rs) = name_of("rs") {
                plan.push((rs, m.ir_sig.clone()));
            }
            if let Some(r) = name_of("r") {
                plan.push((r, m.ir.clone()));
            }
        }
        if let Some(c) = name_of("c") {
            plan.push((c, m.c.clone()));
        }
        if let Some(l) = name_of("l") {
            plan.push((l, m.ltar.clone()));
        }
        Some(plan)
    }

    /// The next job number for a job other than a module's (Lake's output only).
    fn take_job_index(&self, finished: &AtomicUsize, opts: &BuildOptions) -> usize {
        if opts.lake_output {
            self.lake_pkg_count() + finished.fetch_add(1, Ordering::Relaxed) + 1
        } else {
            0
        }
    }

    /// `Module.recBuildLeanCToOExport` (spec 031 FR17): module `cos[j]`'s C file compiled to its
    /// `.c.o.export` with Lake's arguments unless the object file's trace is up to date. `None`
    /// when the module did not build (Lake's job then ends without a log).
    fn build_co(
        &self,
        j: usize,
        opts: &BuildOptions,
        done: &[OnceLock<Done>],
        finished: &AtomicUsize,
    ) -> Option<Result<Hash, String>> {
        self.build_object(self.cos[j], true, opts, done, finished)
    }

    /// Module `i`'s object file: with exports (`Module.recBuildLeanCToOExport`: `-DLEAN_EXPORTING`,
    /// `<c>.o.export`) or, spec 031 FR81, without (`recBuildLeanCToONoExport`: `<c>.o.noexport`).
    fn build_object(
        &self,
        i: usize,
        export: bool,
        opts: &BuildOptions,
        done: &[OnceLock<Done>],
        finished: &AtomicUsize,
    ) -> Option<Result<Hash, String>> {
        let m = &self.modules[i];
        // The caption: the suffix only when verbose.
        let caption = match (opts.verbose, export) {
            (true, true) => format!("{}:c.o (with exports)", m.name),
            (true, false) => format!("{}:c.o (without exports)", m.name),
            (false, _) => format!("{}:c.o", m.name),
        };
        let Some(c_hash) = done[i].get().and_then(|d| d.c) else {
            let index = self.take_job_index(finished, opts);
            if opts.lake_output && opts.verbose {
                lake_write(opts, &self.lake_ran(index, &caption));
            }
            return None;
        };
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        // `Module.leancArgs` (traced, with `-DLEAN_EXPORTING`) and `Module.weakLeancArgs`.
        let mut traced = p.config.lean.build_type.min(l.lean.build_type).leanc_args();
        traced.extend(p.config.lean.more_leanc_args.iter().cloned());
        traced.extend(l.lean.more_leanc_args.iter().cloned());
        if export {
            traced.push("-DLEAN_EXPORTING".into());
        }
        let weak: Vec<String> = p
            .config
            .lean
            .weak_leanc_args
            .iter()
            .chain(&l.lean.weak_leanc_args)
            .cloned()
            .collect();
        let lean = self.toolchain.lean_trace();
        let trace = exe::co_trace(
            exe::c_trace(&m.name.to_string(), &m.c, c_hash, &lean),
            &lean,
            &traced,
            &self.toolchain.target,
        );
        let o = PathBuf::from(format!(
            "{}.o.{}",
            m.c.display(),
            if export { "export" } else { "noexport" }
        ));
        let sysroot = &self.toolchain.sysroot;
        Some(
            self.build_artifact(&o, "o", &caption, &trace, opts, finished, || {
                exe::run_proc(
                    &exe::cc(sysroot),
                    &exe::compile_args(sysroot, &o, &m.c, &weak, &traced),
                )
            }),
        )
    }

    /// `LeanExe.recBuildExe` (spec 031 FR17): executable `k` linked from its object files with
    /// Lake's arguments (through a response file) unless its trace is up to date. `None` when an
    /// object file did not build.
    fn build_exe(
        &self,
        k: usize,
        opts: &BuildOptions,
        co_done: &[OnceLock<Option<Hash>>],
        finished: &AtomicUsize,
    ) -> Option<Result<Hash, String>> {
        let e = &self.exes[k];
        let caption = format!("{}:exe", e.name);
        let mut objs: Vec<(PathBuf, Hash)> = Vec::new();
        for &m in &e.objs {
            let hash = self.co_of[m]
                .and_then(|j| co_done[j].get().copied())
                .flatten();
            let Some(hash) = hash else {
                let index = self.take_job_index(finished, opts);
                // spec 031 FR80: `recComputeModuleLinkInfo` fails when the root's transitive imports
                // cannot be computed; a module that failed to build fails it silently.
                let root = e.objs[0];
                if self.bad_headers[root] {
                    let msg = format!(
                        "bad imports (see the '{}' job for details)",
                        self.modules[root].name
                    );
                    if opts.lake_output {
                        let n = self.lake_job_count();
                        lake_write(
                            opts,
                            &format!("✖ [{index}/{n}] Running {caption}\nerror: {msg}\n"),
                        );
                    }
                    return Some(Err(msg));
                }
                if opts.lake_output && opts.verbose {
                    lake_write(opts, &self.lake_ran(index, &caption));
                }
                return None;
            };
            let c = &self.modules[m].c;
            objs.push((PathBuf::from(format!("{}.o.export", c.display())), hash));
        }
        let p = &self.ws.packages[e.pkg];
        let l = &p.config.lean_libs[e.lib];
        // `LeanLib.linkArgs` and `weakLinkArgs` of the root's library, and
        // `LeanExe.exeOnlyLinkArgs`.
        let link: Vec<String> = p
            .config
            .lean
            .more_link_args
            .iter()
            .chain(&l.lean.more_link_args)
            .cloned()
            .collect();
        let weak_link: Vec<String> = p
            .config
            .lean
            .weak_link_args
            .iter()
            .chain(&l.lean.weak_link_args)
            .cloned()
            .collect();
        let exe_only: Vec<String> = if e.support_interpreter {
            vec!["-rdynamic".into()]
        } else {
            Vec::new()
        };
        let lean = self.toolchain.lean_trace();
        let root = self.modules[e.objs[0]].name.to_string();
        let trace = exe::exe_trace(
            exe::link_info_trace(&root, &objs, &link),
            &exe_only,
            &lean,
            &self.toolchain.target,
        );
        let sysroot = &self.toolchain.sysroot;
        Some(
            self.build_artifact(&e.file, "", &caption, &trace, opts, finished, || {
                // `self.exeOnlyLinkArgs ++ info.args`, then `mkLeanLinkArgs` into `mkArgs`'s
                // response file.
                let args: Vec<String> = exe_only
                    .iter()
                    .chain(&weak_link)
                    .chain(&link)
                    .cloned()
                    .collect();
                let paths: Vec<PathBuf> = objs.iter().map(|(o, _)| o.clone()).collect();
                let rsp = PathBuf::from(format!("{}.rsp", e.file.display()));
                // spec 035 FR10: the link planned for slean's toolchain, as Lake's `compileExe`
                // plans it (a program importing Lean or Lake on slean's `libleanshared`).
                let mut planned = vec!["-o".to_string(), e.file.display().to_string()];
                planned.extend(exe::link_args(sysroot, &paths, &args));
                let planned = match slean_ir::exe_link::plan(&planned) {
                    Ok(p) => p,
                    Err(err) => {
                        let entry = LogEntry {
                            level: "error".into(),
                            message: err,
                        };
                        return (vec![entry], false);
                    }
                };
                if let Err(err) = std::fs::write(&rsp, exe::rsp_contents(&planned[2..])) {
                    let entry = LogEntry {
                        level: "error".into(),
                        message: format!("{}: {err}", rsp.display()),
                    };
                    return (vec![entry], false);
                }
                exe::run_proc(
                    &exe::cc(sysroot),
                    &[
                        "-o".into(),
                        e.file.display().to_string(),
                        format!("@{}", rsp.display()),
                    ],
                )
            }),
        )
    }

    /// `LeanLib.recBuildStatic` without exports (spec 031 FR28): the library's object files
    /// (`Job.collectArray … "objs"`, their traces mixed in order) archived by `compileStaticLib`
    /// (`ar rcs <lib> @<lib>.rsp`, the toolchain's `ar`), as `buildArtifactUnlessUpToDate`
    /// does with extension `a`; `None` when an object file did not build.
    /// spec 031 FR57: `Module.recBuildLtar`: the module's archive once it is built, reused when its
    /// `.ltar` exists (`ltar?` among its artifacts), else packed (`packLtar`, shown as built); under
    /// `--no-build` a missing archive fails the job (and wants a rebuild). Its hash is saved as Lake
    /// saves an artifact's (`computeArtifact`). `None` when the module did not build.
    fn build_ltar(
        &self,
        k: usize,
        opts: &BuildOptions,
        done: &[OnceLock<Done>],
        finished: &AtomicUsize,
    ) -> Option<Result<Hash, String>> {
        let i = self.ltars[k];
        let m = &self.modules[i];
        let caption = format!("{}:ltar", m.name);
        let index = self.take_job_index(finished, opts);
        if done[i].get().is_none_or(|d| d.export.is_none()) {
            if opts.lake_output && opts.verbose {
                lake_write(opts, &self.lake_ran(index, &caption));
            }
            return None;
        }
        if m.ltar.exists() {
            let h = fetch_file_hash(&m.ltar, opts.rehash, !opts.dry_run);
            if h.is_ok() && opts.lake_output && opts.verbose {
                lake_write(opts, &self.lake_ran(index, &caption));
            }
            return Some(h);
        }
        if opts.no_build || opts.dry_run {
            // (Before `updateAction .build`: the job fails as run, not built.)
            let msg = "archive does not exist and needs to be built";
            if opts.lake_output {
                let n = self.lake_job_count();
                lake_write(
                    opts,
                    &format!("✖ [{index}/{n}] Running {caption}\nerror: {msg}\n"),
                );
            }
            return Some(Err(msg.into()));
        }
        let own_slean = matches!(self.held(i), Some(super::slean_files::Held::Own(_)));
        // spec 031 FR47: `packLtar` restores a module's artifacts the cache alone holds
        // (`restoreAllArtifacts`) first.
        let mut log: Vec<LogEntry> = Vec::new();
        let at = self
            .restored_needed
            .lock()
            .ok()
            .and_then(|r| r.get(&i).cloned());
        if let Some(at) = at {
            for file in [
                &m.olean,
                &m.olean_server,
                &m.olean_private,
                &m.ilean,
                &m.ir_sig,
                &m.ir,
                &m.c,
            ] {
                let Some(src) = at.get(file) else { continue };
                if file.exists() {
                    continue;
                }
                log.push(LogEntry {
                    level: "trace".into(),
                    message: format!("found artifact in cache: {}", src.display()),
                });
                if let Some(d) = file.parent() {
                    let _ = std::fs::create_dir_all(d);
                }
                if std::fs::hard_link(src, file).is_err() {
                    let _ = std::fs::copy(src, file);
                }
                log.push(LogEntry {
                    level: "trace".into(),
                    message: format!("restored artifact from cache to: {}", file.display()),
                });
                if let Some(h) = src
                    .file_name()
                    .and_then(|n| n.to_str())
                    .and_then(|n| n.split('.').next())
                {
                    let _ = std::fs::write(hash_file(file), h);
                }
            }
        }
        // (`proc` logs the `leantar` command in the job.)
        let r = pack_ltar(&self.toolchain, m, own_slean)
            .and_then(|cmd| Ok((cmd, fetch_file_hash(&m.ltar, true, true)?)));
        let r = r.map(|(cmd, h)| {
            log.push(LogEntry {
                level: "trace".into(),
                message: cmd,
            });
            (log, h)
        });
        if opts.lake_output {
            match &r {
                Ok((log, _)) => self.lake_report_job(index, "Built", &caption, Some(0), log, opts),
                Err(e) => {
                    let log = [LogEntry {
                        level: "error".into(),
                        message: e.clone(),
                    }];
                    self.lake_report_job_failed(index, &caption, 0, &log, opts);
                }
            }
        }
        Some(r.map(|(_, h)| h))
    }

    fn build_static(
        &self,
        k: usize,
        opts: &BuildOptions,
        co_done: &[OnceLock<Option<Hash>>],
        finished: &AtomicUsize,
    ) -> Option<Result<Hash, String>> {
        let s = &self.statics[k];
        let caption = if opts.verbose {
            format!("{}:static (without exports)", s.name)
        } else {
            format!("{}:static", s.name)
        };
        let mut objs: Vec<(PathBuf, Hash)> = Vec::new();
        for &m in &s.objs {
            let hash = self.co_of[m]
                .and_then(|j| co_done[j].get().copied())
                .flatten();
            let Some(hash) = hash else {
                let index = self.take_job_index(finished, opts);
                if opts.lake_output && opts.verbose {
                    lake_write(opts, &self.lake_ran(index, &caption));
                }
                return None;
            };
            let c = &self.modules[m].c;
            objs.push((PathBuf::from(format!("{}.o.export", c.display())), hash));
        }
        // The collected job's trace (`traceRoot … "objs"` mixed with each object file's), which
        // `mapM` mixes into its own.
        let collected = objs
            .iter()
            .fold(BuildTrace::nil("objs"), |t, (path, hash)| {
                t.mix(BuildTrace::of_hash(*hash, path.display().to_string()))
            });
        let trace = BuildTrace::nil("").mix(collected);
        let ar = self.toolchain.ar();
        Some(
            self.build_artifact(&s.file, "a", &caption, &trace, opts, finished, || {
                let paths: Vec<String> =
                    objs.iter().map(|(o, _)| o.display().to_string()).collect();
                let rsp = PathBuf::from(format!("{}.rsp", s.file.display()));
                if let Err(err) = std::fs::write(&rsp, exe::rsp_contents(&paths)) {
                    let entry = LogEntry {
                        level: "error".into(),
                        message: format!("{}: {err}", rsp.display()),
                    };
                    return (vec![entry], false);
                }
                exe::run_proc(
                    &ar,
                    &[
                        "rcs".into(),
                        s.file.display().to_string(),
                        format!("@{}", rsp.display()),
                    ],
                )
            }),
        )
    }

    /// `buildArtifactUnlessUpToDate` without an artifact cache: when `file`'s saved trace has
    /// `trace`'s hash and `file` exists, its log is replayed; otherwise the file is removed,
    /// `build` runs (returning its log and whether it succeeded), and the file's hash (`.hash`)
    /// and trace are written. `ext` is the artifact's extension in the trace's `outputs`.
    #[allow(clippy::too_many_arguments)]
    fn build_artifact(
        &self,
        file: &Path,
        ext: &str,
        caption: &str,
        trace: &BuildTrace,
        opts: &BuildOptions,
        finished: &AtomicUsize,
        build: impl FnOnce() -> (Vec<LogEntry>, bool),
    ) -> Result<Hash, String> {
        let trace_file = PathBuf::from(format!("{}.trace", file.display()));
        let saved =
            TraceFile::read(&trace_file).map_err(|e| format!("{}: {e}", trace_file.display()))?;
        if let Some(Ok(t)) = &saved
            && t.dep_hash == trace.hash
            && file.exists()
        {
            let index = self.take_job_index(finished, opts);
            if opts.lake_output {
                self.lake_report_job(index, "Replayed", caption, None, &t.log, opts);
            }
            return fetch_file_hash(file, opts.rehash, !opts.dry_run);
        }
        if opts.dry_run || opts.no_build {
            let index = self.take_job_index(finished, opts);
            if opts.no_build && opts.lake_output {
                // `buildAction` under `--no-build`.
                let log = [LogEntry {
                    level: "error".into(),
                    message: "target is out-of-date and needs to be rebuilt".into(),
                }];
                self.lake_report_job_failed(index, caption, 0, &log, opts);
            }
            return Err(format!("{caption}: out of date"));
        }
        let start = Instant::now();
        let _ = std::fs::remove_file(file);
        if let Some(dir) = file.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        let (log, ok) = build();
        let ms = start.elapsed().as_millis() as u64;
        let index = self.take_job_index(finished, opts);
        if !ok {
            if opts.lake_output {
                self.lake_report_job_failed(index, caption, ms, &log, opts);
            } else {
                for e in &log {
                    eprintln!("{}: {}", e.level, e.message);
                }
            }
            return Err(format!("{caption}: failed"));
        }
        let _ = std::fs::remove_file(hash_file(file));
        let _ = std::fs::remove_file(&trace_file);
        let hash = fetch_file_hash(file, true, true)?;
        let outputs = if ext.is_empty() {
            hash.hex()
        } else {
            format!("{}.{ext}", hash.hex())
        };
        let tf = TraceFile {
            dep_hash: trace.hash,
            inputs: trace.inputs_json(),
            outputs: Some(Value::String(outputs)),
            log,
            synthetic: false,
        };
        tf.write(&trace_file)
            .map_err(|e| format!("{}: {e}", trace_file.display()))?;
        if opts.lake_output {
            self.lake_report_job(index, "Built", caption, Some(ms), &tf.log, opts);
        } else {
            eprintln!("✔ Built {caption} ({:.1}s)", ms as f64 / 1000.0);
        }
        Ok(hash)
    }

    /// spec 031 FR83: a postponed module's `irArts` job (job `k`) once it is elaborated; any
    /// other module's outputs as they are.
    #[allow(clippy::too_many_arguments)]
    fn with_ir(
        &self,
        i: usize,
        k: usize,
        info: &ImportInfo,
        out: Outputs,
        done: &[OnceLock<Done>],
        lean_path: &str,
        opts: &BuildOptions,
    ) -> Result<Option<Outputs>, String> {
        if !self.postponed(i) || opts.dry_run {
            return Ok(Some(out));
        }
        self.ir_arts(i, k, info, out, done, lean_path, opts)
    }

    /// spec 031 FR83: `Module.recBuildIRArts` for a module whose code generation is postponed:
    /// `leanir` writes its IR and C from its `.irsetup.json` (its setup) once its `.olean` exists,
    /// unless its `.ir.trace` is up to date (`buildUnlessUpToDate?`: the hash of its `.olean`
    /// files and its imports' IR signatures). Shows the `irArts` job as job `k` and returns `out`
    /// with the IR and C, or `None` when the job failed.
    #[allow(clippy::too_many_arguments)]
    fn ir_arts(
        &self,
        i: usize,
        k: usize,
        info: &ImportInfo,
        mut out: Outputs,
        done: &[OnceLock<Done>],
        lean_path: &str,
        opts: &BuildOptions,
    ) -> Result<Option<Outputs>, String> {
        let m = &self.modules[i];
        let name = m.name.to_string();
        let caption = format!("{name}:irArts");
        let t = |p: &Path, h: Hash| BuildTrace::of_hash(h, p.display().to_string());
        let mut all = BuildTrace::nil(format!("{name}:importAllArts")).mix(t(&m.olean, out.olean));
        if out.is_module {
            let missing = |what: &str| {
                format!("{name}: No {what} generated. Ensure the module system is enabled.")
            };
            all = all
                .mix(t(
                    &m.olean_server,
                    out.olean_server.ok_or_else(|| missing("server olean"))?,
                ))
                .mix(t(
                    &m.olean_private,
                    out.olean_private.ok_or_else(|| missing("private olean"))?,
                ));
        }
        let trace = BuildTrace::nil(format!("{name} (leanir)"))
            .mix(all)
            .mix(info.ir_sig_trace.clone());
        let trace_file = PathBuf::from(format!("{}.trace", m.ir.display()));
        let saved =
            TraceFile::read(&trace_file).map_err(|e| format!("{}: {e}", trace_file.display()))?;
        let pre = self.module_system_warnings(i);
        let up_to_date = matches!(&saved, Some(Ok(s)) if s.dep_hash == trace.hash) && m.ir.exists();
        let fail = |log: &[LogEntry], ms: u64| {
            if opts.lake_output {
                let mut shown = pre.clone();
                shown.extend(log.iter().cloned());
                self.lake_report_job_failed(k, &caption, ms, &shown, opts);
            }
        };
        let (verb, log, ms) = if up_to_date {
            let log = match saved {
                Some(Ok(s)) => s.log,
                _ => Vec::new(),
            };
            ("Replayed", log, None)
        } else if opts.no_build {
            // `buildAction` under `--no-build`.
            let log = [LogEntry {
                level: "error".into(),
                message: "target is out-of-date and needs to be rebuilt".into(),
            }];
            fail(&log, 0);
            return Err(format!("{caption}: out of date"));
        } else {
            let start = Instant::now();
            let stem = m
                .setup_file
                .file_name()
                .map(|f| f.to_string_lossy().replace(".setup.json", ".irsetup.json"))
                .unwrap_or_default();
            let ir_setup = m.setup_file.with_file_name(stem);
            let setup = self.setup_json(i, info, done);
            std::fs::write(&ir_setup, super::lean_json::pretty(&setup))
                .map_err(|e| format!("{}: {e}", ir_setup.display()))?;
            // `clearIROutputArtifacts`, `clearIROutputHashes`.
            for f in [&m.ltar, &m.ir_sig, &m.ir, &m.c] {
                let _ = std::fs::remove_file(f);
                let _ = std::fs::remove_file(hash_file(f));
            }
            for f in [&m.ir, &m.c] {
                if let Some(dir) = f.parent() {
                    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
                }
            }
            let leanir = self.toolchain.sysroot.join("bin").join("leanir");
            let args = [ir_setup, m.ir.clone(), m.c.clone()].map(|p| p.display().to_string());
            let (log, ok) = exe::run_proc_env(
                &leanir,
                &args,
                &[("LEAN_PATH".to_string(), lean_path.to_string())],
            );
            let ms = start.elapsed().as_millis() as u64;
            if !ok {
                fail(&log, ms);
                return Ok(None);
            }
            let tf = TraceFile {
                dep_hash: trace.hash,
                inputs: trace.inputs_json(),
                outputs: None,
                log,
                synthetic: false,
            };
            tf.write(&trace_file)
                .map_err(|e| format!("{}: {e}", trace_file.display()))?;
            ("Built", tf.log, Some(ms))
        };
        // `computeIRArtifacts`.
        let rehash = opts.rehash || !up_to_date;
        let h = |p: &Path| fetch_file_hash(p, rehash, !opts.dry_run);
        out.ir_sig = Some(h(&m.ir_sig)?);
        out.ir = Some(h(&m.ir)?);
        out.c = Some(h(&m.c)?);
        out.ir_files = true;
        if opts.lake_output {
            let mut shown = pre;
            shown.extend(log);
            self.lake_report_job(k, verb, &caption, ms, &shown, opts);
        }
        Ok(Some(out))
    }

    /// spec 015 FR21 (spec 031 DEC-6): the modules whose native code Lake would load as plugins for
    /// module `i` (the `.so` files of its precompiled imports), which a native build does not
    /// build: every transitive import in a library with `precompileModules`, every one in a library
    /// with `precompileLibrary` but `i`'s own, and every one when `i`'s library has
    /// `precompileImports`; in the plan's order. `lean` runs their `[builtin_init]` initializers, as
    /// their native code would have (`SLEAN_INTERNAL_NATIVE_IMPORTS`, perf-jit's contract).
    fn native_imports(&self, i: usize) -> Vec<Name> {
        let lib_of = |j: usize| {
            let m = &self.modules[j];
            let p = &self.ws.packages[m.pkg];
            (p, &p.config.lean_libs[m.lib])
        };
        let (p, l) = lib_of(i);
        let all = p.config.lean.precompile_imports || l.lean.precompile_imports;
        let own = (self.modules[i].pkg, self.modules[i].lib);
        let mut seen = vec![false; self.modules.len()];
        let mut stack = self.deps[i].clone();
        let mut out = Vec::new();
        while let Some(j) = stack.pop() {
            if std::mem::replace(&mut seen[j], true) {
                continue;
            }
            stack.extend(self.deps[j].iter().copied());
            let (q, k) = lib_of(j);
            let key = (self.modules[j].pkg, self.modules[j].lib);
            let other = key != own;
            // (A library the module loads runs its own initializers, spec 015 FR21.)
            if self.module_loads.get(i).is_some_and(Option::is_some)
                && self.loaded_libs.contains(&key)
            {
                continue;
            }
            if all
                || q.config.precompile_modules
                || k.precompile_modules
                || (k.precompile_library && other)
            {
                out.push(j);
            }
        }
        out.sort_unstable();
        out.into_iter()
            .map(|j| self.modules[j].name.clone())
            .collect()
    }

    /// `Module.buildLean`: clears the outputs and their `.hash` files, then runs `lean` with
    /// Lake's arguments. Returns the log to store in the trace file.
    fn run_lean(
        &self,
        i: usize,
        info: &ImportInfo,
        done: &[OnceLock<Done>],
        lean_path: &str,
        opts: &BuildOptions,
        fail_log: &mut Vec<LogEntry>,
    ) -> Result<Vec<LogEntry>, String> {
        let quiet = opts.lake_output;
        let m = &self.modules[i];
        let p = &self.ws.packages[m.pkg];
        let l = &p.config.lean_libs[m.lib];
        for f in [
            &m.ltar,
            &m.olean,
            &m.olean_server,
            &m.olean_private,
            &m.ilean,
            &m.ir_sig,
            &m.ir,
            &m.c,
            &m.slean,
        ] {
            let _ = std::fs::remove_file(f);
            let _ = std::fs::remove_file(hash_file(f));
        }
        for f in [&m.olean, &m.ilean, &m.c, &m.setup_file] {
            if let Some(d) = f.parent() {
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            }
        }
        let setup = self.setup_json(i, info, done);
        // Lake writes `(toJson setup).pretty` (`compileLeanModule`).
        std::fs::write(&m.setup_file, super::lean_json::pretty(&setup))
            .map_err(|e| format!("{}: {e}", m.setup_file.display()))?;
        // spec 015 FR21: the modules whose native initializers Lake would have loaded as plugins.
        let natives = self.native_imports(i);
        // Outside the build directory, which keeps Lake's files only; removed once `lean` exits.
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let natives_file = std::env::temp_dir().join(format!(
            "slean-native-imports-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        if !natives.is_empty() {
            let text: String = natives
                .iter()
                .map(|n| format!("{}\n", super::workspace::display_unescaped(n)))
                .collect();
            std::fs::write(&natives_file, text)
                .map_err(|e| format!("{}: {e}", natives_file.display()))?;
        }
        let mut args: Vec<String> = p.lib_weak_lean_args(l);
        args.extend(p.lib_lean_args(l));
        args.push(m.lean_file.display().to_string());
        // spec 038 FR2: in native mode `lean` writes the module as its own `.slean` (all its parts).
        let out = if self.native_slean {
            &m.slean
        } else {
            &m.olean
        };
        args.extend(["-o".into(), out.display().to_string()]);
        args.extend(["-i".into(), m.ilean.display().to_string()]);
        // spec 031 FR83: a module whose code generation is postponed gets its C from `leanir`.
        if !self.postponed(i) {
            args.extend(["-c".into(), m.c.display().to_string()]);
        }
        args.extend(["--setup".into(), m.setup_file.display().to_string()]);
        args.push("--json".into());
        let mut log = vec![LogEntry {
            level: "trace".into(),
            message: format!(
                ".> LEAN_PATH={lean_path} {} {}",
                self.toolchain.lean.display(),
                args.join(" ")
            ),
        }];
        let mut env = vec![("LEAN_PATH".to_string(), lean_path.to_string())];
        if !natives.is_empty() {
            env.push((
                "SLEAN_INTERNAL_NATIVE_IMPORTS".to_string(),
                natives_file.display().to_string(),
            ));
        }
        // spec 030 FR29: the root package's modules, once the dependencies are built, in the
        // fork-server.
        let fork = (opts.runner.is_none() && m.pkg == 0 && slean_config::debug("fork-server"))
            .then(|| self.fork_server_for_job(done, lean_path))
            .flatten();
        let ran = opts
            .runner
            .clone()
            .or_else(|| fork.map(|f| f as std::sync::Arc<dyn LeanRunner>))
            .and_then(|r| r.run(&self.toolchain.lean, &args, &env));
        let out = match ran {
            Some(out) => out,
            // spec 031 FR22: stopped with the build, its files removed.
            None => crate::children::output(
                std::process::Command::new(&self.toolchain.lean)
                    .args(&args)
                    .envs(env.iter().map(|(k, v)| (k, v))),
                &[
                    out.clone(),
                    m.olean_server.clone(),
                    m.olean_private.clone(),
                    m.ir_sig.clone(),
                    m.ir.clone(),
                    m.ilean.clone(),
                    m.c.clone(),
                    natives_file.clone(),
                ],
            ),
        }
        .map_err(|e| format!("failed to execute '{}': {e}", self.toolchain.lean.display()));
        if !natives.is_empty() {
            let _ = std::fs::remove_file(&natives_file);
        }
        let out = out?;
        let rel = m
            .lean_file
            .strip_prefix(&p.dir)
            .unwrap_or(&m.lean_file)
            .display()
            .to_string();
        let mut has_errors = false;
        let mut stray = String::new();
        for line in String::from_utf8_lossy(&out.stdout).split('\n') {
            if let Ok(msg) = serde_json::from_str::<Value>(line)
                && let Some(entry) = log_entry_of_message(&msg, &rel)
            {
                if !stray.is_empty() {
                    log.push(LogEntry {
                        level: "info".into(),
                        message: format!("stdout:\n{stray}"),
                    });
                    stray.clear();
                }
                if let Some(entry) = entry {
                    if entry.level == "error" {
                        has_errors = true;
                    }
                    if !quiet {
                        eprintln!("{}: {}", entry.level, entry.message);
                    }
                    log.push(entry);
                }
                continue;
            }
            if !(stray.is_empty() && line.is_empty()) {
                stray.push_str(line);
                stray.push('\n');
            }
        }
        if !stray.is_empty() {
            log.push(LogEntry {
                level: "info".into(),
                message: format!("stdout:\n{stray}"),
            });
        }
        let stderr = String::from_utf8_lossy(&out.stderr);
        if !stderr.trim().is_empty() {
            eprintln!("{}", stderr.trim());
            log.push(LogEntry {
                level: "info".into(),
                message: format!("stderr:\n{}", stderr.trim()),
            });
        }
        let code = out.status.code().unwrap_or(-1);
        if code == 1 && has_errors {
            *fail_log = log;
            return Err("Lean reported errors".into());
        } else if code != 0 || has_errors {
            let msg = format!("Lean exited with code {code}");
            log.push(LogEntry {
                level: "error".into(),
                message: msg.clone(),
            });
            *fail_log = log;
            return Err(msg);
        }
        Ok(log)
    }
}

/// The JSON of a `Lean.ModuleSetup`, as `lean --setup` and `lake setup-file` use it.
fn setup_value(
    name: &str,
    package: Option<String>,
    is_module: bool,
    arts: BTreeMap<String, Vec<Vec<PathBuf>>>,
    opts: &LeanOptions,
) -> Value {
    let mut o = Map::new();
    for (n, v) in &opts.0 {
        o.insert(n.to_string(), v.to_json());
    }
    let mut a = Map::new();
    for (k, v) in arts {
        a.insert(
            k,
            Value::Array(
                v.into_iter()
                    .map(|g| {
                        Value::Array(
                            g.into_iter()
                                .map(|p| Value::String(p.display().to_string()))
                                .collect(),
                        )
                    })
                    .collect(),
            ),
        );
    }
    let mut obj = Map::new();
    obj.insert("name".into(), json!(name));
    if let Some(p) = package {
        obj.insert("package".into(), json!(p));
    }
    obj.insert("isModule".into(), json!(is_module));
    obj.insert("importArts".into(), Value::Object(a));
    obj.insert("dynlibs".into(), json!([]));
    obj.insert("plugins".into(), json!([]));
    obj.insert("options".into(), Value::Object(o));
    Value::Object(obj)
}

/// A file opened in the editor, for `setup-file`: a workspace module, or a file outside any
/// library (`_unknown`).
pub struct EditedFile {
    pub file: PathBuf,
    /// The file as given on the command line (`leanFile.toString`): Lake names it so in its
    /// errors and its job (`setup-file <file>`).
    pub given: String,
    pub header: Header,
    /// The workspace module the file is, if any: package, library and name.
    pub module: Option<(usize, usize, Name)>,
}

/// `Lib.findModuleBySrc?` over the workspace: the module whose source file is `path`.
pub fn find_module_by_src(ws: &Workspace, path: &Path) -> Option<(usize, usize, Name)> {
    for p in &ws.packages {
        for (li, l) in p.config.lean_libs.iter().enumerate() {
            let src = p.lib_src_dir(l);
            let Ok(rel) = path.strip_prefix(&src) else {
                continue;
            };
            let Some(rel) = rel.to_str().and_then(|s| s.strip_suffix(".lean")) else {
                continue;
            };
            let name = Name(
                rel.split('/')
                    .map(|c| super::hash::NamePart::Str(c.to_string()))
                    .collect(),
            );
            if l.is_buildable_module(&name) {
                return Some((p.ws_idx, li, name));
            }
        }
    }
    None
}

/// `LogEntry.ofSerialMessage` for a JSON message printed by `lean --json`: `None` if the line
/// is not a message, `Some(None)` for a silent message (which Lake does not log).
fn log_entry_of_message(msg: &Value, rel_file: &str) -> Option<Option<LogEntry>> {
    let severity = msg.get("severity")?.as_str()?;
    let level = match severity {
        "information" => "info",
        "warning" => "warning",
        "error" => "error",
        _ => return None,
    };
    let pos = msg.get("pos")?;
    let line = pos.get("line")?.as_u64()?;
    let col = pos.get("column")?.as_u64()?;
    let data = msg.get("data")?.as_str()?.trim();
    if msg.get("isSilent").and_then(Value::as_bool) == Some(true) {
        return Some(None);
    }
    let caption = msg
        .get("caption")
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim();
    let text = if caption.is_empty() {
        data.to_string()
    } else {
        format!("{caption}:\n{data}")
    };
    Some(Some(LogEntry {
        level: level.into(),
        message: format!("{rel_file}:{line}:{col}: {text}"),
    }))
}

/// spec 031 FR47: a module restored with its needed artifacts alone (`restoreNeededArtifacts`):
/// its outputs (from the cached descriptors) and each build-directory file still in the cache, at
/// its cache path.
type CachedArts = (Outputs, HashMap<PathBuf, PathBuf>);

/// What `Plan::restore_from_cache` did (spec 031 FR47).
enum Restore {
    /// Restored: the job's verb (`Reused`, `Replayed`, `Unpacked` or `Fetched`), its log,
    /// whether its outputs are then saved in the cache (unpacked from a cached archive alone),
    /// and, for a module whose needed artifacts alone were restored, its outputs and where its
    /// other artifacts are (in the cache).
    Done(&'static str, Vec<LogEntry>, bool, Option<CachedArts>),
    /// Nothing restored: what the lookup logged (a download, Lake's note on a mapping whose
    /// outputs have issues), shown before the job's own log.
    Miss(Vec<LogEntry>),
}

/// `resolveArtifact` (Lake/Build/Common.lean, spec 031 FR47): the artifact `art` in the cache's
/// `arts`, else downloaded from the mapping's cache `service` at its `scope` (logged as
/// downloaded, at trace level; `curl -s -S -f -o <path> -L <url>`; checked against its hash,
/// `downloadArtifactCore`; made read-only), and `fetched` set. `Err`: the entries the failure
/// logged (`withLogErrorPos`: since the artifact's resolution began), which Lake folds into its
/// note on the mapping; they leave `log`.
fn resolve_artifact(
    arts: &Path,
    art: &str,
    service: Option<&str>,
    scope: Option<&super::cache_service::Scope>,
    log: &mut Vec<LogEntry>,
    fetched: &mut bool,
) -> Result<(), Vec<LogEntry>> {
    let path = arts.join(art);
    if path.is_file() {
        return Ok(());
    }
    let ini = log.len();
    let entry = |level: &str, message: String| LogEntry {
        level: level.into(),
        message,
    };
    let fail = |log: &mut Vec<LogEntry>, msg: String| -> Result<(), Vec<LogEntry>> {
        log.push(entry("error", msg));
        Err(log.split_off(ini))
    };
    let Some(service) = service else {
        return fail(
            log,
            format!("artifact not found in cache:\n  {}", path.display()),
        );
    };
    *fetched = true;
    let cfg = super::cache_service::load_lake_config().ok();
    let Some(svc) = cfg.as_ref().and_then(|c| c.find(service)).cloned() else {
        return fail(
            log,
            format!("artifact cache service is not configured: {service}"),
        );
    };
    let Some(scope) = scope else {
        return fail(
            log,
            "artifact with associated cache service but no scope".into(),
        );
    };
    let Some(hash) = art.split('.').next().and_then(Hash::from_hex) else {
        return fail(
            log,
            format!("artifact not found in cache:\n  {}", path.display()),
        );
    };
    let url = super::cache_service::artifact_url(hash, &svc, scope);
    log.push(entry(
        "trace",
        format!(
            "downloaded artifact {hash}\n  local path: {}\n  remote URL: {url}",
            path.display()
        ),
    ));
    // `download`: an existing file clobbered, the parent directories made.
    if path.exists() {
        let _ = std::fs::remove_file(&path);
    } else if let Some(d) = path.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    let curl = super::cache_service::curl();
    // `proc` logs the command (`mkCmdLog`).
    log.push(entry(
        "trace",
        format!("./> {curl} -s -S -f -o {} -L {url}", path.display()).replacen("./>", ".>", 1),
    ));
    let out = std::process::Command::new(&curl)
        .args(["-s", "-S", "-f", "-o"])
        .arg(&path)
        .args(["-L", &url])
        .stdin(std::process::Stdio::null())
        .output();
    let out = match out {
        Ok(o) => o,
        Err(e) => return fail(log, format!("failed to execute '{curl}': {e}")),
    };
    // `logOutput`: as info when curl fails, at trace level (`quiet`) when it succeeds.
    let level = if out.status.success() {
        "trace"
    } else {
        "info"
    };
    for (what, bytes) in [("stdout", &out.stdout), ("stderr", &out.stderr)] {
        let text = String::from_utf8_lossy(bytes);
        if !text.trim().is_empty() {
            log.push(entry(level, format!("{what}:\n{}", text.trim())));
        }
    }
    if !out.status.success() {
        let code = out.status.code().unwrap_or(1);
        return fail(
            log,
            format!("external command '{curl}' exited with code {code}"),
        );
    }
    let actual = std::fs::read(&path)
        .map(|b| Hash::of_bytes(&b))
        .unwrap_or(Hash(0));
    if actual != hash {
        let _ = std::fs::remove_file(&path);
        return fail(
            log,
            format!(
                "{}: downloaded artifact hash mismatch, got {actual}",
                path.display()
            ),
        );
    }
    if let Ok(md) = std::fs::metadata(&path) {
        let mut perms = md.permissions();
        perms.set_readonly(true);
        let _ = std::fs::set_permissions(&path, perms);
    }
    Ok(())
}

/// Lake's `Env.noCache`: `LAKE_NO_CACHE` (a boolean, `envToBool?`), off by default.
fn lake_no_cache() -> bool {
    std::env::var("LAKE_NO_CACHE")
        .ok()
        .and_then(|v| match v.to_ascii_lowercase().as_str() {
            "y" | "yes" | "t" | "true" | "on" | "1" => Some(true),
            "n" | "no" | "f" | "false" | "off" | "0" => Some(false),
            _ => None,
        })
        .unwrap_or(false)
}

fn hash_file(p: &Path) -> PathBuf {
    let mut s = p.as_os_str().to_os_string();
    s.push(".hash");
    s.into()
}

/// `fetchFileHash` (binary): the `.hash` file's value if present and trusted, else the
/// content hash, saved to the `.hash` file when `write`.
fn fetch_file_hash(p: &Path, rehash: bool, write: bool) -> Result<Hash, String> {
    let hf = hash_file(p);
    if !rehash
        && let Ok(s) = std::fs::read_to_string(&hf)
        && let Some(h) = Hash::from_hex(s.trim_end())
    {
        return Ok(h);
    }
    let bytes = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
    let h = Hash::of_bytes(&bytes);
    if write {
        std::fs::write(&hf, h.hex()).map_err(|e| format!("{}: {e}", hf.display()))?;
    }
    Ok(h)
}

/// slean's cache root (spec 007 FR1: `$XDG_CACHE_HOME/slean`, else `~/.cache/slean`), else the
/// temporary directory's `slean`: where the lake path keeps what it must not write in the
/// workspace (spec 031 FR3).
fn slean_cache_dir() -> PathBuf {
    slean_config::cache_root().unwrap_or_else(|| std::env::temp_dir().join("slean"))
}

/// The file in `dir` that keeps `lean --version`'s line for the binary at `lean`: named by the
/// binary's identity, so another binary at the same path has another entry.
pub fn version_cache_entry(lean: &Path, dir: &Path) -> Option<PathBuf> {
    let m = std::fs::metadata(lean).ok()?;
    let id = slean_olean::archive::FileId::of_metadata(&m);
    Some(dir.join(format!(
        "lean-version-{}-{}-{}-{}.{}-{}.{}",
        id.dev, id.ino, id.size, id.mtime, id.mtime_ns, id.ctime, id.ctime_ns
    )))
}

/// spec 031 FR19: `lean --version`'s line for the binary at `lean`, kept in `cache` (when given)
/// under the binary's identity (device, inode, size, modification and change times), so that a
/// replaced or rebuilt `lean` is asked again. A cold `lake build` otherwise spent most of its
/// no-op time starting `lean` for it (78-88 ms of 0.10 s, perf-daemon's measurement of Dec 12).
pub fn lean_version_line(lean: &Path, cache: Option<&Path>) -> Result<String, String> {
    let entry = cache.and_then(|dir| version_cache_entry(lean, dir));
    if let Some(e) = &entry
        && let Ok(v) = std::fs::read_to_string(e)
        && v.starts_with("Lean (version ")
    {
        return Ok(v);
    }
    let out = std::process::Command::new(lean)
        .arg("--version")
        .output()
        .map_err(|e| format!("running {} --version: {e}", lean.display()))?;
    let v = String::from_utf8_lossy(&out.stdout).to_string();
    if out.status.success()
        && v.starts_with("Lean (version ")
        && let Some(e) = &entry
        && let Some(dir) = e.parent()
        && std::fs::create_dir_all(dir).is_ok()
    {
        // Written aside and renamed: a concurrent reader sees the whole line or none.
        let tmp = e.with_extension(format!("tmp{}", std::process::id()));
        if std::fs::write(&tmp, &v).is_ok() && std::fs::rename(&tmp, e).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
        // spec 007 FR9: a new answer keeps the directory under its budget, the oldest first
        slean_config::evict_lru(
            dir,
            slean_config::lru::lean_version_budget(),
            &[e.as_path()],
        );
    }
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR80: a target names a facet only with a `:` outside its name's escapes, and names
    /// a module as Lake's `String.toName` reads it (`Challenge.«12.34».«5»`).
    #[test]
    fn target_facets_and_escaped_names() {
        assert!(has_facet("Foo.Bar:print_src"));
        assert!(has_facet("+«a:b».c:o"));
        assert!(!has_facet("+«a:b».c"));
        assert!(!has_facet("Challenge.«12.34».«5»"));
        let n = crate::lake::config::string_to_name("Challenge.«12.34».«5»");
        assert_eq!(n.0.len(), 3);
        assert_eq!(n.to_string(), "Challenge.«12.34».«5»");
        assert_eq!(
            crate::lake::config::legal_or_simple_name("lean-svm").to_string(),
            "«lean-svm»"
        );
    }

    fn job(caption: &str) -> ProbeJob {
        ProbeJob {
            caption: caption.into(),
            verb: "Ran".into(),
            log: Vec::new(),
            ms: 0,
        }
    }

    /// spec 015 FR21 (spec 031 DEC-6): `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation
    /// with clang; unset or any other value, slean's JIT/AOT runs a pure-Lean precompiled library.
    #[test]
    fn precompilation_goes_to_clang_only_when_asked() {
        assert!(precompile_clang_wanted(Some("clang")));
        assert!(!precompile_clang_wanted(Some("1")));
        assert!(!precompile_clang_wanted(None));
        assert!(!precompile_clang_wanted(Some("0")));
        assert!(!precompile_clang_wanted(Some("")));
    }

    /// spec 031 FR3: a module trace's `Package.id?` caption is Lake's `toString` of the option: a
    /// name with a space in parentheses (`(some (Lean Book))`, Seasawher/Lean-Book), others bare.
    #[test]
    fn package_ids_print_as_lean_prints_options() {
        assert_eq!(add_paren_heuristic("Lean Book"), "(Lean Book)");
        assert_eq!(add_paren_heuristic("mathlib"), "mathlib");
        assert_eq!(add_paren_heuristic("«a b»"), "(«a b»)");
        assert_eq!(add_paren_heuristic("(a b)"), "(a b)");
        assert_eq!(add_paren_heuristic("#[a, b]"), "#[a, b]");
        assert_eq!(add_paren_heuristic("a\tb"), "(a\tb)");
    }

    /// spec 031 FR20: a target two libraries need is one job of Lake's build, and the packages'
    /// `extraDep` jobs, which the plan counts itself, are not added again.
    #[test]
    fn probed_jobs_count_once() {
        let pkg_extra = vec!["proofwidgets:extraDep".to_string()];
        let mut custom = Vec::new();
        add_probe_jobs(
            &mut custom,
            vec![
                job("proofwidgets:extraDep"),
                job("widgetJsSrcs"),
                job("proofwidgets/widgetJsAll"),
            ],
            &pkg_extra,
        );
        add_probe_jobs(
            &mut custom,
            vec![
                job("proofwidgets:extraDep"),
                job("proofwidgets/widgetJsAll"),
            ],
            &pkg_extra,
        );
        let captions: Vec<&str> = custom.iter().map(|j| j.caption.as_str()).collect();
        assert_eq!(captions, ["widgetJsSrcs", "proofwidgets/widgetJsAll"]);
    }
}

/// `relPathFrom root path` (Lake/Util/FilePath.lean): `path` without the prefix `root` and the
/// separator after it, else `path`.
fn rel_path_from(root: &Path, path: &Path) -> PathBuf {
    let (r, p) = (root.to_string_lossy(), path.to_string_lossy());
    match p.strip_prefix(r.as_ref()) {
        Some(rest) => PathBuf::from(rest.chars().skip(1).collect::<String>()),
        None => path.to_path_buf(),
    }
}

/// `Module.leanLibDir`, `Module.irDir` and `Module.fileName ext`: the directories of the module's
/// `.olean` and `.c` files, and its file name with extension `ext`.
fn module_dirs_and_name(m: &Module) -> (PathBuf, PathBuf, impl Fn(&str) -> String) {
    let dir = |f: &Path| f.parent().map(Path::to_path_buf).unwrap_or_default();
    let base = m
        .olean
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    (dir(&m.olean), dir(&m.c), move |ext: &str| {
        format!("{base}.{ext}")
    })
}

/// spec 031 FR57: `Module.packLtar` (Lake/Build/Module.lean): the module's artifacts archived into
/// its `.ltar` by `leantar -s -C <lib> -C <ir> <ltar> <name>.trace -i <idx> <file>...` (`-s`:
/// without the trace's `depHash`, which unpacking reinjects). Index 0 is the library directory's
/// files, in Lake's order: the `.olean` parts, the `.ilean` and the IR (a module held as its own
/// `.slean`, spec 038 FR2, archives that file in place of its `.olean` parts and IR, as slean's
/// Lake does); index 1 the IR directory's C file.
pub(crate) fn pack_ltar(
    toolchain: &Toolchain,
    m: &Module,
    own_slean: bool,
) -> Result<String, String> {
    let (lib, ir, name) = module_dirs_and_name(m);
    let mut args: Vec<String> = vec![
        "-s".into(),
        "-C".into(),
        lib.to_string_lossy().into_owned(),
        "-C".into(),
        ir.to_string_lossy().into_owned(),
        m.ltar.to_string_lossy().into_owned(),
        name("trace"),
    ];
    let mut add = |idx: &str, ext: &str| {
        args.extend(["-i".to_string(), idx.to_string(), name(ext)]);
    };
    if own_slean {
        add("0", "slean");
        add("0", "ilean");
    } else {
        add("0", "olean");
        for (f, ext) in [
            (&m.olean_server, "olean.server"),
            (&m.olean_private, "olean.private"),
        ] {
            if f.exists() {
                add("0", ext);
            }
        }
        add("0", "ilean");
        for (f, ext) in [(&m.ir_sig, "ir.sig"), (&m.ir, "ir")] {
            if f.exists() {
                add("0", ext);
            }
        }
    }
    if m.c.exists() {
        add("1", "c");
    }
    run_leantar(toolchain, &args, None)
}

/// spec 031 FR57: `Module.unpackLtar` (Lake/Build/Module.lean): the archive `ltar` extracted into
/// the module's directories by `leantar -C <lib> -C <ir> -x -j -`, given the input hash to write
/// as the trace's `depHash` (`[{"file": ltar, "hash": inputHash}]` on standard input).
pub(crate) fn unpack_ltar(
    toolchain: &Toolchain,
    m: &Module,
    ltar: &Path,
    input_hash: Hash,
) -> Result<String, String> {
    let (lib, ir, _) = module_dirs_and_name(m);
    let input = serde_json::json!([{"file": ltar.to_string_lossy(), "hash": input_hash.hex()}]);
    let args: Vec<String> = vec![
        "-C".into(),
        lib.to_string_lossy().into_owned(),
        "-C".into(),
        ir.to_string_lossy().into_owned(),
        "-x".into(),
        "-j".into(),
        "-".into(),
    ];
    run_leantar(toolchain, &args, Some(super::lean_json::compress(&input)))
}

/// Runs the toolchain's `leantar` (`LakeInstall.leantar`) as Lake's `proc (quiet := true)` does:
/// its output kept, and reported with the command when it fails. `Ok`: the command as Lake logs it
/// in the job (`mkCmdLog`: `.> <cmd> <args>`, a trace entry).
fn run_leantar(
    toolchain: &Toolchain,
    args: &[String],
    input: Option<String>,
) -> Result<String, String> {
    use std::io::Write as _;
    let cmd = toolchain.sysroot.join("bin").join("leantar");
    let mut child = std::process::Command::new(&cmd)
        .args(args)
        .stdin(if input.is_some() {
            std::process::Stdio::piped()
        } else {
            std::process::Stdio::null()
        })
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("{}: {e}", cmd.display()))?;
    if let (Some(text), Some(mut stdin)) = (input, child.stdin.take()) {
        stdin
            .write_all(text.as_bytes())
            .map_err(|e| format!("{}: {e}", cmd.display()))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("{}: {e}", cmd.display()))?;
    if out.status.success() {
        Ok(format!(".> {} {}", cmd.display(), args.join(" ")))
    } else {
        Err(format!(
            "external command '{}' exited with code {}\n{}{}",
            cmd.display(),
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

/// spec 031 FR57: the module an `ltar` facet target names (`+M`, or a bare `M` naming no library or
/// executable of the root package, as Lake's `resolveTargetBaseSpec` falls back to a module), when
/// the workspace has it.
fn ltar_module(ws: &Workspace, spec: &str) -> Option<Name> {
    let (m, explicit) = match spec.strip_prefix('+') {
        Some(m) => (m, true),
        None => (spec, false),
    };
    if m.contains('/') || m.starts_with('@') {
        return None;
    }
    let name = super::config::legal_or_simple_name(m);
    let root = ws.root();
    if !explicit
        && (root.config.lean_libs.iter().any(|l| l.name == name)
            || root.config.lean_exes.iter().any(|e| e.name == name))
    {
        return None;
    }
    (!ws.find_modules(&name).is_empty()).then_some(name)
}

/// spec 031 FR80: for each module, whether `transImports` fails for it (`collectImportsAux`): its
/// source cannot be read, or one of its imports' transitive imports cannot be computed.
fn bad_headers(inputs: &[Input]) -> Vec<bool> {
    fn visit(i: usize, inputs: &[Input], bad: &mut [Option<bool>]) -> bool {
        if let Some(b) = bad[i] {
            return b;
        }
        // (A cycle is reported elsewhere; it does not make a header bad.)
        bad[i] = Some(false);
        let b = inputs[i].unreadable.is_some()
            || inputs[i]
                .imports
                .iter()
                .filter_map(|(_, r)| *r)
                .any(|j| visit(j, inputs, bad));
        bad[i] = Some(b);
        b
    }
    let mut bad = vec![None; inputs.len()];
    (0..inputs.len())
        .map(|i| visit(i, inputs, &mut bad))
        .collect()
}

/// spec 031 FR81: a built-in facet target the native plan builds (`parseTargetSpec`,
/// `resolveTargetBaseSpec`): a module given by the path of its source (`findModuleBySrc?`),
/// a module's object file (`o`, `o.export`, `c.o`, `c.o.export`: with exports; `o.noexport`,
/// `c.o.noexport`: without), a library's `static` facet, an executable's `exe`.
enum FacetTarget {
    Module(Name),
    Object(Name, bool),
    Static(String, usize, usize),
    Exe(String),
}

fn facet_target(ws: &Workspace, t: &str) -> Option<FacetTarget> {
    let (base, facet) = match t.split(':').collect::<Vec<_>>().as_slice() {
        [b] => (*b, None),
        [b, f] => (*b, Some(*f)),
        _ => return None,
    };
    let module = match base.strip_prefix('+') {
        Some(m) => Some(super::config::string_to_name(m)).filter(|n| !n.is_anonymous()),
        // `resolvePath?`: an existing file whose module the workspace builds.
        None => std::fs::canonicalize(base)
            .ok()
            .filter(|p| p.is_file())
            .and_then(|p| find_module_by_src(ws, &p))
            .map(|(_, _, n)| n)
            // `resolveTargetInWorkspace`: a module, when no target or package has the name.
            .or_else(|| {
                let n = super::config::legal_or_simple_name(base);
                let named = ws.packages.iter().any(|p| {
                    p.base_name == n
                        || p.config.lean_libs.iter().any(|l| l.name == n)
                        || p.config.lean_exes.iter().any(|e| e.name == n)
                        || !p.config.described_targets.is_empty()
                });
                (facet.is_some()
                    && !base.contains(['/', '@'])
                    && !named
                    && !ws.find_modules(&n).is_empty())
                .then_some(n)
            }),
    };
    let target = |find: &dyn Fn(&super::workspace::Package) -> Option<usize>| {
        let (pkg, name) = match base.split_once('/') {
            Some((p, n)) => (Some(p.trim_start_matches('@')), n),
            None => (None, base),
        };
        let _ = name;
        ws.packages
            .iter()
            .filter(|p| pkg.is_none_or(|n| p.base_name.to_string() == n))
            .find_map(|p| find(p).map(|i| (p.ws_idx, i)))
    };
    let name_of = |b: &str| b.rsplit('/').next().unwrap_or(b).to_string();
    match (module, facet) {
        (Some(n), None) if !base.starts_with('+') => Some(FacetTarget::Module(n)),
        // A module's C (`c`, from `irArts`: `leanir`'s when code generation is postponed): the
        // jobs of its default facet.
        (Some(n), Some("c" | "irArts")) => Some(FacetTarget::Module(n)),
        (Some(n), Some("o" | "o.export" | "c.o" | "c.o.export")) => {
            Some(FacetTarget::Object(n, true))
        }
        (Some(n), Some("o.noexport" | "c.o.noexport")) => Some(FacetTarget::Object(n, false)),
        (None, Some("static")) if !base.starts_with('@') => {
            let lib = name_of(base);
            let (pi, li) = target(&|p| {
                p.config
                    .lean_libs
                    .iter()
                    .position(|l| l.name.to_string() == lib)
            })?;
            Some(FacetTarget::Static(base.to_string(), pi, li))
        }
        (None, Some("exe")) if !base.starts_with('@') => {
            let exe = name_of(base);
            target(&|p| {
                p.config
                    .lean_exes
                    .iter()
                    .position(|e| e.name.to_string() == exe)
            })?;
            Some(FacetTarget::Exe(base.to_string()))
        }
        _ => None,
    }
}

/// spec 031 FR80: whether a target spec names a facet (a `:` outside the `«»` escapes of its
/// name).
fn has_facet(t: &str) -> bool {
    let mut escaped = false;
    for c in t.chars() {
        match c {
            '«' => escaped = true,
            '»' => escaped = false,
            ':' if !escaped => return true,
            _ => {}
        }
    }
    false
}

/// spec 031 FR82: whether a `setup-file` of a module of library `li` of package `pi` lists its
/// imports' shared libraries as Lake's `plugins` (`Module.shouldPrecompileImports`) while
/// `SLEAN_TUNE=precompile=clang` keeps Lake's precompilation, which the native setup does not
/// reproduce (Lean's tests/lake/tests/precompileLink).
pub(crate) fn setup_loads_lake_plugins(ws: &Workspace, pi: usize, li: usize) -> bool {
    let p = &ws.packages[pi];
    p.config.lean_libs.get(li).is_some_and(|l| {
        precompile_clang_wanted(slean_config::tune::<String>("precompile").as_deref())
            && lib_precompile_imports(p, l)
    })
}
