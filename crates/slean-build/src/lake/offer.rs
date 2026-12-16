//! The bridge to Lake's own loader for workspaces the Rust decoder cannot load itself
//! (`lakefile.lean` packages; spec 031 FR14), in this process (FR35): no child loader. slean's
//! `lake` registers slean-lake-runner's loader here ([`set_in_process`]) when it runs inside
//! Lean's `main`. The loader loads the workspace as Lake's `build` loads it: it elaborates
//! `lakefile.lean` with slean's frontend, as user code importing Lake, and prints what Lake prints.
//! Then it describes the workspace (each package's configuration as the TOML `translate-config`
//! writes, and what that TOML cannot express). slean builds when it plans the described workspace;
//! otherwise Lake runs the command on the workspace it already loaded, so a load's side effects
//! and messages happen once.
//!
//! The native path starts outside Lean's `main`. A recorded description (FR26) decides alone
//! there. An offer that needs the loader instead answers [`Offer::InLean`] (and a recorded
//! description that needs Lake, [`Pending::lake_runs`]'s `None`): slean's `lake` then runs the
//! native path again inside Lean's `main`, where the loader is registered. Nothing was built or
//! printed before that point.

use super::build::LakeProbe;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// spec 031 FR35: a loader of `lakefile.lean` workspaces in this process (slean-lake-runner's).
pub trait InProcess: Sync {
    /// Loads the workspace of `lake <args>` as Lake loads it (printing what Lake prints) and
    /// describes it: the description's text (as [`parse_description`] reads it) and the loaded
    /// workspace. `Err` is the exit code of the command the loader ran itself instead: a command
    /// line it does not run exactly as Lake would, or a load that failed (its errors printed).
    fn describe(&self, args: &[String]) -> Result<(String, Box<dyn Session>), i32>;

    /// spec 031 FR34: the configuration of a dependency's `lakefile.lean`, loaded as Lake's
    /// `Workspace.addDepPackage'` loads it (its log printed at `load`'s level), as the TOML
    /// `translate-config` writes, and whether it declares `post_update` hooks; `Err` when the load
    /// failed (its errors printed).
    fn load_package(&self, load: &PackageLoad) -> Result<(String, bool), ()> {
        let _ = load;
        Err(())
    }

    /// spec 031 FR34: the `post_update` hooks of every package of the workspace `lake <args>`
    /// loads from its manifest (`Package.runPostUpdateHooks`, in the workspace's order): the exit
    /// code (1 when a hook failed, its errors printed).
    fn post_update_hooks(&self, args: &[String]) -> i32 {
        let _ = args;
        1
    }

    /// spec 031 FR39: the root package of `lake <args>` (`loadPackage` of `mkLoadConfig`'s
    /// configuration: `-d`, `-f`, `-K`; its log printed at `out_lv`, in the ANSI mode `ansi`) and
    /// its configuration in the language `lang` (0 `lean`, 1 `toml`; `Package.mkConfigString`):
    /// the package's configuration file and the text; `Err` when either failed (its errors
    /// printed).
    fn config_string(&self, root: &RootLoad, lang: u8) -> Result<(PathBuf, String), ()> {
        let _ = (root, lang);
        Err(())
    }

    /// spec 031 FR40: `lake <args>`'s `lake shake` on the workspace loaded in this process: its
    /// exit code, or `None` for a command line the loader declines.
    fn shake(&self, args: &[String]) -> Option<i32> {
        let _ = args;
        None
    }

    /// spec 031 FR50: `lake <args>`'s `lake query` on the workspace loaded in this process: its
    /// exit code, or `None` for a command line the loader declines.
    fn query(&self, args: &[String]) -> Option<i32> {
        let _ = args;
        None
    }

    /// spec 031 FR51: `lake <args>`'s `lake self-check` (the installations Lake detects, and its
    /// check of their Lean commit): its exit code, or `None` for a command line the loader
    /// declines.
    fn self_check(&self, args: &[String]) -> Option<i32> {
        let _ = args;
        None
    }

    /// spec 031 FR52: `lake <args>`'s `lake lean`, `lake samply`, `lake check`, `lake comparator`
    /// or `lake query-kind` in this process: its exit code, or `None` for a command line the
    /// loader declines.
    fn lean_bound(&self, args: &[String]) -> Option<i32> {
        let _ = args;
        None
    }

    /// spec 031 FR54: `lake <args>`'s `lake script …` (`list`, `run`, `doc`; also `lake scripts`
    /// and `lake run`) on a `lakefile.lean` workspace, in this process: its exit code, or `None`
    /// when the loader does not run it.
    fn script(&self, args: &[String]) -> Option<i32> {
        let _ = args;
        None
    }

    /// spec 031 FR54: `lake <args>`'s `lake lint` with builtin linting on (`runBuiltinLint`, then
    /// the driver), in this process: its exit code, or `None` when the loader does not run it.
    fn lint(&self, args: &[String]) -> Option<i32> {
        let _ = args;
        None
    }
}

/// spec 031 FR39: the root package to load (`LakeOptions.mkLoadConfig`).
#[derive(Clone, Debug)]
pub struct RootLoad {
    /// The workspace directory (`-d`), resolved.
    pub dir: PathBuf,
    /// The configuration file relative to it (`-f`, else `lakefile`, its language detected).
    pub config_file: String,
    /// `-K`'s options (`lakeOpts`).
    pub opts: Vec<(String, String)>,
    pub out_lv: u8,
    pub ansi: u8,
}

/// spec 031 FR34: a dependency to load (Lake/Load/Resolve.lean's `mkDepLoadConfig`).
#[derive(Clone, Debug)]
pub struct PackageLoad {
    pub ws_dir: PathBuf,
    pub pkg_dir: PathBuf,
    pub rel_pkg_dir: String,
    /// The configuration file, resolved (`lakefile.lean`).
    pub rel_config_file: String,
    pub rel_manifest_file: String,
    pub name: String,
    pub scope: String,
    pub remote_url: String,
    /// The requirement's `options` (`lakeOpts`).
    pub opts: Vec<(String, String)>,
    pub pkg_idx: usize,
    /// The log's level (`LogLevel`'s rank) and `AnsiMode` (0 auto, 1 on, 2 off).
    pub out_lv: u8,
    pub ansi: u8,
    /// `reconfigure`: the configuration elaborated again (a dependency's, in an update).
    pub reconfigure: bool,
}

/// spec 031 FR35: a workspace [`InProcess`] loaded.
pub trait Session {
    /// Lake's answer to a probe request (spec 031 FR20: a line per library, its package's
    /// directory and its name separated by a tab; `build` when the probe builds what only Lake
    /// builds), as [`parse_probes`] reads it.
    fn probes(&mut self, request: &str, build: bool) -> String;
    /// Lake runs the command on the loaded workspace: its exit code.
    fn lake_runs(self: Box<Self>) -> i32;
}

static IN_PROCESS: OnceLock<&'static dyn InProcess> = OnceLock::new();

/// Registers the loader (once; later registrations are ignored).
pub fn set_in_process(loader: &'static dyn InProcess) {
    let _ = IN_PROCESS.set(loader);
}

fn in_process() -> Option<&'static dyn InProcess> {
    IN_PROCESS.get().copied()
}

/// The registered loader (`None` outside Lean's `main`).
pub fn loader() -> Option<&'static dyn InProcess> {
    in_process()
}

/// What Lake loaded: the root's directory, each package's configuration by its (canonical)
/// directory, as the TOML `translate-config` writes, and `setup-file`'s header if one was given.
#[derive(Debug)]
pub struct Description {
    pub root: PathBuf,
    pub configs: HashMap<PathBuf, String>,
    pub header: Option<serde_json::Value>,
    /// spec 031 FR25: per package directory, each library's default facets as Lake names them
    /// (full names, which the TOML's `defaultFacets` may have lost: `encodeFacets` erases a head).
    pub facets: HashMap<PathBuf, HashMap<String, Vec<String>>>,
    /// spec 031 FR25: per package directory, the declarations its TOML cannot express.
    pub targets: HashMap<PathBuf, Vec<super::config::DescribedTarget>>,
    /// spec 031 FR54: per package directory, its scripts' names (`Package.scripts`' keys).
    pub scripts: HashMap<PathBuf, Vec<String>>,
}

/// What became of the offer.
pub enum Offer {
    /// The loader ran the command itself (it does not run this command line as Lake would, or the
    /// load failed): its exit code.
    Ran(i32),
    /// The workspace is described: slean plans it.
    Described(Pending),
    /// The workspace needs the loader, which is registered only inside Lean's `main`: the native
    /// path runs again there.
    InLean,
}

/// A described workspace awaiting slean's decision: loaded in this process, or a recorded
/// description (spec 031 FR26) with nothing loaded yet; Lake loads it only for a decision that
/// needs it.
pub struct Pending {
    session: Option<Box<dyn Session>>,
    /// The exit code of the command the loader ran itself when it was asked to load a recorded
    /// description's workspace and did not describe it.
    ran: Option<i32>,
    args: Vec<String>,
    pub description: Description,
}

impl Pending {
    /// The loaded workspace, loaded now for a recorded description. `Ok(None)` when the loader
    /// ran the command itself instead (its exit code in `ran`); `Err` outside Lean's `main`.
    fn session(&mut self) -> Result<Option<&mut Box<dyn Session>>, InLean> {
        if self.session.is_none() && self.ran.is_none() {
            match in_process().ok_or(InLean)?.describe(&self.args) {
                Ok((_, session)) => self.session = Some(session),
                Err(code) => self.ran = Some(code),
            }
        }
        Ok(self.session.as_mut())
    }

    /// Lake runs the command with the workspace it loaded: its exit code; `None` outside Lean's
    /// `main` for a recorded description (the native path then runs again inside it).
    pub fn lake_runs(mut self) -> Option<i32> {
        match self.session() {
            Err(InLean) => None,
            Ok(Some(_)) => Some(self.session.take().expect("a session").lake_runs()),
            Ok(None) => self.ran,
        }
    }

    /// Asks Lake to probe `libs` (each package's directory and the library's name; spec 031
    /// FR20; `build` when the probe builds what only Lake builds). `Err` when the loader ran the
    /// command itself instead ([`Pending::lake_runs`] then gives its exit code) or, for a recorded
    /// description, outside Lean's `main` ([`IN_LEAN`]).
    pub fn probe(
        &mut self,
        libs: &[(PathBuf, String)],
        build: bool,
    ) -> Result<Vec<(PathBuf, LakeProbe)>, String> {
        let request: String = libs
            .iter()
            .map(|(dir, lib)| format!("{}\t{lib}\n", dir.display()))
            .collect();
        match self.session() {
            Err(InLean) => Err(IN_LEAN.into()),
            Ok(None) => Err("lake ran the command before describing the workspace".into()),
            Ok(Some(session)) => parse_probes(&session.probes(&request, build)),
        }
    }
}

/// The loader is registered only inside Lean's `main`.
struct InLean;

/// A probe's error outside Lean's `main` (the native path then runs again inside it).
pub const IN_LEAN: &str = "the loader runs inside Lean's main";

/// Offers `lake <args>`'s workspace to the loader: its description, the loader's own run, or
/// [`Offer::InLean`] outside Lean's `main`.
pub fn offer(args: &[String]) -> Offer {
    offer_text(args).0
}

/// [`offer`] for a `lake build` of the workspace at `root` with the toolchain at `sysroot`,
/// through the description cache (spec 031 FR26): a recorded description whose inputs have not
/// changed is the offer, with nothing loaded; otherwise the loader's description is recorded.
pub fn offer_cached(args: &[String], root: &Path, sysroot: &Path) -> Offer {
    offer_cached_in(args, root, sysroot, None)
}

/// [`offer_cached`], its records in `records` rather than slean's cache.
pub fn offer_cached_in(
    args: &[String],
    root: &Path,
    sysroot: &Path,
    records: Option<&Path>,
) -> Offer {
    use super::describe_cache;
    let key = match records {
        Some(r) => describe_cache::key_in(root, sysroot, r),
        None => describe_cache::key(root, sysroot),
    };
    let recorded = key.as_ref().and_then(describe_cache::lookup);
    if let Some(description) = recorded.and_then(|t| parse_description(&t).ok())
        && description.header.is_none()
    {
        return Offer::Described(Pending {
            session: None,
            ran: None,
            args: args.to_vec(),
            description,
        });
    }
    let (offer, text) = offer_text(args);
    if let (Some(key), Offer::Described(p), Some(text)) = (&key, &offer, &text)
        && p.description.header.is_none()
    {
        describe_cache::store(key, text);
    }
    offer
}

/// [`offer`], with the description's text when the loader described the workspace.
fn offer_text(args: &[String]) -> (Offer, Option<String>) {
    let Some(loader) = in_process() else {
        return (Offer::InLean, None);
    };
    let (text, session) = match loader.describe(args) {
        Ok(d) => d,
        Err(code) => return (Offer::Ran(code), None),
    };
    match parse_description(&text) {
        Ok(description) => (
            Offer::Described(Pending {
                session: Some(session),
                ran: None,
                args: args.to_vec(),
                description,
            }),
            Some(text),
        ),
        // Lake decides: it runs the command.
        Err(_) => (Offer::Ran(session.lake_runs()), None),
    }
}

/// Reads a description as the loader writes it (slean-lake-runner's `describe`, which the FR26
/// record also holds): the directories canonical.
pub fn parse_description(text: &str) -> Result<Description, String> {
    let v: serde_json::Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
    let canonical = |p: &str| std::fs::canonicalize(p).map_err(|e| format!("{p}: {e}"));
    let root = canonical(v["root"].as_str().ok_or("root")?)?;
    let mut configs = HashMap::new();
    let mut facets = HashMap::new();
    let mut targets = HashMap::new();
    let mut scripts = HashMap::new();
    for p in v["packages"].as_array().ok_or("packages")? {
        let dir = canonical(p["dir"].as_str().ok_or("dir")?)?;
        let toml = p["toml"].as_str().ok_or("toml")?.to_string();
        if let Some(f) = p["facets"].as_object() {
            let libs = f
                .iter()
                .map(|(lib, names)| {
                    let names = names
                        .as_array()
                        .map(|a| {
                            a.iter()
                                .filter_map(|n| n.as_str().map(str::to_string))
                                .collect()
                        })
                        .unwrap_or_default();
                    (lib.clone(), names)
                })
                .collect::<HashMap<String, Vec<String>>>();
            facets.insert(dir.clone(), libs);
        }
        if let Some(ts) = p["targets"].as_array() {
            let decls = ts
                .iter()
                .filter_map(|t| {
                    Some(super::config::DescribedTarget {
                        name: t["name"].as_str()?.to_string(),
                        kind: t["kind"].as_str().unwrap_or("").to_string(),
                        libs: t["libs"]
                            .as_array()
                            .map(|a| {
                                a.iter()
                                    .filter_map(|l| l.as_str().map(str::to_string))
                                    .collect()
                            })
                            .unwrap_or_default(),
                    })
                })
                .collect::<Vec<_>>();
            targets.insert(dir.clone(), decls);
        }
        if let Some(s) = p["scripts"].as_array() {
            scripts.insert(
                dir.clone(),
                s.iter()
                    .filter_map(|n| n.as_str().map(str::to_string))
                    .collect(),
            );
        }
        configs.insert(dir, toml);
    }
    let header = match &v["header"] {
        serde_json::Value::Null => None,
        h => Some(h.clone()),
    };
    Ok(Description {
        root,
        configs,
        header,
        facets,
        targets,
        scripts,
    })
}

/// Lake's answer to a probe request ([`Session::probes`], spec 031 FR20): per library, its package's
/// directory (canonical) and its probe.
pub fn parse_probes(text: &str) -> Result<Vec<(PathBuf, LakeProbe)>, String> {
    let v: serde_json::Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
    v.as_array()
        .ok_or("probes")?
        .iter()
        .map(|p| {
            let dir = p["dir"].as_str().ok_or("probe: dir")?;
            let dir = std::fs::canonicalize(dir).map_err(|e| format!("{dir}: {e}"))?;
            Ok((dir, parse_probe(p)?))
        })
        .collect()
}

/// One library's probe (lean-patches/0071's `sleanProbe`, spec 031 FR20).
fn parse_probe(v: &serde_json::Value) -> Result<LakeProbe, String> {
    let s = |v: &serde_json::Value, k: &str| -> Result<String, String> {
        v[k].as_str()
            .map(str::to_string)
            .ok_or_else(|| format!("probe: {k}"))
    };
    let jobs = v["jobs"]
        .as_array()
        .ok_or("probe: jobs")?
        .iter()
        .map(|j| {
            let log = j["log"]
                .as_array()
                .ok_or("probe: log")?
                .iter()
                .map(|e| {
                    Ok(super::trace::LogEntry {
                        level: s(e, "level")?,
                        message: s(e, "message")?,
                    })
                })
                .collect::<Result<_, String>>()?;
            Ok(super::build::ProbeJob {
                caption: s(j, "caption")?,
                verb: s(j, "verb")?,
                log,
                ms: j["ms"].as_u64().unwrap_or(0),
            })
        })
        .collect::<Result<_, String>>()?;
    Ok(super::build::LakeProbe {
        lib: s(v, "lib")?,
        stale: v["stale"].as_bool().ok_or("probe: stale")?,
        trace: super::hash::Hash::from_hex(&s(v, "trace")?).ok_or("probe: trace")?,
        jobs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR25: a description's per-package `facets` (full names) and `targets` are read,
    /// by the package's canonical directory; a description without them (an older Lake's) has
    /// none.
    #[test]
    fn descriptions_give_facets_and_targets() {
        let d = std::env::temp_dir().join(format!("slean-offer-facets-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("dep")).unwrap();
        let text = serde_json::json!({
            "root": d,
            "packages": [
                {"dir": d, "configFile": d.join("lakefile.lean"), "toml": "name = \"w\"\n",
                 "facets": {"W": ["lean_lib.static", "shared"]},
                 "targets": [{"name": "ffi", "kind": "extern_lib", "pkg": "w", "libs": []},
                             {"name": "gen", "kind": "", "pkg": "w", "libs": ["W"]}]},
                {"dir": d.join("dep"), "configFile": d.join("dep/lakefile.toml"), "toml": ""},
            ],
            "header": null,
            "quiet": true,
        })
        .to_string();
        let desc = parse_description(&text).unwrap();
        let root = std::fs::canonicalize(&d).unwrap();
        assert_eq!(
            desc.facets[&root]["W"],
            ["lean_lib.static".to_string(), "shared".to_string()]
        );
        let targets = &desc.targets[&root];
        assert_eq!(targets.len(), 2);
        assert_eq!(
            (targets[0].name.as_str(), targets[0].kind.as_str()),
            ("ffi", "extern_lib")
        );
        assert_eq!(
            (targets[1].kind.as_str(), targets[1].libs.as_slice()),
            ("", &["W".to_string()][..])
        );
        let dep = std::fs::canonicalize(d.join("dep")).unwrap();
        assert!(!desc.facets.contains_key(&dep) && !desc.targets.contains_key(&dep));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 031 FR20: Lake answers a probe request with each library's package directory and
    /// probe, each job with its build time (`buildTime`, absent from an older answer: 0).
    #[test]
    fn probe_answers_parse() {
        let d = std::env::temp_dir().join(format!("slean-offer-probe-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let text = serde_json::json!([{
            "dir": d.to_str().unwrap(),
            "lib": "ProofWidgets",
            "stale": false,
            "trace": "00000000000000ab",
            "jobs": [{"caption": "proofwidgets/widgetJsAll", "verb": "Replayed",
                "log": [{"level": "trace", "message": "npm run build"}]},
                {"caption": "custom/stamp", "verb": "Built", "log": [], "ms": 1234}]
        }])
        .to_string();
        let probes = parse_probes(&text).unwrap();
        let (dir, probe) = &probes[0];
        assert_eq!(dir, &std::fs::canonicalize(&d).unwrap());
        assert_eq!(probe.lib, "ProofWidgets");
        assert!(!probe.stale);
        assert_eq!(
            probe.trace,
            super::super::hash::Hash::from_hex("00000000000000ab").unwrap()
        );
        assert_eq!(probe.jobs[0].verb, "Replayed");
        assert_eq!(probe.jobs[0].log[0].message, "npm run build");
        assert_eq!((probe.jobs[0].ms, probe.jobs[1].ms), (0, 1234));
        assert_eq!(probe.jobs[1].verb, "Built");
        let _ = std::fs::remove_dir_all(&d);
    }
}
