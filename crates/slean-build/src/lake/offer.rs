//! The bridge to Lake's own loader for workspaces the Rust decoder cannot load itself
//! (`lakefile.lean` packages; lean-patches/0071, spec 031 FR14). slean's `lake` runs itself as a
//! child with `--slean-describe=<dir>`, which goes straight to Lean's compiled Lake. Lake loads
//! the workspace (elaborating `lakefile.lean` as usual, printing what it prints) and, when every
//! package declares only targets a `lakefile.toml` can express, writes their configurations as
//! TOML to `<dir>/workspace.json` and waits for `<dir>/verdict`: `native` makes it exit with code
//! 254 and slean builds; anything else lets Lake run the command, whose exit code is then the
//! result. Otherwise Lake simply runs the command. The option is an argument, so the processes
//! Lake starts do not inherit it, as they would an environment variable.
//!
//! A bridge until SAFETY.md's generated export glue lets slean call the same description
//! in-process (PORTING.md).

use super::build::LakeProbe;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus};
use std::time::Duration;

/// The option that makes a `lake` run the child side of the protocol.
pub const OPTION: &str = "--slean-describe";

/// The exit code with which Lake confirms the `native` verdict.
pub const NATIVE_CODE: i32 = 254;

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
}

/// What the child Lake did with the offer.
pub enum Offer {
    /// It ran the command itself (it does not describe this workspace, or it failed or stopped
    /// before describing it): its exit code.
    Ran(i32),
    /// It described the workspace and waits for the verdict.
    Described(Pending),
}

/// A child Lake waiting for the verdict on its description, or a recorded description (spec 031
/// FR26) with no child yet: Lake then starts only for a verdict that needs it.
pub struct Pending {
    child: Option<Child>,
    /// The child's executable and arguments, for a start on demand.
    exe: PathBuf,
    args: Vec<String>,
    dir: PathBuf,
    pub description: Description,
}

impl Pending {
    fn verdict(&self, v: &str) -> std::io::Result<()> {
        let tmp = self.dir.join("verdict.tmp");
        std::fs::write(&tmp, v)?;
        std::fs::rename(&tmp, self.dir.join("verdict"))
    }

    /// Lake runs the command with the workspace it loaded: its exit code. With no child (a
    /// recorded description), the describing child starts first: a plain `lake` would be this
    /// native path again, which would offer the same record and start itself without end.
    pub fn lake_runs(mut self) -> i32 {
        if self.child.is_none() {
            match self.start_child() {
                Ok(true) => {}
                Ok(false) => {
                    let child = self.child.as_mut().expect("a child");
                    return child.wait().map_or(1, exit_code);
                }
                Err(_) => return 1,
            }
        }
        let _ = self.verdict("lake");
        match self.child.as_mut().expect("a child").wait() {
            Ok(s) => exit_code(s),
            Err(_) => 1,
        }
    }

    /// Starts the child that loads and describes the workspace (FR14), for a recorded description
    /// whose verdict needs Lake: whether it described the workspace (`false`: it exited first).
    fn start_child(&mut self) -> Result<bool, String> {
        std::fs::create_dir_all(&self.dir).map_err(|e| format!("{}: {e}", self.dir.display()))?;
        let mut child = child_command(&self.exe, &self.dir, &self.args)
            .spawn()
            .map_err(|e| format!("running {}: {e}", self.exe.display()))?;
        let described = wait_described(&mut child, &self.dir);
        self.child = Some(child);
        Ok(described?.is_some())
    }

    /// slean builds: Lake exits with [`NATIVE_CODE`]. `Err` carries any other exit code, Lake
    /// having done something else (it is then the result). With no child there is nothing to
    /// confirm.
    pub fn native(mut self) -> Result<(), i32> {
        if self.child.is_none() {
            return Ok(());
        }
        if self.verdict("native").is_err() {
            return Err(self.lake_runs());
        }
        let child = self.child.as_mut().expect("a child");
        match child.wait() {
            Ok(s) if s.code() == Some(NATIVE_CODE) => Ok(()),
            Ok(s) => Err(exit_code(s)),
            Err(_) => Err(1),
        }
    }

    /// Asks Lake to probe `libs` (each package's directory and the library's name; spec 031
    /// FR20): `<dir>/probe.txt` (a line each, the two separated by a tab), then the verdict `probe`;
    /// Lake answers in `<dir>/probes.json` and waits for the next verdict. `Err` when Lake exited instead (the verdict then has no
    /// effect: [`Pending::lake_runs`] gives its exit code). With no child, the child that loads
    /// and describes the workspace starts first.
    pub fn probe(
        &mut self,
        libs: &[(PathBuf, String)],
        build: bool,
    ) -> Result<Vec<(PathBuf, LakeProbe)>, String> {
        if self.child.is_none() && !self.start_child()? {
            return Err("lake exited before describing the workspace".into());
        }
        let req: String = libs
            .iter()
            .map(|(dir, lib)| format!("{}\t{lib}\n", dir.display()))
            .collect();
        // spec 031 FR20: `probe-build` when the build builds: Lake's own code then builds the
        // targets only it evaluates (a custom target that needs building no longer sends the build
        // to Lake). An answerer that predates it probes without building, as before.
        let flag = self.dir.join("probe-build");
        let flagged = if build {
            std::fs::write(&flag, "")
        } else {
            std::fs::remove_file(&flag).or_else(|e| {
                if e.kind() == std::io::ErrorKind::NotFound {
                    Ok(())
                } else {
                    Err(e)
                }
            })
        };
        let tmp = self.dir.join("probe.txt.tmp");
        flagged
            .and_then(|()| std::fs::write(&tmp, req))
            .and_then(|()| std::fs::rename(&tmp, self.dir.join("probe.txt")))
            .and_then(|()| self.verdict("probe"))
            .map_err(|e| format!("asking Lake to probe: {e}"))?;
        let answer = self.dir.join("probes.json");
        let mut wait = Duration::from_millis(1);
        loop {
            if answer.is_file() {
                let text = std::fs::read_to_string(&answer).map_err(|e| e.to_string())?;
                let _ = std::fs::remove_file(&answer);
                return parse_probes(&text);
            }
            match self.child.as_mut().expect("a child").try_wait() {
                Ok(Some(s)) => {
                    return Err(format!("lake exited ({}) instead of probing", exit_code(s)));
                }
                Ok(None) => {}
                Err(e) => return Err(format!("waiting for lake: {e}")),
            }
            std::thread::sleep(wait);
            wait = (wait * 2).min(Duration::from_millis(10));
        }
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// The exit code a shell reports for `s`: the code, or 128 plus the signal.
pub fn exit_code(s: ExitStatus) -> i32 {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        s.code().unwrap_or_else(|| 128 + s.signal().unwrap_or(0))
    }
    #[cfg(not(unix))]
    {
        s.code().unwrap_or(1)
    }
}

/// Whether `args` are a child's (the option is present): such a run goes to Lake unchanged.
pub fn is_child(args: &[String]) -> bool {
    args.iter()
        .any(|a| a == OPTION || a.starts_with(&format!("{OPTION}=")))
}

/// The child's command: this executable with the option first, then `args`. The request itself is
/// the argument, which the processes Lake starts do not inherit; the one variable set,
/// [`super::describe_cache::NO_RECORD`], only keeps any `lake` under the child from planning from
/// a recorded description (FR26), so that no route can bring a `lake` back to the record that
/// started it.
pub fn child_command(exe: &Path, dir: &Path, args: &[String]) -> Command {
    let mut cmd = Command::new(exe);
    cmd.arg(format!("{OPTION}={}", dir.display()))
        .args(args)
        .env(super::describe_cache::NO_RECORD, "1");
    cmd
}

/// Runs `lake <args>` as a child that offers its workspace, and waits until it described it or
/// finished.
pub fn offer(args: &[String]) -> Result<Offer, String> {
    let exe = std::env::current_exe().map_err(|e| format!("current executable: {e}"))?;
    offer_with(&as_lake(&exe), args)
}

/// [`offer`] for a `lake build` of the workspace at `root` with the toolchain at `sysroot`,
/// through the description cache (spec 031 FR26): a recorded description whose inputs have not
/// changed is the offer, with no child; otherwise the child's description is recorded.
pub fn offer_cached(args: &[String], root: &Path, sysroot: &Path) -> Result<Offer, String> {
    let exe = std::env::current_exe().map_err(|e| format!("current executable: {e}"))?;
    offer_cached_with(&as_lake(&exe), args, root, sysroot)
}

/// [`offer_cached`] with `exe` as the child.
pub fn offer_cached_with(
    exe: &Path,
    args: &[String],
    root: &Path,
    sysroot: &Path,
) -> Result<Offer, String> {
    offer_cached_in(exe, args, root, sysroot, None)
}

/// [`offer_cached_with`], its records in `records` rather than slean's cache.
pub fn offer_cached_in(
    exe: &Path,
    args: &[String],
    root: &Path,
    sysroot: &Path,
    records: Option<&Path>,
) -> Result<Offer, String> {
    use super::describe_cache;
    let key = match records {
        Some(r) => describe_cache::key_in(root, sysroot, r),
        None => describe_cache::key(root, sysroot),
    };
    let recorded = key.as_ref().and_then(describe_cache::lookup);
    if let Some(description) = recorded.and_then(|t| parse_description(&t).ok())
        && description.header.is_none()
    {
        return Ok(Offer::Described(Pending {
            child: None,
            exe: exe.to_path_buf(),
            args: args.to_vec(),
            dir: child_dir(),
            description,
        }));
    }
    let (offer, text) = offer_text(exe, args)?;
    if let (Some(key), Offer::Described(p), Some(text)) = (&key, &offer, &text)
        && p.description.header.is_none()
    {
        describe_cache::store(key, text);
    }
    Ok(offer)
}

/// A new directory name for a child's files.
fn child_dir() -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("slean-lake-{}-{nanos}", std::process::id()))
}

/// Waits until `child` described its workspace in `dir` (its `workspace.json`'s text) or exited
/// (`None`).
fn wait_described(child: &mut Child, dir: &Path) -> Result<Option<String>, String> {
    let json = dir.join("workspace.json");
    let mut wait = Duration::from_millis(1);
    loop {
        if json.is_file() {
            return std::fs::read_to_string(&json)
                .map(Some)
                .map_err(|e| e.to_string());
        }
        match child.try_wait() {
            Ok(Some(_)) => return Ok(None),
            Ok(None) => {}
            Err(e) => return Err(format!("waiting for lake: {e}")),
        }
        std::thread::sleep(wait);
        wait = (wait * 2).min(Duration::from_millis(10));
    }
}

/// This executable as `lake`: the `lake` beside it when there is one. The toolchain's `bin/lake` is
/// a link to the multi-call binary (spec 004 FR26), whose own path (`current_exe`) is `bin/lean`, and
/// the multi-call binary runs the tool its program name names: a child started through `bin/lean`
/// would be `lean`, not `lake`.
pub fn as_lake(exe: &Path) -> PathBuf {
    let lake = exe.with_file_name("lake");
    if lake.exists() {
        lake
    } else {
        exe.to_path_buf()
    }
}

/// [`offer`] with `exe` as the child (a test stands in for Lake with its own).
pub fn offer_with(exe: &Path, args: &[String]) -> Result<Offer, String> {
    offer_text(exe, args).map(|(offer, _)| offer)
}

/// [`offer_with`], with the description's text when the child described its workspace.
fn offer_text(exe: &Path, args: &[String]) -> Result<(Offer, Option<String>), String> {
    let dir = child_dir();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut child = match child_command(exe, &dir, args).spawn() {
        Ok(c) => c,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("running {}: {e}", exe.display()));
        }
    };
    let text = match wait_described(&mut child, &dir)? {
        Some(text) => text,
        None => {
            let _ = std::fs::remove_dir_all(&dir);
            let code = child.wait().map_or(1, exit_code);
            return Ok((Offer::Ran(code), None));
        }
    };
    let pending = |description| Pending {
        child: Some(child),
        exe: exe.to_path_buf(),
        args: args.to_vec(),
        dir,
        description,
    };
    Ok(match parse_description(&text) {
        Ok(description) => (Offer::Described(pending(description)), Some(text)),
        // Lake decides: it runs the command.
        Err(_) => {
            let empty = Description {
                root: PathBuf::new(),
                configs: HashMap::new(),
                header: None,
                facets: HashMap::new(),
                targets: HashMap::new(),
            };
            (Offer::Ran(pending(empty).lake_runs()), None)
        }
    })
}

/// Reads a description as lean-patches/0071's `sleanDescribe` writes it (the child's
/// `workspace.json`): the directories canonical.
pub fn parse_description(text: &str) -> Result<Description, String> {
    let v: serde_json::Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
    let canonical = |p: &str| std::fs::canonicalize(p).map_err(|e| format!("{p}: {e}"));
    let root = canonical(v["root"].as_str().ok_or("root")?)?;
    let mut configs = HashMap::new();
    let mut facets = HashMap::new();
    let mut targets = HashMap::new();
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
    })
}

/// Lake's answer to a probe request (`probes.json`, spec 031 FR20): per library, its package's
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

    /// spec 031 FR14, spec 004 FR26: the child is `lake` itself: the `lake` beside the multi-call
    /// binary, whose own path is its `lean` (started through that path it would run as `lean`).
    #[test]
    fn the_child_is_started_as_lake() {
        let d = std::env::temp_dir().join(format!("slean-offer-lake-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(d.join("lean"), "").unwrap();
        // A standalone executable is its own child.
        assert_eq!(as_lake(&d.join("lean")), d.join("lean"));
        std::os::unix::fs::symlink("lean", d.join("lake")).unwrap();
        assert_eq!(as_lake(&d.join("lean")), d.join("lake"));
        assert_eq!(as_lake(&d.join("lake")), d.join("lake"));
        let _ = std::fs::remove_dir_all(&d);
    }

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

    /// spec 031 FR14: the child gets the offer as its first argument and nothing in its
    /// environment, so the processes Lake starts (`lean`, a nested `lake`) never see it; a
    /// nested `lake` without the option runs as usual.
    #[test]
    fn the_offer_is_an_argument_not_inherited() {
        let args: Vec<String> = ["build", "Foo"].iter().map(|s| s.to_string()).collect();
        let cmd = child_command(Path::new("/x/lake"), Path::new("/tmp/d"), &args);
        let argv: Vec<String> = cmd
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(argv, ["--slean-describe=/tmp/d", "build", "Foo"]);
        // spec 031 FR26: the one variable keeps any `lake` under the child off the record.
        let envs: Vec<_> = cmd.get_envs().collect();
        assert_eq!(
            envs,
            [(
                std::ffi::OsStr::new(super::super::describe_cache::NO_RECORD),
                Some(std::ffi::OsStr::new("1"))
            )]
        );
        assert!(is_child(&argv));
        assert!(!is_child(&args));
        assert!(is_child(&["--slean-describe".to_string(), "/d".into()]));
    }
}
