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
}

/// What the child Lake did with the offer.
pub enum Offer {
    /// It ran the command itself (it does not describe this workspace, or it failed or stopped
    /// before describing it): its exit code.
    Ran(i32),
    /// It described the workspace and waits for the verdict.
    Described(Pending),
}

/// A child Lake waiting for the verdict on its description.
pub struct Pending {
    child: Child,
    dir: PathBuf,
    pub description: Description,
}

impl Pending {
    fn verdict(&self, v: &str) -> std::io::Result<()> {
        let tmp = self.dir.join("verdict.tmp");
        std::fs::write(&tmp, v)?;
        std::fs::rename(&tmp, self.dir.join("verdict"))
    }

    /// Lake runs the command with the workspace it loaded: its exit code.
    pub fn lake_runs(mut self) -> i32 {
        let _ = self.verdict("lake");
        match self.child.wait() {
            Ok(s) => exit_code(s),
            Err(_) => 1,
        }
    }

    /// slean builds: Lake exits with [`NATIVE_CODE`]. `Err` carries any other exit code, Lake
    /// having done something else (it is then the result).
    pub fn native(mut self) -> Result<(), i32> {
        if self.verdict("native").is_err() {
            return Err(self.lake_runs());
        }
        match self.child.wait() {
            Ok(s) if s.code() == Some(NATIVE_CODE) => Ok(()),
            Ok(s) => Err(exit_code(s)),
            Err(_) => Err(1),
        }
    }

    /// Asks Lake to probe `libs` (each package's directory and the library's name; spec 031
    /// FR20): `<dir>/probe.txt` (a line each, the two separated by a tab), then the verdict `probe`;
    /// Lake answers in `<dir>/probes.json` and waits for the next verdict. `Err` when Lake exited instead (the verdict then has no
    /// effect: [`Pending::lake_runs`] gives its exit code).
    pub fn probe(
        &mut self,
        libs: &[(PathBuf, String)],
    ) -> Result<Vec<(PathBuf, LakeProbe)>, String> {
        let req: String = libs
            .iter()
            .map(|(dir, lib)| format!("{}\t{lib}\n", dir.display()))
            .collect();
        let tmp = self.dir.join("probe.txt.tmp");
        std::fs::write(&tmp, req)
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
            match self.child.try_wait() {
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
    use std::os::unix::process::ExitStatusExt;
    s.code().unwrap_or_else(|| 128 + s.signal().unwrap_or(0))
}

/// Whether `args` are a child's (the option is present): such a run goes to Lake unchanged.
pub fn is_child(args: &[String]) -> bool {
    args.iter()
        .any(|a| a == OPTION || a.starts_with(&format!("{OPTION}=")))
}

/// The child's command: this executable with the option first, then `args`, nothing else
/// changed (no environment variable is set, so nothing reaches the processes Lake starts).
pub fn child_command(exe: &Path, dir: &Path, args: &[String]) -> Command {
    let mut cmd = Command::new(exe);
    cmd.arg(format!("{OPTION}={}", dir.display())).args(args);
    cmd
}

/// Runs `lake <args>` as a child that offers its workspace, and waits until it described it or
/// finished.
pub fn offer(args: &[String]) -> Result<Offer, String> {
    let exe = std::env::current_exe().map_err(|e| format!("current executable: {e}"))?;
    offer_with(&as_lake(&exe), args)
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
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!("slean-lake-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut child = match child_command(exe, &dir, args).spawn() {
        Ok(c) => c,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&dir);
            return Err(format!("running {}: {e}", exe.display()));
        }
    };
    let json = dir.join("workspace.json");
    let mut wait = Duration::from_millis(1);
    loop {
        if json.is_file() {
            return match parse(&json) {
                Ok(description) => Ok(Offer::Described(Pending {
                    child,
                    dir,
                    description,
                })),
                // Lake decides: it runs the command.
                Err(_) => Ok(Offer::Ran(
                    Pending {
                        child,
                        dir,
                        description: Description {
                            root: PathBuf::new(),
                            configs: HashMap::new(),
                            header: None,
                        },
                    }
                    .lake_runs(),
                )),
            };
        }
        match child.try_wait() {
            Ok(Some(s)) => {
                let _ = std::fs::remove_dir_all(&dir);
                return Ok(Offer::Ran(exit_code(s)));
            }
            Ok(None) => {}
            Err(e) => return Err(format!("waiting for lake: {e}")),
        }
        std::thread::sleep(wait);
        wait = (wait * 2).min(Duration::from_millis(10));
    }
}

/// Reads Lake's `workspace.json`.
fn parse(json: &Path) -> Result<Description, String> {
    let text = std::fs::read_to_string(json).map_err(|e| e.to_string())?;
    parse_description(&text)
}

/// Reads a description as lean-patches/0071's `sleanDescribe` writes it (the child's
/// `workspace.json`, or a warm daemon's in-process load, spec 030 FR19): the directories
/// canonical.
pub fn parse_description(text: &str) -> Result<Description, String> {
    let v: serde_json::Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
    let canonical = |p: &str| std::fs::canonicalize(p).map_err(|e| format!("{p}: {e}"));
    let root = canonical(v["root"].as_str().ok_or("root")?)?;
    let mut configs = HashMap::new();
    for p in v["packages"].as_array().ok_or("packages")? {
        let dir = canonical(p["dir"].as_str().ok_or("dir")?)?;
        let toml = p["toml"].as_str().ok_or("toml")?.to_string();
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

    /// spec 031 FR20: Lake answers a probe request with each library's package directory and
    /// probe.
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
                "log": [{"level": "trace", "message": "npm run build"}]}]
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
        assert_eq!(cmd.get_envs().count(), 0);
        assert!(is_child(&argv));
        assert!(!is_child(&args));
        assert!(is_child(&["--slean-describe".to_string(), "/d".into()]));
    }
}
