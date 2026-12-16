//! The loader bridge (spec 031 FR14, FR26, FR35) against a stand-in for slean-lake-runner's loader,
//! registered in this process as slean's `lake` registers the real one inside Lean's `main`. A
//! described workspace is either built by slean (nothing more happens) or Lake runs the command on
//! the workspace it loaded, and that exit code is the result. A workspace the loader does not
//! describe is the loader's own run. A recorded description loads nothing unless the decision
//! needs Lake.

use slean_build::lake::offer::{InProcess, Offer, Pending, Session, offer, offer_cached_in};
use std::path::{Path, PathBuf};

/// The stand-in: `describe <root>` describes the workspace at `<root>` (its `lakefile.toml` as
/// the configuration) and, when Lake runs the command, exits with 7. `exit <code>` describes
/// nothing, as for a command line the loader does not run itself. Each load and each Lake run
/// appends `describe` or `lake` to `<root>/runs`.
struct Fake;

static FAKE: Fake = Fake;

struct Loaded {
    root: PathBuf,
}

fn log_run(root: &Path, what: &str) {
    use std::io::Write;
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(root.join("runs"))
        .unwrap();
    writeln!(f, "{what}").unwrap();
}

impl InProcess for Fake {
    fn describe(&self, args: &[String]) -> Result<(String, Box<dyn Session>), i32> {
        match args {
            [cmd, root] if cmd == "describe" => {
                let root = PathBuf::from(root);
                log_run(&root, "describe");
                let toml = std::fs::read_to_string(root.join("lakefile.toml")).unwrap();
                let text = serde_json::json!({
                    "root": root,
                    "packages": [{"dir": root, "configFile": root.join("lakefile.lean"), "toml": toml}],
                    "header": null,
                    "quiet": true,
                })
                .to_string();
                Ok((text, Box::new(Loaded { root })))
            }
            [cmd, code] if cmd == "exit" => Err(code.parse().unwrap()),
            _ => Err(2),
        }
    }
}

impl Session for Loaded {
    fn probes(&mut self, _request: &str, _build: bool) -> String {
        "[]".into()
    }

    fn lake_runs(self: Box<Self>) -> i32 {
        log_run(&self.root, "lake");
        7
    }
}

fn args(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

fn workspace(tag: &str) -> PathBuf {
    slean_build::lake::offer::set_in_process(&FAKE);
    let root = std::env::temp_dir().join(format!("slean-offer-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("lakefile.toml"),
        "name = \"offered\"\n\n[[lean_lib]]\nname = \"Foo\"\n",
    )
    .unwrap();
    std::fs::canonicalize(root).unwrap()
}

fn described(root: &Path) -> Pending {
    match offer(&args(&["describe", root.to_str().unwrap()])) {
        Offer::Described(p) => p,
        Offer::Ran(code) => panic!("not described (exit {code})"),
        Offer::InLean => panic!("the loader is registered"),
    }
}

/// The loads and Lake runs of the stand-in in `root`, in order.
fn runs(root: &Path) -> Vec<String> {
    std::fs::read_to_string(root.join("runs"))
        .unwrap_or_default()
        .lines()
        .map(str::to_string)
        .collect()
}

/// spec 031 FR14, FR35: the loader in this process describes the workspace, each package's
/// configuration by its directory; when slean builds, nothing else runs.
#[test]
fn described_workspaces_build_natively() {
    let root = workspace("native");
    let p = described(&root);
    assert_eq!(p.description.root, root);
    assert!(p.description.configs[&root].contains("name = \"offered\""));
    assert!(p.description.header.is_none());
    drop(p);
    assert_eq!(runs(&root), ["describe"]);
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR14, FR35: otherwise Lake runs the command on the workspace it loaded, with no
/// second load; its exit code is the result.
#[test]
fn lake_runs_what_slean_does_not_build() {
    let root = workspace("lake");
    assert_eq!(described(&root).lake_runs(), Some(7));
    assert_eq!(runs(&root), ["describe", "lake"]);
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR14, FR35: a workspace the loader does not describe: its run is the result.
#[test]
fn undescribed_workspaces_are_the_loaders_run() {
    let _ = workspace("exit");
    assert!(matches!(offer(&args(&["exit", "5"])), Offer::Ran(5)));
}

/// spec 031 FR26: a recorded description whose inputs are unchanged is the offer, with nothing
/// loaded: slean's build loads nothing, and Lake's run loads the workspace first (in this process,
/// never a plain `lake`, which would be the same native path again, offered the same record,
/// without end); a changed configuration file loads it again.
#[test]
fn recorded_descriptions_load_nothing() {
    let root = workspace("cached");
    std::fs::write(root.join("lakefile.lean"), "package offered").unwrap();
    std::fs::create_dir_all(root.join(".lake")).unwrap();
    std::fs::write(root.join(".lake/lakefile.olean"), "olean").unwrap();
    std::fs::write(root.join(".lake/lakefile.olean.trace"), "trace").unwrap();
    let sysroot = root.join("sysroot");
    std::fs::create_dir_all(sysroot.join("bin")).unwrap();
    std::fs::write(sysroot.join("bin/lean"), "lean").unwrap();
    let a = args(&["describe", root.to_str().unwrap()]);
    let records = root.join("records");
    let offer = || match offer_cached_in(&a, &root, &sysroot, Some(&records)) {
        Offer::Described(p) => p,
        Offer::Ran(code) => panic!("not described (exit {code})"),
        Offer::InLean => panic!("the loader is registered"),
    };
    drop(offer());
    assert_eq!(runs(&root), ["describe"]);
    let p = offer();
    assert!(p.description.configs[&root].contains("name = \"offered\""));
    drop(p);
    assert_eq!(runs(&root), ["describe"]);
    assert_eq!(offer().lake_runs(), Some(7));
    assert_eq!(runs(&root), ["describe", "describe", "lake"]);
    std::fs::write(root.join("lakefile.lean"), "package offered2").unwrap();
    drop(offer());
    assert_eq!(runs(&root), ["describe", "describe", "lake", "describe"]);
    let _ = std::fs::remove_dir_all(&root);
}
