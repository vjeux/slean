//! Lake compatibility: on a small workspace (a module-system library with public, meta and
//! `import all` imports, a non-module file and a path dependency), `lake build` and
//! `slean build` must each accept the other's builds as up to date, and a proof-only edit must
//! stop at the public `.olean`.
//!
//! Needs the reference Lean v4.36.0 toolchain: `LEAN_SYSROOT`, or `lean` and `lake` on `PATH`.

use slean_build::lake::build::{BuildOptions, LeanRunner, Plan, Toolchain};
use slean_build::lake::workspace::Workspace;
use std::path::{Path, PathBuf};
use std::process::Command;

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn fixture(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("slean-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let bar = root.join("bar");
    write(
        &bar.join("lakefile.toml"),
        "name = \"bar\"\nversion = \"0.2.0\"\n\n[[lean_lib]]\nname = \"Bar\"\n",
    );
    write(&bar.join("Bar.lean"), "module\n\npublic def x := 1\n");
    let ws = root.join("foo");
    write(
        &ws.join("lakefile.toml"),
        "name = \"foo\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Foo\"]\n\n[leanOptions]\nautoImplicit = false\n\n[[require]]\nname = \"bar\"\npath = \"../bar\"\n\n[[lean_lib]]\nname = \"Foo\"\nglobs = [\"Foo.*\"]\n",
    );
    write(
        &ws.join("Foo.lean"),
        "module\n\npublic import Foo.Basic\npublic import Bar\n",
    );
    write(
        &ws.join("Foo/Basic.lean"),
        "module\n\npublic def hello := \"world\"\ntheorem t : 1 + 1 = 2 := rfl\n",
    );
    write(
        &ws.join("Foo/Legacy.lean"),
        "import Foo.Basic\n\ndef legacy := hello\n",
    );
    write(
        &ws.join("Foo/Meta.lean"),
        "module\n\nmeta import Foo.Basic\nimport all Foo.Basic\n\ndef y := 2\n",
    );
    ws
}

fn toolchain(dir: &Path) -> Toolchain {
    Toolchain::detect(dir).expect(
        "these tests need the reference Lean v4.36.0 toolchain: set LEAN_SYSROOT or put `lean` on PATH",
    )
}

fn lake(tc: &Toolchain, dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(&tc.lake)
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run lake");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), text)
}

fn slean(tc: &Toolchain, dir: &Path, dry_run: bool) -> (usize, usize, Vec<String>) {
    slean_with(tc, dir, dry_run, None)
}

fn slean_with(
    tc: &Toolchain,
    dir: &Path,
    dry_run: bool,
    runner: Option<std::sync::Arc<dyn LeanRunner>>,
) -> (usize, usize, Vec<String>) {
    let ws = Workspace::load(dir, &tc.lake).unwrap();
    let mut plan = Plan::new(ws, tc.clone(), &[]).unwrap();
    // Lake's own `.olean` files, which stock Lake reads (spec 038 FR2: native mode is the default).
    plan.native_slean = false;
    let r = plan.build(&BuildOptions {
        old: false,
        jobs: 4,
        rehash: false,
        no_build: false,
        verbose: false,
        quiet: false,
        dry_run,
        silent: false,
        lake_output: false,
        lake_stderr: false,
        ansi: false,
        fail_lv: 3,
        out_lv: None,
        runner,
    });
    (
        r.up_to_date,
        r.built,
        r.failed.iter().map(|n| n.to_string()).collect(),
    )
}

/// spec 031 FR3: Lake and slean accept each other's builds as up to date.
#[test]
fn lake_and_slean_agree() {
    let ws = fixture("lake-compat");
    let tc = toolchain(&ws);

    // Lake builds; slean computes the same depHash for every module.
    let (ok, out) = lake(&tc, &ws, &["build"]);
    assert!(ok, "lake build failed:\n{out}");
    assert_eq!(slean(&tc, &ws, true), (5, 0, vec![]));

    // A public edit: slean rebuilds the module and everything importing it; Lake agrees.
    write(
        &ws.join("Foo/Basic.lean"),
        "module\n\npublic def hello := \"world\"\npublic def two := 2\ntheorem t : 1 + 1 = 2 := rfl\n",
    );
    assert_eq!(slean(&tc, &ws, false), (1, 4, vec![]));
    let (ok, out) = lake(&tc, &ws, &["build", "--no-build"]);
    assert!(ok, "lake considers slean's build out of date:\n{out}");

    // A proof-only edit: the public `.olean` is unchanged, so `Foo` (a public importer) is not
    // rebuilt, while `Foo.Meta` (`import all`) and `Foo.Legacy` (non-module) are.
    write(
        &ws.join("Foo/Basic.lean"),
        "module\n\npublic def hello := \"world\"\npublic def two := 2\ntheorem t : 1 + 1 = 2 := by decide\n",
    );
    assert_eq!(slean(&tc, &ws, false), (2, 3, vec![]));
    let (ok, out) = lake(&tc, &ws, &["build", "--no-build"]);
    assert!(ok, "lake considers slean's build out of date:\n{out}");

    // And the other way: Lake builds an edit, slean has nothing to do.
    write(
        &ws.join("Foo/Basic.lean"),
        "module\n\npublic def hello := \"world!\"\npublic def two := 2\ntheorem t : 1 + 1 = 2 := by decide\n",
    );
    let (ok, out) = lake(&tc, &ws, &["build"]);
    assert!(ok, "lake build failed:\n{out}");
    assert_eq!(slean(&tc, &ws, false), (5, 0, vec![]));

    let _ = std::fs::remove_dir_all(ws.parent().unwrap());
}

/// `slean setup-file` returns what `lake setup-file` returns, for modules of each kind, a header
/// given on stdin, and the lakefile itself. spec 031 FR1.
#[test]
fn setup_file_matches_lake() {
    let ws = fixture("setup-file");
    let root = ws.parent().unwrap().to_path_buf();
    let tc = toolchain(&ws);
    let (ok, out) = lake(&tc, &ws, &["build"]);
    assert!(ok, "lake build failed:\n{out}");
    let lake_setup = |args: &[&str], stdin: Option<&str>| -> serde_json::Value {
        use std::io::Write;
        let mut child = Command::new(&tc.lake)
            .args(args)
            .current_dir(&ws)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(stdin.unwrap_or("").as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "lake {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).unwrap()
    };
    for file in [
        "Foo.lean",
        "Foo/Basic.lean",
        "Foo/Legacy.lean",
        "Foo/Meta.lean",
        "lakefile.toml",
    ] {
        let ours = slean_build::cli::setup_file_in(&ws, Path::new(file), None, false).unwrap();
        assert_eq!(ours, lake_setup(&["setup-file", file], None), "{file}");
    }
    let header = r#"{"imports":[{"module":"Foo.Basic","importAll":false,"isExported":true,"isMeta":false},{"module":"Init","importAll":false,"isExported":true,"isMeta":false}],"isModule":true}"#;
    let ours = slean_build::cli::setup_file_in(
        &ws,
        Path::new("Foo/Meta.lean"),
        slean_build::cli::parse_header_json(header),
        false,
    )
    .unwrap();
    assert_eq!(
        ours,
        lake_setup(&["setup-file", "Foo/Meta.lean", "-"], Some(header))
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// A runner that records each `lean` run it is handed and runs it as a fresh process, or declines.
#[derive(Debug)]
struct Recorder {
    decline: bool,
    runs: std::sync::Mutex<Vec<(Vec<String>, Vec<(String, String)>)>>,
}

impl LeanRunner for Recorder {
    fn run(
        &self,
        lean: &Path,
        args: &[String],
        env: &[(String, String)],
    ) -> Option<std::io::Result<std::process::Output>> {
        self.runs
            .lock()
            .unwrap()
            .push((args.to_vec(), env.to_vec()));
        if self.decline {
            return None;
        }
        Some(
            Command::new(lean)
                .args(args)
                .envs(env.iter().map(|(k, v)| (k, v)))
                .output(),
        )
    }
}

/// spec 030 FR20: every module `lean` a build runs goes through the runner, with Lake's arguments
/// and `LEAN_PATH`; when the runner declines, the build starts `lean` itself, with the same result.
#[test]
fn builds_run_lean_through_their_runner() {
    let ws = fixture("runner");
    let tc = toolchain(&ws);
    for decline in [false, true] {
        let _ = std::fs::remove_dir_all(ws.join(".lake"));
        let _ = std::fs::remove_dir_all(ws.parent().unwrap().join("bar/.lake"));
        let rec = std::sync::Arc::new(Recorder {
            decline,
            runs: Default::default(),
        });
        let runner: std::sync::Arc<dyn LeanRunner> = rec.clone();
        assert_eq!(slean_with(&tc, &ws, false, Some(runner)), (0, 5, vec![]));
        let runs = rec.runs.lock().unwrap();
        assert_eq!(runs.len(), 5, "decline: {decline}");
        for (args, env) in runs.iter() {
            assert!(args.iter().any(|a| a.ends_with(".lean")), "{args:?}");
            assert!(
                args.windows(2)
                    .any(|w| w[0] == "-o" && w[1].ends_with(".olean"))
            );
            assert!(args.contains(&"--setup".to_string()) && args.contains(&"--json".to_string()));
            assert!(env.iter().any(|(k, _)| k == "LEAN_PATH"), "{env:?}");
        }
        assert_eq!(slean(&tc, &ws, true), (5, 0, vec![]), "decline: {decline}");
    }
    let _ = std::fs::remove_dir_all(ws.parent().unwrap());
}
