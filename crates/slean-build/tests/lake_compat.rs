//! Lake compatibility: on a small workspace (a module-system library with public, meta and
//! `import all` imports, a non-module file and a path dependency), `lake build` and
//! `slean build` must each accept the other's builds as up to date, and a proof-only edit must
//! stop at the public `.olean`.
//!
//! Needs the reference Lean v4.36.0 toolchain: `LEAN_SYSROOT`, or `lean` and `lake` on `PATH`.

use slean_build::lake::build::{BuildOptions, Plan, Toolchain};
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
    let ws = Workspace::load(dir, &tc.lake).unwrap();
    let plan = Plan::new(ws, tc.clone(), &[]).unwrap();
    let r = plan.build(&BuildOptions {
        jobs: 4,
        rehash: false,
        no_build: false,
        verbose: false,
        quiet: false,
        dry_run,
        lake_output: false,
        lake_stderr: false,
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
