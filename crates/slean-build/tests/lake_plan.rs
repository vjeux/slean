//! What the native `lake build` must leave to Lean's Lake (spec 031): plans that slean-build does
//! not build as Lake would are refused at plan time, before anything is built or written.
//! Planning reads the workspace's configurations and module headers only, so no toolchain runs.

use slean_build::lake::build::{Plan, Toolchain};
use slean_build::lake::workspace::Workspace;
use std::path::{Path, PathBuf};

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn fresh(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("slean-plan-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    root
}

/// A toolchain that is never run (planning does not start `lean`).
fn toolchain() -> Toolchain {
    Toolchain {
        sysroot: PathBuf::from("/nonexistent"),
        lean: PathBuf::from("/nonexistent/bin/lean"),
        lake: PathBuf::from("/nonexistent/bin/lake"),
        version: "4.36.0".into(),
        githash: String::new(),
        target: String::new(),
    }
}

fn plan(dir: &Path, targets: &[&str]) -> Result<Plan, String> {
    let ws = Workspace::load(dir, Path::new("/nonexistent/bin/lake")).map_err(|e| e.0)?;
    let targets: Vec<String> = targets.iter().map(|t| t.to_string()).collect();
    Plan::new(ws, toolchain(), &targets)
}

/// spec 031 FR6: an import that several packages provide (tests/pkg/mod_clash) is refused: Lake
/// builds every provider and compares their disambiguation hashes, slean-build would build one.
#[test]
fn imports_provided_by_several_packages_go_to_lake() {
    let root = fresh("clash");
    for dep in ["depA", "depB"] {
        write(
            &root.join(dep).join("lakefile.toml"),
            "name = \"dep\"\n\n[[lean_lib]]\nname = \"Same\"\n",
        );
        write(&root.join(dep).join("Same.lean"), "def same := 1\n");
    }
    write(
        &root.join("lakefile.toml"),
        "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"depA\"\npath = \"depA\"\n\n[[require]]\nname = \"depB\"\npath = \"depB\"\n",
    );
    write(&root.join("Test/ImportSame.lean"), "import Same\n");
    let err = plan(&root, &["Test.ImportSame"]).err().expect("planned");
    assert!(err.contains("provided by several packages"), "{err}");
    // The same workspace with one provider plans.
    std::fs::remove_dir_all(root.join("depB")).unwrap();
    write(
        &root.join("lakefile.toml"),
        "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"depA\"\npath = \"depA\"\n",
    );
    assert!(plan(&root, &["Test.ImportSame"]).is_ok());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR7: a library target whose `defaultFacets` are not `leanArts`
/// (tests/pkg/user_plugin: shared libraries) is refused; with Lake's default it plans.
#[test]
fn libraries_with_other_default_facets_go_to_lake() {
    let root = fresh("facets");
    write(
        &root.join("lakefile.toml"),
        "name = \"user_plugin\"\ndefaultTargets = [\"UserPlugin\"]\n\n[[lean_lib]]\nname = \"UserPlugin\"\ndefaultFacets = [\"shared\"]\n",
    );
    write(&root.join("UserPlugin.lean"), "def x := 1\n");
    let err = plan(&root, &[]).err().expect("planned");
    assert!(err.contains("default facets shared"), "{err}");
    write(
        &root.join("lakefile.toml"),
        "name = \"user_plugin\"\ndefaultTargets = [\"UserPlugin\"]\n\n[[lean_lib]]\nname = \"UserPlugin\"\ndefaultFacets = [\"leanArts\"]\n",
    );
    assert!(plan(&root, &[]).is_ok());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR8: Lake's job count for a plan: each package's `extraDep`, two jobs per module, a
/// `default` job per library target and none for a module target (release lake: 8 jobs for a
/// 3-module library, 6 for a module target importing a path dependency's module).
#[test]
fn job_counts_are_lakes() {
    let root = fresh("jobs");
    write(
        &root.join("lakefile.toml"),
        "name = \"archtest\"\ndefaultTargets = [\"Foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\n",
    );
    write(&root.join("Foo.lean"), "import Foo.A\nimport Foo.B\n");
    write(&root.join("Foo/A.lean"), "def a := 1\n");
    write(&root.join("Foo/B.lean"), "def b := 2\n");
    assert_eq!(plan(&root, &[]).unwrap().lake_job_count(), 8);
    let _ = std::fs::remove_dir_all(&root);
    let root = fresh("jobs-mod");
    write(
        &root.join("dep/lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    );
    write(&root.join("dep/Dep.lean"), "def d := 1\n");
    write(
        &root.join("lakefile.toml"),
        "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\nglobs = \"Test.+\"\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n",
    );
    write(&root.join("Test/Consumer.lean"), "import Dep\n");
    assert_eq!(plan(&root, &["Test.Consumer"]).unwrap().lake_job_count(), 6);
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR13: under `--no-build`, an out-of-date module's job fails (Lake's
/// "target is out-of-date and needs to be rebuilt") and the run exits with `noBuildCode` 3; the
/// failures Lake lists are the jobs that logged an error, not the modules skipped after a
/// failed import (release lake lists `Foo.A` alone for a stale `Foo.A` imported by `Foo`).
#[test]
fn no_build_failures_are_lakes() {
    use slean_build::lake::build::BuildOptions;
    let root = fresh("nobuild");
    write(
        &root.join("lakefile.toml"),
        "name = \"nb\"\ndefaultTargets = [\"Foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\n",
    );
    write(&root.join("Foo.lean"), "import Foo.A\ndef b := a\n");
    write(&root.join("Foo/A.lean"), "def a := 1\n");
    let plan = plan(&root, &[]).unwrap();
    let opts = BuildOptions {
        old: false,
        jobs: 2,
        rehash: false,
        no_build: true,
        verbose: false,
        quiet: false,
        dry_run: false,
        silent: false,
        lake_output: true,
        lake_stderr: false,
        ansi: false,
        fail_lv: 3,
        out_lv: None,
        runner: None,
    };
    let report = plan.build(&opts);
    assert_eq!(report.failed.len(), 2);
    let logged: Vec<String> = report
        .logged_failures
        .iter()
        .map(|n| n.to_string())
        .collect();
    assert_eq!(logged, ["Foo.A"]);
    assert_eq!(slean_build::cli::lake_summary(&plan, &opts, &report), 3);
    assert_eq!(
        slean_build::cli::lake_failures(&report),
        "Some required targets logged failures:\n- Foo.A\n"
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR15: plans whose imports form a cycle go to Lake, which reports `module imports
/// itself` and the build cycle in the module's job (tests/lake/tests/badImport).
#[test]
fn import_cycles_go_to_lake() {
    let root = fresh("cycle");
    write(
        &root.join("lakefile.toml"),
        "name = \"cyc\"\n\n[[lean_lib]]\nname = \"Lib\"\n",
    );
    write(&root.join("Lib/S.lean"), "import Lib.S\n");
    write(&root.join("Lib/T.lean"), "import Lib.U\n");
    write(&root.join("Lib/U.lean"), "import Lib.T\n");
    write(&root.join("Lib/V.lean"), "def v := 1\n");
    for target in ["+Lib.S", "+Lib.T"] {
        let err = plan(&root, &[target]).err().expect("planned");
        assert!(err.contains("import cycle"), "{target}: {err}");
    }
    assert!(plan(&root, &["+Lib.V"]).is_ok());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR15: a dependency that prefers its cloud release (`preferReleaseBuild`) and has no
/// build directory goes to Lake, whose `extraDep` job fetches the release first
/// (tests/lake/tests/noRelease); once it has a build directory, nothing is fetched
/// (`Package.maybeFetchBuildCache`).
#[test]
fn release_builds_go_to_lake() {
    let root = fresh("release");
    write(
        &root.join("dep/lakefile.toml"),
        "name = \"dep\"\npreferReleaseBuild = true\n\n[[lean_lib]]\nname = \"Dep\"\n",
    );
    write(&root.join("dep/Dep.lean"), "def d := 1\n");
    write(
        &root.join("lakefile.toml"),
        "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n",
    );
    write(&root.join("Test.lean"), "import Dep\n");
    let err = plan(&root, &["Test"]).err().expect("planned");
    assert!(err.contains("preferReleaseBuild"), "{err}");
    // Built (or fetched) once: its build directory is there, and Lake fetches nothing.
    std::fs::create_dir_all(root.join("dep/.lake/build")).unwrap();
    assert!(plan(&root, &["Test"]).is_ok());
    // The root's own preference fetches nothing.
    write(
        &root.join("dep/lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    );
    write(
        &root.join("lakefile.toml"),
        "name = \"test\"\npreferReleaseBuild = true\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n",
    );
    assert!(plan(&root, &["Test"]).is_ok());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR15: a dependency required with scope `leanprover-community` (or `leanprover`) and no
/// build directory goes to Lake, whose `extraDep` job fetches its Reservoir build first
/// (`Package.maybeFetchBuildCache`; corpus: medovina/natural's aesop); once it has a build
/// directory, nothing is fetched.
#[test]
fn reservoir_builds_go_to_lake() {
    let root = fresh("reservoir");
    write(
        &root.join("dep/lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    );
    write(&root.join("dep/Dep.lean"), "def d := 1\n");
    write(
        &root.join("lakefile.toml"),
        "name = \"test\"\n\n[[lean_lib]]\nname = \"Test\"\n\n[[require]]\nname = \"dep\"\nscope = \"leanprover-community\"\npath = \"dep\"\n",
    );
    write(&root.join("Test.lean"), "import Dep\n");
    let err = plan(&root, &["Test"]).err().expect("planned");
    assert!(err.contains("Reservoir"), "{err}");
    std::fs::create_dir_all(root.join("dep/.lake/build")).unwrap();
    assert!(plan(&root, &["Test"]).is_ok());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR15: a library with `precompileLibrary` (its shared library for importers,
/// tests/lake/tests/precompileLink) and a module with an artifact archive (`.ltar`, which Lake
/// unpacks when the artifacts are missing, tests/lake/tests/ltar) go to Lake.
/// spec 015 FR21 (spec 031 DEC-6): a library Lake precompiles plans natively when its code is pure
/// Lean, and goes to Lake when one of its modules declares an extern symbol slean cannot call
/// (perf-jit's detector) or its package links native code; a module with an artifact archive goes
/// to Lake (spec 031 FR15).
#[test]
fn precompiled_libraries_and_archives_go_to_lake() {
    let root = fresh("precompile");
    let config = |extra: &str| {
        format!(
            "name = \"pre\"\n{extra}\n[[lean_lib]]\nname = \"Lib\"\nprecompileLibrary = true\n\n[[lean_lib]]\nname = \"Mods\"\nprecompileModules = true\n\n[[lean_lib]]\nname = \"Other\"\n"
        )
    };
    write(&root.join("lakefile.toml"), &config(""));
    write(&root.join("Lib.lean"), "def l := 1\n");
    write(&root.join("Mods.lean"), "def n := 2\n");
    write(&root.join("Other.lean"), "def o := 1\n");
    assert!(plan(&root, &["Lib"]).is_ok());
    assert!(plan(&root, &["Mods"]).is_ok());
    write(
        &root.join("Mods.lean"),
        "@[extern \"my_c_function\"] opaque f : Nat -> Nat\n",
    );
    let err = plan(&root, &["Mods"]).err().expect("planned");
    assert!(
        err.contains("precompileModules") && err.contains("my_c_function"),
        "{err}"
    );
    assert!(plan(&root, &["Lib"]).is_ok());
    write(
        &root.join("lakefile.toml"),
        &config("moreLinkArgs = [\"-lfoo\"]\n"),
    );
    let err = plan(&root, &["Lib"]).err().expect("planned");
    assert!(
        err.contains("precompileLibrary") && err.contains("moreLinkArgs"),
        "{err}"
    );
    write(&root.join("lakefile.toml"), &config(""));
    assert!(plan(&root, &["Other"]).is_ok());
    // An importer outside a precompiled library: Lake builds the library's shared library, so
    // every module of it, imported or not (spec 015 FR21).
    let globs = config("").replace(
        "name = \"Lib\"\n",
        "name = \"Lib\"\nglobs = [\"Lib\", \"Lib.+\"]\n",
    );
    write(&root.join("lakefile.toml"), &globs);
    write(&root.join("Lib/Extra.lean"), "def e := 3\n");
    write(&root.join("Other.lean"), "import Lib\ndef o := 1\n");
    let names =
        |p: &Plan| -> Vec<String> { p.modules.iter().map(|m| m.name.to_string()).collect() };
    let p = plan(&root, &["Other"]).expect("planned");
    assert!(
        names(&p).contains(&"Lib.Extra".to_string()),
        "{:?}",
        names(&p)
    );
    // Not for importers inside the library (Lake loads no shared library of its own there).
    write(&root.join("Lib.lean"), "def l := 1\n");
    let p = plan(&root, &["Lib.Extra"]).expect("planned");
    assert!(!names(&p).contains(&"Lib".to_string()), "{:?}", names(&p));
    write(&root.join("Other.lean"), "def o := 1\n");
    write(&root.join("lakefile.toml"), &config(""));
    write(&root.join(".lake/build/ir/Other.ltar"), "archive");
    let err = plan(&root, &["Other"]).err().expect("planned");
    assert!(err.contains(".ltar"), "{err}");
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR15: a library whose options set `compiler.postponeCompile` (its package's or its
/// own) goes to Lake, which runs `lean` without `-c` and then `leanir` in each module's `irArts`
/// job; set false, or not a Boolean, it plans natively. (A `lakefile.lean` setting it through
/// the describe protocol made slean's `lake build` fail with no message.)
#[test]
fn postponed_compilation_goes_to_lake() {
    let root = fresh("postpone");
    write(&root.join("M.lean"), "module\n\npublic def m := 1\n");
    let config =
        |pkg: &str, lib: &str| format!("name = \"pc\"\n{pkg}\n[[lean_lib]]\nname = \"M\"\n{lib}");
    let on = "leanOptions = {compiler.postponeCompile = true}\n";
    write(&root.join("lakefile.toml"), &config(on, ""));
    let err = plan(&root, &["M"]).err().expect("planned");
    assert!(err.contains("compiler.postponeCompile"), "{err}");
    write(&root.join("lakefile.toml"), &config("", on));
    let err = plan(&root, &["M"]).err().expect("planned");
    assert!(err.contains("compiler.postponeCompile"), "{err}");
    // The library's own option overrides its package's.
    let off = "leanOptions = {compiler.postponeCompile = false}\n";
    write(&root.join("lakefile.toml"), &config(on, off));
    assert!(plan(&root, &["M"]).is_ok());
    let text = "leanOptions = {compiler.postponeCompile = \"yes\"}\n";
    write(&root.join("lakefile.toml"), &config("", text));
    assert!(plan(&root, &["M"]).is_ok());
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR17: an executable target plans natively: its root module (with the executable as
/// its library), an object file job for the root and each of its transitive imports, in Lake's
/// link order (each import's transitive imports first, then the import), and the executable's
/// job; Lake counts no `default` job for it. What slean-build does not reproduce goes to Lake.
#[test]
fn executables_plan_as_lake_does() {
    let root = fresh("exe");
    let sysroot = root.join("toolchain");
    write(&sysroot.join("bin/clang"), "");
    let tc = Toolchain {
        sysroot: sysroot.clone(),
        ..toolchain()
    };
    let plan_with = |targets: &[&str]| {
        let ws = Workspace::load(&root, Path::new("/nonexistent/bin/lake")).map_err(|e| e.0)?;
        let targets: Vec<String> = targets.iter().map(|t| t.to_string()).collect();
        Plan::new(ws, tc.clone(), &targets)
    };
    write(
        &root.join("lakefile.toml"),
        "name = \"app\"\ndefaultTargets = [\"Foo\", \"main\"]\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\nsrcDir = \"app\"\nsupportInterpreter = true\n",
    );
    write(&root.join("Foo.lean"), "import Foo.A\nimport Foo.B\n");
    write(&root.join("Foo/A.lean"), "def a := 1\n");
    write(&root.join("Foo/B.lean"), "import Foo.A\ndef b := 2\n");
    write(
        &root.join("app/Main.lean"),
        "import Foo.B\nimport Foo.A\ndef main : IO Unit := pure ()\n",
    );
    let p = plan_with(&["main"]).unwrap();
    assert_eq!(p.exes.len(), 1);
    let names = |ms: &[usize]| -> Vec<String> {
        ms.iter().map(|&m| p.modules[m].name.to_string()).collect()
    };
    assert_eq!(names(&p.exes[0].objs), ["Main", "Foo.A", "Foo.B"]);
    assert_eq!(names(&p.cos), ["Main", "Foo.A", "Foo.B"]);
    assert!(p.exes[0].support_interpreter);
    assert_eq!(p.exes[0].file, root.join(".lake/build/bin/main"));
    let main = &p.modules[p.exes[0].objs[0]];
    assert_eq!(main.lean_file, root.join("app/Main.lean"));
    // One package `extraDep`, two jobs per module, one per object file, the executable.
    assert_eq!(p.lake_job_count(), 1 + 2 * 3 + 3 + 1);
    // The default targets: the library adds its module and its `default` job.
    assert_eq!(
        plan_with(&[]).unwrap().lake_job_count(),
        1 + 2 * 4 + 3 + 1 + 1
    );
    // A default target whose name Lean escapes (`«my-app»`).
    write(
        &root.join("lakefile.toml"),
        "name = \"app\"\ndefaultTargets = [\"my-app\"]\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"my-app\"\nroot = \"Main\"\nsrcDir = \"app\"\n",
    );
    let p = plan_with(&[]).unwrap();
    assert_eq!(p.exes[0].file, root.join(".lake/build/bin/my-app"));
    assert!(!p.exes[0].support_interpreter);
    // An executable that needs other targets goes to Lake.
    write(
        &root.join("lakefile.toml"),
        "name = \"app\"\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\nsrcDir = \"app\"\nneeds = [\"Foo\"]\n\n[[lean_exe]]\nname = \"foo\"\nroot = \"Foo.B\"\n",
    );
    let err = plan_with(&["main"]).err().expect("planned");
    assert!(err.contains("needs or extraDepTargets"), "{err}");
    // A root that a library also builds plans alone (REPL's `repl` is `REPL.Main`), not with
    // that library: Lake would build it with whichever library it fetched it through first.
    assert!(plan_with(&["foo"]).is_ok());
    let err = plan_with(&["Foo", "foo"]).err().expect("planned");
    assert!(
        err.contains("a library's target or an import also builds"),
        "{err}"
    );
    // Without the toolchain's C compiler, executables go to Lake.
    std::fs::remove_file(sysroot.join("bin/clang")).unwrap();
    write(
        &root.join("lakefile.toml"),
        "name = \"app\"\n\n[[lean_lib]]\nname = \"Foo\"\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\nsrcDir = \"app\"\n",
    );
    let err = plan_with(&["main"]).err().expect("planned");
    assert!(err.contains("C compiler"), "{err}");
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR25: a described package's library takes its default facets from the description
/// (full names; the TOML's `defaultFacets`, where Lake's `encodeFacets` wrote an unqualified facet
/// as `[anonymous]`, is left out), and keeps the declarations its TOML cannot express.
#[test]
fn described_facets_replace_the_tomls() {
    use slean_build::lake::config::DescribedTarget;
    use slean_build::lake::workspace::described_config;
    use std::collections::HashMap;
    let toml = "name = \"beam\"\n\n[[lean_lib]]\nname = \"Beam\"\ndefaultFacets = [\"[anonymous]\"]\n\n[[lean_lib]]\nname = \"Other\"\n";
    assert!(
        described_config(toml, None, None).is_err(),
        "the TOML alone does not decode"
    );
    let facets: HashMap<String, Vec<String>> = [
        ("Beam".to_string(), vec!["lean_lib.leanArts".to_string()]),
        (
            "Other".to_string(),
            vec!["lean_lib.static".to_string(), "shared".to_string()],
        ),
    ]
    .into_iter()
    .collect();
    let targets = vec![DescribedTarget {
        name: "ffi".into(),
        kind: "extern_lib".into(),
        libs: vec![],
    }];
    let cfg = described_config(toml, Some(&facets), Some(&targets)).unwrap();
    let names = |i: usize| -> Vec<String> {
        cfg.lean_libs[i]
            .default_facets
            .as_ref()
            .unwrap()
            .iter()
            .map(|n| n.to_string())
            .collect()
    };
    assert_eq!(names(0), ["leanArts"]);
    assert_eq!(names(1)[0], "static");
    assert_ne!(
        names(1)[1],
        "shared",
        "an unqualified name is not Lake's `lean_lib.shared`"
    );
    assert_eq!(cfg.described_targets, targets);
}

/// spec 031 FR25: a package's `extern_lib` (described by Lake) sends a build to Lake only when the
/// build needs its native code: a precompiled library of the package, or an executable linking a
/// module of it; its other libraries plan natively.
#[test]
fn described_extern_libs_go_to_lake_when_needed() {
    use slean_build::lake::config::DescribedTarget;
    let root = fresh("externlib");
    let sysroot = root.join("toolchain");
    write(&sysroot.join("bin/clang"), "");
    let tc = Toolchain {
        sysroot: sysroot.clone(),
        ..toolchain()
    };
    write(
        &root.join("lakefile.toml"),
        "name = \"ext\"\n\n[[lean_lib]]\nname = \"Lib\"\n\n[[lean_lib]]\nname = \"Pre\"\nprecompileModules = true\n\n[[lean_exe]]\nname = \"main\"\nroot = \"Main\"\n",
    );
    write(&root.join("Lib.lean"), "def l := 1\n");
    write(&root.join("Pre.lean"), "def p := 1\n");
    write(
        &root.join("Main.lean"),
        "import Lib\ndef main : IO Unit := pure ()\n",
    );
    let plan_with = |targets: &[&str], externs: bool| {
        let mut ws = Workspace::load(&root, Path::new("/nonexistent/bin/lake")).map_err(|e| e.0)?;
        if externs {
            ws.packages[0].config.described_targets = vec![DescribedTarget {
                name: "ffi".into(),
                kind: "extern_lib".into(),
                libs: vec![],
            }];
        }
        let targets: Vec<String> = targets.iter().map(|t| t.to_string()).collect();
        Plan::new(ws, tc.clone(), &targets)
    };
    for t in ["Lib", "Pre", "main"] {
        assert!(plan_with(&[t], false).is_ok(), "{t} without an extern_lib");
    }
    assert!(plan_with(&["Lib"], true).is_ok());
    for t in ["Pre", "main"] {
        let err = match plan_with(&[t], true) {
            Ok(p) => panic!("{t} planned: {} modules", p.modules.len()),
            Err(e) => e,
        };
        assert!(err.contains("extern_lib ffi"), "{t}: {err}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// spec 031 FR28: a library target whose default facets include `static` plans its static
/// archive as Lake's `LeanLib.recBuildStatic`: the object file of each of its modules (imports
/// within the library first), archived into `lib<libName>.a` in the package's `nativeLibDir`
/// (`libName` from Lean's module initialization stem, or the configuration's), one job more than
/// the modules', object files' and `default` jobs (stock Lake: 9 for a 2-module library).
#[test]
fn static_libraries_plan_as_lake_does() {
    let root = fresh("static");
    let sysroot = root.join("toolchain");
    write(&sysroot.join("bin/clang"), "");
    let tc = Toolchain {
        sysroot: sysroot.clone(),
        ..toolchain()
    };
    let config = |extra: &str| {
        format!(
            "name = \"st\"\ndefaultTargets = [\"Foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\ndefaultFacets = [\"static\"]\n{extra}"
        )
    };
    write(&root.join("lakefile.toml"), &config(""));
    write(&root.join("Foo.lean"), "import Foo.A\ndef b := a + 1\n");
    write(&root.join("Foo/A.lean"), "def a := 1\n");
    let plan_with = || {
        let ws = Workspace::load(&root, Path::new("/nonexistent/bin/lake")).map_err(|e| e.0)?;
        Plan::new(ws, tc.clone(), &[])
    };
    let p = plan_with().unwrap();
    assert_eq!(p.statics.len(), 1);
    let names = |ms: &[usize]| -> Vec<String> {
        ms.iter().map(|&m| p.modules[m].name.to_string()).collect()
    };
    assert_eq!(names(&p.statics[0].objs), ["Foo.A", "Foo"]);
    assert_eq!(names(&p.cos), ["Foo.A", "Foo"]);
    let root_c = std::fs::canonicalize(&root).unwrap();
    assert_eq!(
        p.statics[0].file,
        root_c.join(".lake/build/lib/libst_Foo.a")
    );
    assert_eq!(p.lake_job_count(), 9);
    write(&root.join("lakefile.toml"), &config("libName = \"foo\"\n"));
    let p = plan_with().unwrap();
    assert_eq!(p.statics[0].file, root_c.join(".lake/build/lib/libfoo.a"));
    // `leanArts` with it: the same plan; `shared`: Lake's.
    write(
        &root.join("lakefile.toml"),
        &config("").replace("[\"static\"]", "[\"leanArts\", \"static\"]"),
    );
    assert_eq!(plan_with().unwrap().statics.len(), 1);
    write(
        &root.join("lakefile.toml"),
        &config("").replace("[\"static\"]", "[\"static\", \"shared\"]"),
    );
    let err = plan_with().err().expect("planned");
    assert!(err.contains("default facets"), "{err}");
    let _ = std::fs::remove_dir_all(&root);
}
