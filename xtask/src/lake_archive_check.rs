//! `cargo xtask lake-archive-check` (spec 031 FR18, spec 003 FR14): a package whose build
//! directory came from a downloaded build archive contributes no library to its dependents'
//! `lean` runs, while the same package built from its sources does.

use crate::util;
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  lake-archive-check [--toolchain DIR]
      spec 031 FR18: builds a workspace whose path dependency's library precompiles its modules
      (one importing another), imported by a root library that precompiles its modules too: with
      stock Lake from sources (the dependency's shared library and the root's `Root.A`
      library are plugins of the root module's lean run); then, with the dependency's build
      directory as an unpacked downloaded archive leaves it (its native binaries removed as slean
      removes them, the marker written), with slean's lake: no library of it is loaded, nor
      `Root.A`'s, linked with it, the interpreter runs their IR, and both of the
      dependency's modules replay, the one that loads the other's library, too, until an edit
      of that one, after which both are built; and unmarked again, with stock Lake (the plugins are back).
      Each run must exit 0 and print the root module's #eval. --toolchain defaults to
      target/slean-toolchain.";

const DEP_LAKEFILE: &str = "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\nprecompileModules = true\n";

/// The root library precompiles its modules too, so `Root.A`'s library is linked with the
/// dependency's (Duper's precompiled modules over lean-auto's release).
const ROOT_LAKEFILE: &str = "name = \"root\"\ndefaultTargets = [\"Root\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"Root\"\nprecompileModules = true\n";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut toolchain = util::repo_root().join("target/slean-toolchain");
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--toolchain" => {
                toolchain = PathBuf::from(args.next().ok_or("--toolchain needs a directory")?)
            }
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    let lake = toolchain.join("bin/lake");
    if !lake.exists() {
        return Err(format!(
            "{}: no slean toolchain (cargo xtask slean)",
            lake.display()
        ));
    }
    let dir = std::env::temp_dir().join(format!("slean-lake-archive-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let r = check(&lake, &dir);
    if r.is_ok() {
        let _ = std::fs::remove_dir_all(&dir);
    }
    r
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// `lake build` in `root` with the root module evaluating `depVal + k`, by stock Lake (`stock`,
/// stock Lean's own toolchain) or slean's lake: its output, and the root module's setup (its
/// `plugins` and `dynlibs`), as the same `lake` says it then. (slean's leaves it in no file: spec 017 FR102.)
fn build(lake: &Path, root: &Path, k: u32, stock: bool) -> Result<(String, String), String> {
    write(
        &root.join("Root.lean"),
        &format!("import Root.A\n#eval rootVal + {k}\n"),
    )?;
    let stock_lake;
    let exe = if stock {
        stock_lake = crate::util::lean_sysroot()?.join("bin/lake");
        stock_lake.as_path()
    } else {
        lake
    };
    let mut cmd = users_command(exe);
    cmd.args(["build", "-v"])
        .current_dir(root)
        .env("SLEAN_CDN", "0");
    let o = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let out = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    if !o.status.success() {
        return Err(format!("lake build (depVal + {k}) failed:\n{out}"));
    }
    let expected = format!("{}", 41 + k);
    if !out.lines().any(|l| l.ends_with(&format!(": {expected}"))) {
        return Err(format!(
            "lake build (depVal + {k}) did not print {expected}:\n{out}"
        ));
    }
    let mut asked = users_command(exe);
    asked.args(["query", "--json", "+Root:setup"]);
    let asked = asked.current_dir(root).env("SLEAN_CDN", "0").output();
    let asked = asked.map_err(|e| format!("{}: {e}", exe.display()))?;
    let text = String::from_utf8_lossy(&asked.stdout).into_owned();
    match text.contains("\"Root\"") {
        true => Ok((out, text)),
        false => Err(format!("lake query says no setup of Root:\n{text}")),
    }
}

/// Removes the native binaries under `dir` as slean-lake removes them from an unpacked archive
/// (spec 031 FR18: shared and static libraries and objects; the `.hash`, `.trace` and `.rsp` text
/// files beside them stay).
fn strip_native(dir: &Path) -> Result<usize, String> {
    let mut removed = 0;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let e = e.map_err(|e| e.to_string())?;
            let name = e.file_name().to_string_lossy().into_owned();
            let path = e.path();
            if path.is_dir() {
                stack.push(path);
            } else if !(name.ends_with(".hash")
                || name.ends_with(".trace")
                || name.ends_with(".rsp"))
                && ([".so", ".a", ".o", ".dylib", ".dll", ".lib"]
                    .iter()
                    .any(|x| name.ends_with(x))
                    || name.contains(".so."))
            {
                std::fs::remove_file(&path).map_err(|e| e.to_string())?;
                removed += 1;
            }
        }
    }
    Ok(removed)
}

fn check(lake: &Path, dir: &Path) -> Result<(), String> {
    let dep = dir.join("dep");
    let root = dir.join("root");
    write(&dep.join("lakefile.toml"), DEP_LAKEFILE)?;
    write(&dep.join("Dep/A.lean"), "def a : Nat := 40\n")?;
    write(
        &dep.join("Dep.lean"),
        "import Dep.A\ndef depVal : Nat := a + 1\n",
    )?;
    write(&root.join("lakefile.toml"), ROOT_LAKEFILE)?;
    write(
        &root.join("Root/A.lean"),
        "import Dep\ndef rootVal : Nat := depVal\n",
    )?;
    let lib = "libdep_Dep";
    let root_a = "root_Root_A";
    // From sources, by stock Lake: the dependency's precompiled library is loaded.
    let (_, setup) = build(lake, &root, 1, true)?;
    if !setup.contains(lib) || !setup.contains(root_a) {
        return Err(format!(
            "built from sources, the root module loads no {lib} or no {root_a}:\n{setup}"
        ));
    }
    // As an unpacked downloaded archive leaves it: nothing of it is loaded.
    let marker = dep.join(".lake/build/.slean-archive");
    let removed = strip_native(&dep.join(".lake/build"))?;
    if removed == 0 {
        return Err("the dependency's build left no native binary to remove".into());
    }
    write(&marker, "https://example.invalid/dep.tgz\n")?;
    // Both modules stay the archive's, `Dep`, which loads the code of `Dep.A`, too: Lake would record the same library of what's there.
    let (out, setup) = build(lake, &root, 3, false)?;
    if setup.contains(lib) || setup.contains(".so\"") || setup.contains(".dylib\"") {
        return Err(format!(
            "natively, with the dependency's build directory from an archive, the root module loads a library:\n{setup}"
        ));
    }
    let built = |out: &str| {
        let lines = out.lines().filter(|l| l.contains("Built Dep"));
        let modules =
            lines.filter_map(|l| Some(l.split("Built ").nth(1)?.split(' ').next()?.to_string()));
        modules.collect::<Vec<_>>()
    };
    if !built(&out).is_empty() {
        return Err(format!(
            "natively, with the dependency's build directory from an archive, {:?} is built again:\n{out}",
            built(&out)
        ));
    }
    // An edit of the function that `Dep` loads: that one is built again as well, and no more often than once; and once more when it's undone.
    let a = dep.join("Dep/A.lean");
    let was = std::fs::read_to_string(&a).map_err(|e| format!("{}: {e}", a.display()))?;
    for (text, k) in [(was.replace("40", "20 + 20"), 5), (was, 7)] {
        write(&a, &text)?;
        for (times, what) in [
            (["Dep", "Dep.A"].as_slice(), "after an edit"),
            (&[], "a second time"),
        ] {
            let (out, _) = build(lake, &root, k + u32::from(times.is_empty()), false)?;
            let mut its = built(&out);
            its.sort();
            if its != times {
                return Err(format!(
                    "natively, {what}, {its:?} is built, not {times:?}:\n{out}"
                ));
            }
        }
    }
    // Unmarked again, by stock Lake: loaded again (the control).
    std::fs::remove_file(&marker).map_err(|e| e.to_string())?;
    let (_, setup) = build(lake, &root, 4, true)?;
    if !setup.contains(lib) || !setup.contains(root_a) {
        return Err(format!(
            "unmarked again, the root module loads no {lib} or no {root_a}:\n{setup}"
        ));
    }
    println!(
        "lake-archive-check: ok (the archive-marked package's precompiled library is neither a plugin nor a dynlib, and its modules are taken as they are until one is edited; built from sources, it is)"
    );
    Ok(())
}
