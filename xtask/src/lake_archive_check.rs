//! `cargo xtask lake-archive-check` (spec 031 FR18, spec 003 FR14): a package whose build
//! directory came from a downloaded build archive contributes no library to its dependents'
//! `lean` runs, while the same package built from its sources does.

use crate::util;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  lake-archive-check [--toolchain DIR]
      spec 031 FR18: builds a workspace whose path dependency's library precompiles its modules,
      with slean's lake, three times: from sources (the dependency's shared library is a plugin
      of the root module's lean run), with the dependency's build directory marked as a
      downloaded archive's (no plugin nor dynlib: the interpreter runs the dependency's IR), and
      unmarked again (the plugin is back). Each run must exit 0 and print the root module's #eval.
      --toolchain defaults to target/slean-toolchain.";

const DEP_LAKEFILE: &str = "name = \"dep\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\nprecompileModules = true\n";

const ROOT_LAKEFILE: &str = "name = \"root\"\ndefaultTargets = [\"Root\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"Root\"\n";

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

/// `lake build` in `root` with the root module evaluating `depVal + k`: its output, and the
/// root module's setup file (its `plugins` and `dynlibs`).
fn build(lake: &Path, root: &Path, k: u32) -> Result<(String, String), String> {
    write(
        &root.join("Root.lean"),
        &format!("import Dep\n#eval depVal + {k}\n"),
    )?;
    let o = Command::new(lake)
        .arg("build")
        .current_dir(root)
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
    let setup = root.join(".lake/build/ir/Root.setup.json");
    let text = std::fs::read_to_string(&setup).map_err(|e| format!("{}: {e}", setup.display()))?;
    Ok((out, text))
}

fn check(lake: &Path, dir: &Path) -> Result<(), String> {
    let dep = dir.join("dep");
    let root = dir.join("root");
    write(&dep.join("lakefile.toml"), DEP_LAKEFILE)?;
    write(&dep.join("Dep.lean"), "def depVal : Nat := 41\n")?;
    write(&root.join("lakefile.toml"), ROOT_LAKEFILE)?;
    let lib = "libdep_Dep";
    // From sources: the dependency's precompiled library is loaded.
    let (_, setup) = build(lake, &root, 1)?;
    if !setup.contains(lib) {
        return Err(format!(
            "built from sources, the root module loads no {lib}:\n{setup}"
        ));
    }
    // Marked as a downloaded archive's: nothing of it is loaded.
    let marker = dep.join(".lake/build/.slean-archive");
    write(&marker, "https://example.invalid/dep.tgz\n")?;
    let (_, setup) = build(lake, &root, 2)?;
    if setup.contains(lib) || setup.contains(".so\"") || setup.contains(".dylib\"") {
        return Err(format!(
            "with the dependency's build directory from an archive, the root module still loads a library:\n{setup}"
        ));
    }
    // Unmarked again: loaded again (the control).
    std::fs::remove_file(&marker).map_err(|e| e.to_string())?;
    let (_, setup) = build(lake, &root, 3)?;
    if !setup.contains(lib) {
        return Err(format!(
            "unmarked again, the root module loads no {lib}:\n{setup}"
        ));
    }
    println!(
        "lake-archive-check: ok (the archive-marked package's precompiled library is neither a plugin nor a dynlib; built from sources, it is)"
    );
    Ok(())
}
