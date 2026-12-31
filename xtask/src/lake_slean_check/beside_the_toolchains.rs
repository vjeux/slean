//! Step 181 (spec 035 FR10): a package's modules and its library lie in the toolchain's own `lib/lean`, as where Nix makes one tree of a toolchain and packages, and programs are linked
//! with the library by `-l`. (Found by a user of Nix: a program that imports Lean, too, wasn't linked.) Each has to print with slean what it prints with stock Lean.

use super::write;
use crate::util::symlink_any;
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};

/// The package: it needs more of Lean than what a program that doesn't import Lean has.
const DEP: &str = "\
import Lean.Data.Json
initialize counted : IO.Ref Nat ← IO.mkRef 7
def Dep.greet (s : String) : IO String := do
  counted.modify (· + 1)
  return s!\"{(Lean.toJson s).compress} {← counted.get}\"
";
const WITH_LEAN: &str = "\
import Lean
import Dep
def main : IO Unit := do IO.println s!\"{← Dep.greet \"a\"} {Lean.versionString.isEmpty}\"
";
const WITHOUT: &str = "\
import Dep
def main : IO Unit := do IO.println (← Dep.greet \"b\")
";

/// The programs: a name, its root module and how it's linked. `{lib}`: the one tree's `lib/lean`.
const PROGRAMS: &[(&str, &str, &[&str])] = &[
    // the archive, in a program that imports Lean and in one that doesn't
    ("archive", WITH_LEAN, &["-ldep"]),
    ("alone", WITHOUT, &["-ldep"]),
    // (no Mac's linker has this form)
    #[cfg(target_os = "linux")]
    ("file", WITH_LEAN, &["-l:libdep.a"]),
    ("shared", WITH_LEAN, &["-ldepshared", "-Wl,-rpath,{lib}"]),
];

/// A tree in `at` that has all of `toolchain` by links, whose `lib/lean` is a directory of its own. (Its programs are its own, too: stock Lake goes by where it is itself.)
fn tree_of(toolchain: &Path, at: &Path) -> Result<PathBuf, String> {
    let lean = at.join("lib/lean");
    for dir in [&lean, &at.join("bin")] {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let all = [
        ("", &["bin", "lib"][..]),
        ("bin", &[]),
        ("lib", &["lean"]),
        ("lib/lean", &[]),
    ];
    for (dir, but) in all {
        let from = toolchain.join(dir);
        let all = std::fs::read_dir(&from).map_err(|e| format!("{}: {e}", from.display()))?;
        let is_left = |e: &std::fs::DirEntry| but.iter().any(|b| *e.file_name() == **b);
        for file in all.flatten().filter(|e| !is_left(e)).map(|e| e.path()) {
            let to = at.join(dir).join(file.file_name().unwrap_or_default());
            let put = match (dir, file.read_link()) {
                ("bin", Ok(other)) => symlink_any(&other, &to),
                ("bin", Err(_)) => {
                    std::fs::hard_link(&file, &to).or_else(|_| std::fs::copy(&file, &to).map(drop))
                }
                _ => symlink_any(&file, &to),
            };
            put.map_err(|e| format!("{}: {e}", to.display()))?;
        }
    }
    Ok(lean)
}

/// Puts the package that's built in `dep` into `lean`: its modules, and its two libraries, each under a name that it alone has.
fn put_beside(dep: &Path, lean: &Path) -> Result<(), String> {
    let built = dep.join(".lake/build/lib");
    let suffix = std::env::consts::DLL_SUFFIX;
    let mut libraries = 0;
    for dir in [&built, &built.join("lean")] {
        let all = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for file in all.flatten().map(|e| e.path()).filter(|f| f.is_file()) {
            let name = file.file_name().unwrap_or_default().to_string_lossy();
            let to = match () {
                () if name.ends_with(".a") => "libdep.a".to_string(),
                () if name.ends_with(suffix) => format!("libdepshared{suffix}"),
                () => name.to_string(),
            };
            libraries += usize::from(to != name);
            std::fs::copy(&file, lean.join(to)).map_err(|e| format!("{name}: {e}"))?;
        }
    }
    match libraries {
        2 => Ok(()),
        n => Err(format!(
            "{n} libraries of the package's in {}",
            built.display()
        )),
    }
}

/// What each program says, or its build where that fails, that `lake` makes in `ws` with one tree of `toolchain` and the package.
fn said(ws: &Path, lake: &Path, toolchain: &Path) -> Result<Vec<String>, String> {
    let run = |program: &Path, args: &[&str], root: &Path, dir: &Path| {
        // (slean's puts all modules of a package in one file, unless it's told to write Lean's)
        let env = [("LEAN_SYSROOT", root), ("SLEAN_PACK", Path::new("0"))];
        let mut command = users_command(program);
        let ran = command.args(args).current_dir(dir).envs(env).output();
        let ran = ran.map_err(|e| format!("{}: {e}", program.display()))?;
        let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok::<_, String>((ran.status, said))
    };
    let (dep, app, tree) = (ws.join("dep"), ws.join("app"), ws.join("tree"));
    write(
        &dep.join("lakefile.toml"),
        "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(&dep.join("Dep.lean"), DEP)?;
    let facets = ["build", "Dep", "Dep:static", "Dep:shared"];
    let (status, says) = run(lake, &facets, toolchain, &dep)?;
    if !status.success() {
        return Err(format!("the package's build fails:\n{says}"));
    }
    let lean = tree_of(toolchain, &tree)?;
    put_beside(&dep, &lean)?;
    let mut lakefile = String::from("name = \"app\"\n");
    for (name, root, args) in PROGRAMS {
        let lib = lean.display().to_string();
        let args: Vec<String> = args.iter().map(|a| a.replace("{lib}", &lib)).collect();
        lakefile += &format!(
            "[[lean_exe]]\nname = \"{name}\"\nroot = \"Root_{name}\"\nmoreLinkArgs = {args:?}\n"
        );
        write(&app.join(format!("Root_{name}.lean")), root)?;
    }
    write(&app.join("lakefile.toml"), &lakefile)?;
    let mut all = Vec::new();
    let lake = tree.join("bin/lake");
    for (name, ..) in PROGRAMS {
        let (status, says) = run(&lake, &["build", name], &tree, &app)?;
        if !status.success() {
            all.push(format!("{name}: the build fails:\n{says}"));
            continue;
        }
        let program = app.join(".lake/build/bin").join(name);
        let (status, says) = run(&program, &[], &tree, &app)?;
        all.push(format!("{name}: {status}\n{says}"));
    }
    Ok(all)
}

/// How such programs differ from stock Lean's.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stocks = super::reference_lake()?;
    let stock = said(
        &scratch.join("stock"),
        &stocks,
        &crate::util::lean_sysroot()?,
    )?;
    let slean = said(&scratch.join("slean"), lake, Path::new(sysroot.1))?;
    let fails = |said: &&String| !said.contains(": exit status: 0\n");
    if let Some(fails) = stock.iter().find(fails) {
        return Err(format!("stock Lean: {fails}"));
    }
    let differ = stock.iter().zip(&slean).filter(|(a, b)| a != b);
    Ok(differ
        .map(|(a, b)| format!("{b}\nstock Lean:\n{a}"))
        .collect())
}
