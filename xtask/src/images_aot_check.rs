//! `cargo xtask images-aot-check` (spec 011 FR4): an import whose modules have an ahead-of-time
//! library hits its image on the next run, and the hit runs those modules' native initializers.

use crate::util;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  images-aot-check [--toolchain DIR]
      spec 011 FR4: builds a small Lake project with `slean build --aot` (a module with an
      environment extension, syntax, macro_rules and an elaborator), then elaborates a file
      importing it three times (SLEAN_OFF unset, SLEAN_IMAGES=always). The first run must miss
      and save an image, the next two must hit it, every run must load the ahead-of-time library,
      exit 0 and print the same output. --toolchain defaults to target/slean-toolchain.";

const LAKEFILE: &str =
    "name = \"aotcheck\"\ndefaultTargets = [\"Foo\"]\n\n[[lean_lib]]\nname = \"Foo\"\n";

const FOO: &str = "import Foo.A\ndef fooMain : Nat := Foo.A.f 10\n";

/// A module whose initializers and environment hold native code: an environment extension,
/// syntax with a macro, and an elaborator.
const FOO_A: &str = "import Lean
open Lean
namespace Foo.A
def f (n : Nat) : Nat := n * 2 + 1
def g : List Nat := (List.range 100).map f
def addEntry (s : Array Name) (n : Name) : Array Name := s.push n
initialize myExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addEntry
    addImportedFn := fun as => as.foldl (fun acc a => acc ++ a) #[]
  }
end Foo.A
syntax \"foo!\" : term
macro_rules | `(foo!) => `(42)
elab \"#fooelab\" : command => Lean.logInfo \"fooelab\"
";

const TEST: &str = "import Foo
#eval fooMain
#eval Foo.A.g.length
#eval foo!
#fooelab
";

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
    let lean = toolchain.join("bin/lean");
    if !lean.exists() {
        return Err(format!(
            "{}: no slean toolchain (cargo xtask slean)",
            lean.display()
        ));
    }
    let dir = std::env::temp_dir().join(format!("slean-images-aot-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let r = check(&toolchain, &dir);
    if r.is_ok() {
        let _ = std::fs::remove_dir_all(&dir);
    }
    r
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

fn check(toolchain: &Path, dir: &Path) -> Result<(), String> {
    let project = dir.join("project");
    write(&project.join("lakefile.toml"), LAKEFILE)?;
    write(
        &project.join("lean-toolchain"),
        &format!("{}\n", slean_base::lean_release::TOOLCHAIN),
    )?;
    write(&project.join("Foo.lean"), FOO)?;
    write(&project.join("Foo/A.lean"), FOO_A)?;
    write(&project.join("Test.lean"), TEST)?;
    let bin = toolchain.join("bin");
    let path = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let build = Command::new(bin.join("lean"))
        .args(["build", "--aot"])
        .current_dir(&project)
        .env("PATH", &path)
        .output()
        .map_err(|e| format!("slean build --aot: {e}"))?;
    if !build.status.success() {
        return Err(format!(
            "slean build --aot failed:\n{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        ));
    }
    let lean_path = format!(
        "{}:{}",
        project.join(".lake/build/lib/lean").display(),
        toolchain.join("lib/lean").display()
    );
    let image_log = dir.join("images.log");
    let aot_log = dir.join("aot.log");
    // The check's own image cache (its cache home, the user's other caches linked).
    let home = crate::util::cache_home_owning(&dir.join("cache-home"), &["images"])?;
    let mut outputs = Vec::new();
    let mut pids = Vec::new();
    for run in 0..3 {
        let child = Command::new(bin.join("lean"))
            .arg("Test.lean")
            .current_dir(&project)
            .env("PATH", &path)
            .env("LEAN_PATH", &lean_path)
            .env_remove("SLEAN_OFF")
            .env(
                "SLEAN_LOG",
                format!("aot={},image={}", aot_log.display(), image_log.display()),
            )
            .env("SLEAN_IMAGES", "always")
            .env("XDG_CACHE_HOME", &home)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| format!("lean Test.lean: {e}"))?;
        pids.push(child.id().to_string());
        let out = child
            .wait_with_output()
            .map_err(|e| format!("lean Test.lean: {e}"))?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if !out.status.success() {
            return Err(format!("run {}: {} ({text})", run + 1, out.status));
        }
        outputs.push(text);
    }
    if outputs.iter().any(|o| *o != outputs[0]) {
        return Err(format!("the runs printed different outputs: {outputs:?}"));
    }
    // `<event> <key> <pid> [<reason>]` per lookup and save
    let log =
        std::fs::read_to_string(&image_log).map_err(|e| format!("{}: {e}", image_log.display()))?;
    let mut events: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for line in log.lines() {
        let f: Vec<&str> = line.split(' ').collect();
        if f.len() >= 3 {
            events.entry(f[2]).or_default().push(line.to_string());
        }
    }
    let of = |pid: &str| events.get(pid).cloned().unwrap_or_default();
    let starts =
        |lines: &[String], ev: &str| lines.iter().any(|l| l.starts_with(&format!("{ev} ")));
    let first = of(&pids[0]);
    if !(starts(&first, "miss") && starts(&first, "save")) {
        return Err(format!("run 1 must miss and save an image: {first:?}"));
    }
    for (i, pid) in pids.iter().enumerate().skip(1) {
        let lines = of(pid);
        if !slean_oracle::slean::HIT_EVENTS
            .iter()
            .any(|ev| starts(&lines, ev))
        {
            return Err(format!("run {} must hit the image: {lines:?}", i + 1));
        }
    }
    let aot = std::fs::read_to_string(&aot_log).unwrap_or_default();
    let loaded = aot
        .lines()
        .filter(|l| l.starts_with("slean: loaded"))
        .count();
    if loaded != 3 {
        return Err(format!(
            "the ahead-of-time library must load in every run, {loaded} of 3 did: {aot}"
        ));
    }
    eprintln!(
        "images-aot-check: miss and save, then 2 hits, with the ahead-of-time library loaded each time and the same output"
    );
    Ok(())
}
