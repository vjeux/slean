//! Step 101 (spec 017 FR72): native code that reads an environment's entries, or a builtin table, itself
//! finds what stock Lean's does. No one is told of what native code reads, so what slean leaves to be
//! built when it is read has to be there before.

use super::{REFERENCE, run_in, write};
use std::path::Path;
use std::process::Command;

/// How many entries of some extensions an environment holds, counted by the modules' data and by the
/// states, on two threads at once: the six whose entries slean builds when they are read, and another.
const COUNT: &str = r##"import Lean.Elab.Command
open Lean Elab Command

abbrev Ext := PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState

def total (es : Array (Array EnvExtensionEntry)) : Nat := es.foldl (fun n e => n + e.size) 0

def countOf (env : Environment) (exts : Array Ext) (ext : Name) : Nat × Nat := Id.run do
  let mut n := 0
  for d in env.header.moduleData do
    for (name, es) in d.entries do
      if name == ext then n := n + es.size
  let mut m := 0
  for e in exts do
    if e.name == ext then m := total (e.toEnvExtension.getState env).importedEntries
  return (n, m)

def counts (env : Environment) : IO (List String) := do
  let all ← persistentEnvExtensionsRef.get
  let exts := [``Lean.declRangeExt, ``Lean.docStringExt, `Lean.IR.declMapExt, `Lean.Compiler.LCNF.baseExt,
    `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.impureSigExt, ``Lean.protectedExt]
  let count := exts.map fun ext => s!"{ext} {countOf env all ext}"
  let tasks ← [0, 1].mapM fun _ => IO.asTask (pure count)
  let both ← tasks.mapM fun t => IO.ofExcept t.get
  return both.flatten

elab "#count" : command => do
  for line in ← counts (← getEnv) do logInfo m!"{line}"
"##;

/// The program: the builtin elaborators' tables before it imports anything, then the counts.
const MAIN: &str = r#"import Lean
import Count
open Lean

def size (t : KeyedDeclsAttribute.Table γ) : Nat := t.fold (fun n _ es => n + es.length) 0

unsafe def main : IO Unit := do
  IO.println s!"term {size (← Elab.Term.termElabAttribute.tableRef.get)}"
  IO.println s!"command {size (← Elab.Command.commandElabAttribute.tableRef.get)}"
  IO.println s!"tactic {size (← Elab.Tactic.tacticElabAttribute.tableRef.get)}"
  IO.println s!"parenthesizer {size (← PrettyPrinter.parenthesizerAttribute.tableRef.get)}"
  initSearchPath (← findSysroot)
  for line in ← counts (← importModules #[{ module := `Lean }] {}) do IO.println line
"#;

/// Modules that count, some with the library's native code as a plugin, some with the code this `lean`
/// compiles, each importing more than the one before; the program; and a module again, with the
/// workspace's ahead-of-time library (`lean build --aot`). What counts otherwise than stock Lean's.
///
/// Red first (Dec 21): the program found none of the tables' entries (stock Lean's has 116 term
/// elaborators), and it and each module 0 entries of the six extensions, of 1,004,488 on `import Lean`.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    const AOT: (&str, &str) = ("SLEAN_AOT", "1");
    let mut said: Vec<Vec<String>> = Vec::new();
    for side in ["stock", "slean"] {
        let ws = scratch.join(side);
        let _ = std::fs::remove_dir_all(&ws);
        write(
            &ws.join("lakefile.toml"),
            "name = \"w\"\ndefaultTargets = [\"Native\", \"Plain\", \"w\"]\n\n[[lean_lib]]\nname = \"Count\"\n\n[[lean_lib]]\nname = \"Native\"\nplugins = [\"Count:shared\"]\n\n[[lean_lib]]\nname = \"Plain\"\n\n[[lean_exe]]\nname = \"w\"\nroot = \"Main\"\nsupportInterpreter = true\n",
        )?;
        write(&ws.join("Count.lean"), COUNT)?;
        write(&ws.join("Main.lean"), MAIN)?;
        for lib in ["Native", "Plain"] {
            let mut all = String::new();
            for (module, more) in [("A", ""), ("B", "import Lake\n"), ("C", "import Lean\n")] {
                all.push_str(&format!("import {lib}.{module}\n"));
                write(
                    &ws.join(lib).join(format!("{module}.lean")),
                    &format!(
                        "import Count\n{more}#count\ntheorem of{lib}{module} : 1 + 1 = 2 := rfl\n#count\n"
                    ),
                )?;
            }
            write(&ws.join(format!("{lib}.lean")), &all)?;
        }
        let mut env = vec![sysroot, AOT];
        if side == "stock" {
            env.push(REFERENCE);
        }
        let built = run_in(&ws, lake, &["build"], &env)?;
        if built.code != 0 {
            return Ok(vec![format!(
                "{side}: `lake build`: exit {}\n{}{}",
                built.code, built.out, built.err
            )]);
        }
        let program = ws
            .join(".lake/build/bin")
            .join(format!("w{}", std::env::consts::EXE_SUFFIX));
        let o = Command::new(&program)
            .env("LEAN_SYSROOT", reference_or(sysroot, side)?)
            .output()
            .map_err(|e| format!("{}: {e}", program.display()))?;
        // (the modules are built at once, in any order)
        let mut lines: Vec<String> = built
            .out
            .lines()
            .filter(|l| l.starts_with("info: Native/") || l.starts_with("info: Plain/"))
            .map(str::to_string)
            .collect();
        lines.sort();
        let printed = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
        lines.extend(printed.lines().map(|l| format!("the program: {l}")));
        if side == "slean" {
            let lean = lake.with_file_name(format!("lean{}", std::env::consts::EXE_SUFFIX));
            let linked = run_in(&ws, &lean, &["build", "--aot"], &env)?;
            if linked.code != 0 {
                return Ok(vec![format!(
                    "`lean build --aot`: exit {}\n{}{}",
                    linked.code, linked.out, linked.err
                )]);
            }
        }
        let again = run_in(&ws, lake, &["env", "lean", "Plain/C.lean"], &env)?;
        let again = format!("{}{}", again.out, again.err);
        lines.extend(again.lines().map(|l| format!("with the library: {l}")));
        said.push(lines);
    }
    let [stock, slean] = &said[..] else {
        return Err("two sides".into());
    };
    let mut wrong: Vec<String> = stock
        .iter()
        .zip(slean)
        .filter(|(a, b)| a != b)
        .map(|(a, b)| format!("{b}; stock Lean: {a}"))
        .collect();
    // (that no two empty answers pass as equal)
    if stock.len() != slean.len() || stock.len() < 7 * 28 + 4 + 14 {
        wrong.push(format!(
            "{} lines; stock Lean: {}",
            slean.len(),
            stock.len()
        ));
    }
    Ok(wrong)
}

/// The toolchain whose library the program of `side` imports.
fn reference_or(sysroot: (&str, &str), side: &str) -> Result<std::path::PathBuf, String> {
    if side == "stock" {
        crate::util::reference_sysroot()
    } else {
        Ok(sysroot.1.into())
    }
}
