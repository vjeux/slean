//! Step 108 (spec 044 FR8, FR49): what a module's process has of its own under stock Lake: its current directory,
//! which it may remove, its title and its scheduling priority. A module that changes them changes nothing
//! for the build or for the modules after it. And its id, which no two modules have.

use super::{run_in, write};
use std::path::Path;

/// What the modules import: it prints what an action answers, or its error, after `SAID` and the module's
/// name. (A module whose own text names its process's id has a process of its own, as does one that asks for
/// it before it changed anything.)
const SAY: &str = "import Std.Internal.UV.System
open Std.Internal.UV

def say {α : Type} [ToString α] (name what : String) (x : IO α) : IO Unit := do
  match ← x.toBaseIO with
  | .ok a => IO.println s!\"SAID {name} {what}: {a}\"
  | .error e => IO.println s!\"SAID {name} {what}: error {e}\"

def wrote (name : String) : IO Unit := do
  IO.FS.createDirAll \"wrote\"
  IO.FS.writeFile s!\"wrote/{name}\" \"\"

def priority : IO Int64 := do System.osGetPriority (← System.osGetPid)
def setPriority (p : Int64) : IO Int64 := do System.osSetPriority (← System.osGetPid) p; priority
def here (d : IO System.FilePath) : IO (Option String) := return (← d).fileName

/-- Leaves a file named by the process's id. -/
def leaveId (name : String) : IO Bool := do
  let id ← IO.Process.getPID
  IO.FS.createDirAll \"ids\"
  let h ← IO.FS.Handle.mk s!\"ids/{id}\" .append
  h.putStrLn name
  return id.toUInt64 == (← System.osGetPid) && id == (← IO.Process.getPID)
";

/// The modules that ask for their process's id: how each starts.
const IDS: &[(&str, &str)] = &[
    ("Names", "-- its text says getPID\n"),
    ("Asks", ""),
    ("Late", "#eval wrote \"@\"\n"),
];

/// How a module starts that is to stay in the process it shares.
const STAY: &str = "open Std.Internal.UV\n#eval wrote \"@\"\n";

/// What each module and the script ask first.
const ASK: &str = "#eval say \"@\" \"title\" System.getProcessTitle\n#eval say \"@\" \"priority\" priority\n#eval say \"@\" \"priority of 0\" (System.osGetPriority 0)\n#eval say \"@\" \"directory\" (here IO.currentDir)\n";

/// What they ask too while their directory exists: once it is gone, `System.cwd` ends stock Lean's process up to
/// v4.35.0 (it makes the error with no file name where one is needed).
const ASK_CWD: &str = "#eval say \"@\" \"cwd\" (here (return ⟨← System.cwd⟩))\n";

/// What the first modules then do. (On Windows nobody can remove the directory that a process is in.)
const CHANGE: &str = "#eval say \"@\" \"set title\" (System.setProcessTitle \"a title much longer than any command line of a module's Lean, which has none\")\n#eval say \"@\" \"set priority\" (setPriority 7)\n#eval show IO Unit from do\n  let dir := (← IO.currentDir) / \"gone@\"\n  IO.FS.createDirAll dir\n  IO.Process.setCurrentDir dir\n  say \"@\" \"removes it\" do\n    try IO.FS.removeDirAll dir\n    catch e => throw (.userError ((toString e).replace dir.toString \"it\"))\n";

/// A lakefile with a script that sets the title of `lake`'s own process: whether a long one is cut to the
/// length of the command line, `script run title` with the program's name.
const LAKEFILE: &str = "import Lake\nimport Std.Internal.UV.System\nopen Lake DSL Std.Internal.UV\npackage w\n@[default_target] lean_lib L where globs := #[.submodules `L]\nscript title do\n  let line := (← System.getProcessTitle) ++ \" script run title\"\n  System.setProcessTitle \"short\"\n  IO.println s!\"SAID script: {← System.getProcessTitle}\"\n  System.setProcessTitle (\"\".pushn 'x' 4000)\n  IO.println s!\"SAID script: {(← System.getProcessTitle) == \"\".pushn 'x' line.length}\"\n  return 0\n";

/// What is said of the `ids` files that the modules of [`IDS`] have left.
fn processes(ids: usize) -> String {
    format!("{ids} processes for {} modules", 4 * IDS.len())
}

/// What the modules say in a build with one thread and one with more, and the script, where it isn't what they
/// say with stock Lake.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(root);
    let stock = super::reference_lake()?;
    let mut wrong = Vec::new();
    for threads in ["1", "4"] {
        let mut said = Vec::new();
        for (side, lake) in [("stock", stock.as_path()), ("slean", lake)] {
            let ws = root.join(threads).join(side).join("w");
            write(&ws.join("lakefile.lean"), LAKEFILE)?;
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            for k in 0..4 {
                let module = |name: &str, imports: &str, text: &str| {
                    let text = format!("import L.Say\n{imports}{text}").replace('@', name);
                    write(&ws.join(format!("L/{name}.lean")), &text)
                };
                module(
                    &format!("Sets{k}"),
                    "",
                    &format!("{STAY}{ASK}{ASK_CWD}{CHANGE}{ASK}"),
                )?;
                let reads = format!("{STAY}{ASK}{ASK_CWD}");
                module(&format!("Reads{k}"), &format!("import L.Sets{k}\n"), &reads)?;
                for (name, first) in IDS {
                    let text = format!("{first}#eval say \"@\" \"its id\" (leaveId \"@\")\n");
                    module(&format!("{name}{k}"), "", &text)?;
                }
            }
            write(&ws.join("L/Say.lean"), SAY)?;
            let threads = ("LEAN_NUM_THREADS", threads);
            let env = match side {
                "stock" => vec![threads],
                _ => vec![threads, sysroot],
            };
            let mut lines = Vec::new();
            for args in [&["build"][..], &["script", "run", "title"]] {
                let o = run_in(&ws, lake, args, &env)?;
                lines.push(format!("{args:?} exits with {}", o.code));
                let said = |l: &str| Some(l[l.find("SAID")?..].to_string());
                // (on Windows a title is the program's path until somebody sets one, and each side has its own)
                let of_each = |l: String| match l.split_once("title: ") {
                    Some((of, title)) if title.ends_with(r"\lean.exe") => {
                        format!("{of}title: lean")
                    }
                    _ => l,
                };
                let said = o.out.lines().chain(o.err.lines()).filter_map(said);
                lines.extend(said.map(of_each));
            }
            let ids = std::fs::read_dir(ws.join("ids")).map_or(0, Iterator::count);
            lines.push(processes(ids));
            lines.sort();
            said.push(lines);
        }
        let (stock, own) = (&said[0], &said[1]);
        // twelve lines of each `Sets`, five of each `Reads`, one of each module of `IDS`, the two exit codes and the count (and those of the script, which ends on Windows
        // where it wants to read a title of 512 bytes)
        let all = stock.iter().filter(|l| !l.starts_with("SAID script: "));
        let all = all.count() == 4 * (12 + 5 + IDS.len()) + 3;
        if !all || !stock.contains(&processes(4 * IDS.len())) {
            wrong.push(format!(
                "{threads} threads: stock Lake's build says {} lines: {}",
                stock.len(),
                stock.join("; ")
            ));
        }
        let differs = |a: &[String], b: &[String]| -> Vec<String> {
            a.iter().filter(|l| !b.contains(l)).cloned().collect()
        };
        for (what, lines) in [
            ("stock Lean's only", differs(stock, own)),
            ("slean's only", differs(own, stock)),
        ] {
            if !lines.is_empty() {
                wrong.push(format!("{threads} threads, {what}: {}", lines.join("; ")));
            }
        }
    }
    Ok(wrong)
}
