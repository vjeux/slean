//! Step 108 (spec 044 FR8): what a module's process has of its own under stock Lake: its current directory,
//! which it may remove, its title and its scheduling priority. A module that changes them changes nothing
//! for the build or for the modules after it.

use super::{run_in, write};
use std::path::Path;

/// Prints what an action answers, or its error, after `SAID` and the module's name `@`.
const SAY: &str = "import Std.Internal.UV.System\nopen Std.Internal.UV\n\nprivate def say {α : Type} [ToString α] (what : String) (x : IO α) : IO Unit := do\n  match ← x.toBaseIO with\n  | .ok a => IO.println s!\"SAID @ {what}: {a}\"\n  | .error e => IO.println s!\"SAID @ {what}: error {e}\"\n\nprivate def priority : IO Int64 := do System.osGetPriority (← System.osGetPid)\nprivate def here (d : IO System.FilePath) : IO (Option String) := return (← d).fileName\n";

/// What each module and the script ask first.
const ASK: &str = "#eval say \"title\" System.getProcessTitle\n#eval say \"priority\" priority\n#eval say \"priority of 0\" (System.osGetPriority 0)\n#eval say \"directory\" (here IO.currentDir)\n#eval say \"cwd\" (here (return ⟨← System.cwd⟩))\n";

/// What the first modules then do.
const CHANGE: &str = "#eval say \"set title\" (System.setProcessTitle \"a title much longer than any command line of a module's Lean, which has none\")\n#eval say \"set priority\" (do System.osSetPriority (← System.osGetPid) 7; priority)\n#eval show IO Unit from do\n  let dir := (← IO.currentDir) / \"gone@\"\n  IO.FS.createDirAll dir\n  IO.Process.setCurrentDir dir\n  IO.FS.removeDirAll dir\n";

/// A lakefile with a script that sets the title of `lake`'s own process: whether a long one is cut to the
/// length of the command line, `script run title` with the program's name.
const LAKEFILE: &str = "import Lake\nimport Std.Internal.UV.System\nopen Lake DSL Std.Internal.UV\npackage w\n@[default_target] lean_lib L where globs := #[.submodules `L]\nscript title do\n  let line := (← System.getProcessTitle) ++ \" script run title\"\n  System.setProcessTitle \"short\"\n  IO.println s!\"SAID script: {← System.getProcessTitle}\"\n  System.setProcessTitle (\"\".pushn 'x' 4000)\n  IO.println s!\"SAID script: {(← System.getProcessTitle) == \"\".pushn 'x' line.length}\"\n  return 0\n";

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
            write(&ws.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            for k in 0..4 {
                let module = |name: &str, imports: &str, text: &str| {
                    let text = format!("{imports}{SAY}\n{ASK}{text}").replace('@', name);
                    write(&ws.join(format!("L/{name}.lean")), &text)
                };
                module(&format!("Sets{k}"), "", &format!("{CHANGE}{ASK}"))?;
                module(&format!("Reads{k}"), &format!("import L.Sets{k}\n"), "")?;
            }
            let threads = ("LEAN_NUM_THREADS", threads);
            let env = match side {
                "stock" => vec![threads],
                _ => vec![threads, sysroot],
            };
            let mut lines = Vec::new();
            for args in [&["build"][..], &["script", "run", "title"]] {
                let o = run_in(&ws, lake, args, &env)?;
                lines.push(format!("{args:?} exits with {}", o.code));
                let said = |l: &str| l.find("SAID").map(|i| l[i..].to_string());
                lines.extend(o.out.lines().chain(o.err.lines()).filter_map(said));
            }
            lines.sort();
            said.push(lines);
        }
        let (stock, own) = (&said[0], &said[1]);
        if stock.len() < 60 {
            wrong.push(format!(
                "{threads} threads: stock Lake's build says {} lines only",
                stock.len()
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
