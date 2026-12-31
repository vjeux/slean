//! Step 187 (spec 031 FR151): an executable's root that has to wait for what the executable `needs` runs before that is made, where nobody can tell. So whatever the needs do, and whatever the root does, each build comes out
//! as stock Lake's: with what it says of each module and in the end, each root's module, each program, and what is written where.
//!
//! What a run ahead of its turn could get wrong is in the cases: a need that writes the root's source, or a file that the root reads; one that fails, so that nobody runs the root at all; a root that changes something
//! outside, which may be done once and only behind the needs, or imports a module that does as it's imported, or that reads such a file then; one that finds errors, or says something; a module that a root imports, which is
//! another one since the last build.

use super::{REFERENCE, STAY, run_in, write};
use std::path::Path;

/// A library whose modules mostly are for nobody, so that whoever needs all of it waits, and one that takes long.
const LIBRARY: [(&str, &str); 8] = [
    (
        "Lib.lean",
        "import Lib.Low\nimport Lib.Mid\nimport Lib.Told\nimport Lib.Tells\nimport Lib.Slow\nimport Lib.Other\n",
    ),
    ("Lib/Low.lean", "def low (n : Nat) : Nat := n + 1\n"),
    (
        "Lib/Mid.lean",
        "import Lib.Low\ndef mid (n : Nat) : Nat := low n * 2\n",
    ),
    // whoever imports it asks for a file that a need makes, and is given what's in it
    (
        "Lib/Told.lean",
        "initialize made : String ← do\n  if ← System.FilePath.pathExists \"made.txt\" then IO.FS.readFile \"made.txt\" else return \"nothing yet\"\nmacro \"what_is_made\" : term => return Lean.Syntax.mkStrLit made\n",
    ),
    // whoever imports it writes a line into a file
    (
        "Lib/Tells.lean",
        "initialize do\n  let h ← IO.FS.Handle.mk \"told.txt\" .append\n  h.putStrLn \"imported\"\ndef tells := 1\n",
    ),
    // (it's there when a second is over, whatever the machine is)
    (
        "Lib/Slow.lean",
        "import Lib.Low\n#eval IO.sleep 900\ndef slow : Nat := 1\n",
    ),
    (
        "Lib/Other.lean",
        "import Lib.Slow\n#eval IO.sleep 300\ndef other : Nat := slow\n",
    ),
    (".gitignore", "/.lake\n"),
];

/// A root of a program, by what it does.
struct Root {
    name: &'static str,
    text: &'static str,
    /// Whether it runs ahead of its turn: `None` where that goes by who's first.
    early: Option<bool>,
}

const fn root(name: &'static str, early: Option<bool>, text: &'static str) -> Root {
    Root { name, text, early }
}

const ROOTS: [Root; 12] = [
    root(
        "Plain",
        Some(true),
        "import Lib.Mid\ntheorem t : mid 1 = 4 := by decide\ndef main : IO Unit := IO.println s!\"plain {mid 1}\"\n",
    ),
    // what it says is said once, in its own place
    root(
        "Warns",
        Some(true),
        "import Lib.Mid\ntheorem wrong : mid 1 = 5 := sorry\n#check mid\n#print axioms wrong\ndef main : IO Unit := IO.println \"warns\"\n",
    ),
    // code of its own runs: only at its turn
    root(
        "Evals",
        Some(false),
        "import Lib.Mid\n#eval mid 20\ndef main : IO Unit := IO.println \"evals\"\n",
    ),
    // and it writes a line into a file: it's one line for each time that Lake runs it
    root(
        "Writes",
        Some(false),
        "import Lib.Mid\ndef note : IO Unit := do\n  let h ← IO.FS.Handle.mk \"noted.txt\" .append\n  h.putStrLn s!\"{← System.FilePath.pathExists \"made.txt\"}\"\n#eval note\ndef main : IO Unit := IO.println \"writes\"\n",
    ),
    // it reads what a need makes
    root(
        "Reads",
        Some(false),
        "import Lib.Mid\ndef made : String := include_str \"made.txt\"\ndef main : IO Unit := IO.print made\n",
    ),
    // what it imports has read that as it was imported, and at its turn it's another file
    root(
        "Told",
        Some(false),
        "import Lib.Told\ndef main : IO Unit := IO.print what_is_made\n",
    ),
    // what it imports writes a line as it's imported: one for each time that Lake runs it
    root(
        "Tells",
        Some(false),
        "import Lib.Tells\ndef main : IO Unit := IO.println s!\"tells {tells}\"\n",
    ),
    // a need makes its text
    root(
        "Made",
        None,
        "import Lib.Low\ndef main : IO Unit := IO.println \"nobody has made it\"\n",
    ),
    // it doesn't build
    root(
        "Fails",
        None,
        "import Lib.Mid\ndef x : Nat := \"no number\"\ndef main : IO Unit := IO.println \"fails\"\n",
    ),
    // it needs what fails: nobody runs it
    root(
        "Never",
        None,
        "import Lib.Mid\n#eval IO.FS.writeFile \"never.txt\" \"\"\ndef main : IO Unit := pure ()\n",
    ),
    // it imports what comes last of its library
    root(
        "Late",
        None,
        "import Lib.Other\ndef main : IO Unit := IO.println s!\"late {other}\"\n",
    ),
    // it's in a directory that nothing else of the build is in
    root(
        "In.Its.Own",
        Some(true),
        "import Lib.Mid\ndef main : IO Unit := IO.println s!\"its own {mid 5}\"\n",
    ),
];

const LAKEFILE: &str = "\
import Lake
open Lake DSL System

package bar

@[default_target]
lean_lib Lib

target text pkg : FilePath := do
  let its ← inputTextFile (pkg.dir / \"text.txt\")
  let to := pkg.dir / \"made.txt\"
  buildFileAfterDep to its fun its => do
    IO.sleep 500
    IO.FS.writeFile to s!\"made of {← IO.FS.readFile its}\"

target source pkg : FilePath := do
  let its ← inputTextFile (pkg.dir / \"text.txt\")
  let to := pkg.dir / \"Made.lean\"
  buildFileAfterDep to its fun its => do
    IO.sleep 500
    IO.FS.writeFile to s!\"import Lib.Low\\ndef main : IO Unit := IO.println (repr (low 1, {(← IO.FS.readFile its).trimAscii.toString.quote}))\\n\"

target bad _pkg : Unit := Job.async do
  IO.sleep 500
  if ← FilePath.pathExists \"good.txt\" then return () else error \"it can't be made\"
";

/// What the program with the root `name` is called.
fn program(name: &str) -> String {
    name.replace('.', "_").to_lowercase()
}

/// The programs in the lakefile, each with what it needs.
fn lakefile() -> String {
    let needs = |name: &str| match name {
        "Writes" | "Reads" | "Told" => "Lib, text",
        "Made" => "Lib, source",
        "Never" => "Lib, bad",
        _ => "Lib",
    };
    let programs = ROOTS.iter().map(|root| {
        let name = root.name;
        let (of, needs) = (program(name), needs(name));
        format!("\nlean_exe {of} where\n  root := `{name}\n  needs := #[{needs}]\n")
    });
    LAKEFILE.to_string() + &programs.collect::<String>()
}

/// What's done before each build, and what's built: the files that are others then, or gone, and the targets.
type Turn = (
    &'static [(&'static str, Option<&'static str>)],
    &'static [&'static str],
);

const GOOD: &[&str] = &[
    "Lib",
    "plain",
    "warns",
    "evals",
    "writes",
    "reads",
    "told",
    "tells",
    "made",
    "late",
    "in_its_own",
];

const TURNS: [Turn; 11] = [
    // from nothing, with what fails
    (
        &[("text.txt", Some("one\n"))],
        &[
            "plain",
            "warns",
            "evals",
            "writes",
            "reads",
            "told",
            "tells",
            "made",
            "fails",
            "never",
            "late",
            "in_its_own",
        ],
    ),
    (&[], GOOD),
    // nothing to do
    (&[], GOOD),
    // the roots alone are others now, and nothing that they need
    (
        &[
            (
                "Plain.lean",
                Some("import Lib.Mid\ndef main : IO Unit := IO.println s!\"plain, too {mid 3}\"\n"),
            ),
            (
                "Warns.lean",
                Some(
                    "import Lib.Mid\ntheorem wrong : mid 2 = 5 := sorry\ndef main : IO Unit := IO.println \"warns, too\"\n",
                ),
            ),
        ],
        GOOD,
    ),
    // what the needs make is another one, and so is what comes of it
    (&[("text.txt", Some("two\n"))], GOOD),
    // a module that nobody imports, but the library has it: all wait, and nobody runs again but by Lake's rule
    (
        &[(
            "Lib/Other.lean",
            Some("import Lib.Slow\n#eval IO.sleep 900\ndef other : Nat := slow + 1\n"),
        )],
        GOOD,
    ),
    // both: the roots, and a module that they import
    (
        &[
            ("Lib/Low.lean", Some("def low (n : Nat) : Nat := n + 2\n")),
            (
                "Plain.lean",
                Some(
                    "import Lib.Mid\ndef main : IO Unit := IO.println s!\"plain, the third {mid 3}\"\n",
                ),
            ),
            (
                "Warns.lean",
                Some(
                    "import Lib.Mid\n#eval mid 3\ndef main : IO Unit := IO.println \"warns no more\"\n",
                ),
            ),
        ],
        GOOD,
    ),
    // the library fails, once each root is done that imports nothing of what does; the roots are others, and nobody hears of any of them
    (
        &[
            (
                "Lib/Slow.lean",
                Some("import Lib.Low\n#eval IO.sleep 900\ndef slow : Nat := \"no number\"\n"),
            ),
            (
                "Plain.lean",
                Some(
                    "import Lib.Mid\ndef main : IO Unit := IO.println s!\"plain, the fourth {mid 3}\"\n",
                ),
            ),
            (
                "Warns.lean",
                Some(
                    "import Lib.Mid\ntheorem wrong : mid 2 = 5 := sorry\ndef main : IO Unit := IO.println \"warns again\"\n",
                ),
            ),
        ],
        &["plain", "warns", "in_its_own"],
    ),
    (
        &[(
            "Lib/Slow.lean",
            Some("import Lib.Low\ndef slow : Nat := 7\n"),
        )],
        GOOD,
    ),
    // what failed doesn't any more
    (
        &[
            ("good.txt", Some("")),
            (
                "Fails.lean",
                Some("import Lib.Mid\ndef main : IO Unit := IO.println s!\"no more {mid 0}\"\n"),
            ),
        ],
        &["fails", "never"],
    ),
    // a root's file is gone
    (&[("Evals.lean", None)], &["evals", "plain"]),
];

/// What a build says: of each job that says anything what that is, whether it was built or is there from before, as a module may stay that stock Lake builds again (spec 043 FR34). Without the order of the jobs, in
/// which it lists those that failed, too, their numbers, how long each took, and the commands, in which each names its own files.
fn said(o: &super::Outcome, dir: &Path) -> Vec<String> {
    let [out, err] = [&o.out, &o.err].map(|text| super::with_name(text, dir, "<ws>"));
    // (standard error is a job of its own here: else it would go with whichever of those that failed is listed last)
    let lines = out.lines().chain(["- standard error"]).chain(err.lines());
    let mut jobs: Vec<Vec<String>> = vec![Vec::new()];
    for line in lines.filter(|line| !line.starts_with("trace: ")) {
        // `✔ [3/9] Built Lib.Low (276ms)`
        match line
            .split_once("] ")
            .filter(|(mark, _)| mark.contains(" ["))
        {
            Some((mark, what)) => {
                let what = what.rsplit_once(" (").map_or(what, |(what, _)| what);
                let (_, name) = what.split_once(' ').unwrap_or(("", what));
                jobs.push(vec![format!(
                    "{} {name}",
                    mark.chars().next().unwrap_or(' ')
                )]);
            }
            None if line.starts_with("Build completed") => {
                jobs.push(vec!["Build completed".into()])
            }
            None if line.starts_with("Some required") => jobs.push(vec![line.into()]),
            // (one that failed: a job of its own here)
            None if line.starts_with("- ") => jobs.push(vec![line.into()]),
            None => jobs.last_mut().expect("there's one").push(line.into()),
        }
    }
    let jobs = jobs.into_iter().map(|job| job.join("\n"));
    let mut jobs: Vec<String> = jobs
        .filter(|job| !job.is_empty() && !job.starts_with('✔'))
        .collect();
    jobs.sort();
    jobs
}

/// The files that no build may leave: those that a run makes for itself, and what a root writes that nobody runs.
fn left(dir: &Path) -> Result<Vec<String>, String> {
    let mut all = Vec::new();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(at) = dirs.pop() {
        let io = |e: std::io::Error| format!("{}: {e}", at.display());
        for file in std::fs::read_dir(&at).map_err(io)? {
            let file = file.map_err(io)?;
            let path = file.path();
            if file.file_type().map_err(io)?.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|ext| ext == "part") {
                all.push(path.display().to_string());
            }
        }
    }
    Ok(all)
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, builds of them, beside stock Lake.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    // (with threads for all of them, with few, and with one)
    let threads = ["", "4", "1"];
    let all = crate::util::par_map(&threads, threads.len(), |threads| {
        by_turns(
            &scratch.join(format!("threads{threads}")),
            threads,
            lake,
            sysroot,
        )
    });
    for one in all {
        wrong.extend(one?);
    }
    Ok(wrong)
}

fn by_turns(
    dir: &Path,
    threads: &str,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let sides = ["stock", "slean"].map(|side| dir.join(side));
    let log = dir.join("log");
    for side in &sides {
        write(&side.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&side.join("lakefile.lean"), &lakefile())?;
        for (file, text) in LIBRARY {
            write(&side.join(file), text)?;
        }
        for root in &ROOTS {
            let file = format!("{}.lean", root.name.replace('.', "/"));
            write(&side.join(file), root.text)?;
        }
    }
    let to = format!("lake-ahead={}", log.display());
    let mut env = vec![
        sysroot,
        ("SLEAN_DEBUG", "none-again"),
        ("SLEAN_LOG", to.as_str()),
    ];
    if !threads.is_empty() {
        env.push(("LEAN_NUM_THREADS", threads));
    }
    let mut wrong = Vec::new();
    for (i, (files, targets)) in TURNS.iter().enumerate() {
        let mut says = Vec::new();
        for (side, is_stock) in sides.iter().zip([true, false]) {
            for (file, text) in *files {
                match text {
                    Some(text) => write(&side.join(file), text)?,
                    None => {
                        std::fs::remove_file(side.join(file)).map_err(|e| format!("{file}: {e}"))?
                    }
                }
            }
            let mut env = env.clone();
            env.extend(is_stock.then_some(REFERENCE));
            let built = run_in(side, lake, &[&["build"], *targets].concat(), &env)?;
            let mut all = vec![format!("exit {}", built.code)];
            all.extend(said(&built, side));
            for target in targets.iter().filter(|target| **target != "Lib") {
                let program = format!("{target}{}", std::env::consts::EXE_SUFFIX);
                let program = side.join(".lake/build/bin").join(program);
                // (in its own workspace: what it imports may write a file as it begins)
                let ran = (std::process::Command::new(&program).current_dir(side)).output();
                let ran = ran.map(|ran| String::from_utf8_lossy(&ran.stdout).into_owned());
                all.push(format!("{target} says {:?}", ran.ok()));
            }
            // (a line for each time that Lake runs one, what nobody may have written, and what a need makes)
            for file in ["noted.txt", "told.txt", "never.txt", "Made.lean"] {
                let text = std::fs::read_to_string(side.join(file)).ok();
                all.push(format!("{file} has {text:?}"));
            }
            says.push(all);
        }
        let [stock, slean] = &says[..] else {
            return Err("two sides".into());
        };
        let only = |a: &[String], b: &[String]| -> Vec<String> {
            a.iter().filter(|line| !b.contains(line)).cloned().collect()
        };
        let (more, less) = (only(slean, stock), only(stock, slean));
        if !more.is_empty() || !less.is_empty() {
            wrong.push(format!(
                "LEAN_NUM_THREADS={threads:?}, turn {i}, slean's alone:\n{}\nstock Lake's alone:\n{}",
                more.join("\n"),
                less.join("\n")
            ));
        }
        // (each root's module is stock Lean's, whoever has made it)
        for root in ROOTS
            .iter()
            .filter(|root| targets.contains(&&*program(root.name)))
        {
            let of = |side: &Path| side.join(".lake/build/lib/lean");
            let [stock, slean] = [&sides[0], &sides[1]].map(|side| of(side));
            let file = root.name.replace('.', "/");
            if !stock.join(format!("{file}.olean")).is_file() {
                continue;
            }
            let parts = dir.join("parts").join(root.name);
            if let Err(e) = super::same_module(&slean, &stock, &file, &parts) {
                wrong.push(format!(
                    "LEAN_NUM_THREADS={threads:?}, turn {i}: {} is not stock Lean's: {e}",
                    root.name
                ));
            }
        }
        let left = left(&sides[1])?;
        if !left.is_empty() {
            wrong.push(format!(
                "LEAN_NUM_THREADS={threads:?}, turn {i}: left behind: {left:?}"
            ));
        }
        // (with threads enough each that can run ahead does, from nothing)
        if i == 0 && threads.is_empty() {
            let log = std::fs::read_to_string(&log).unwrap_or_default();
            for root in &ROOTS {
                let is_taken = log.contains(&format!(
                    "{}.slean: its early run: taken",
                    root.name.replace('.', std::path::MAIN_SEPARATOR_STR)
                ));
                // (a run is ahead only where what it asks is noted, as for a module that stays)
                if root.early.is_some_and(|early| (early && STAY) != is_taken) {
                    wrong.push(format!("{}: taken early: {is_taken}\n{log}", root.name));
                }
            }
        }
    }
    Ok(wrong)
}
