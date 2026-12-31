//! Step 167 (spec 044 FR57, FR48): modules whose `lean` is told how large its threads' stacks are, in all the ways there are to say it, beside
//! modules whose isn't, in one build: each has what its own `lean` would have, none has another's, and none has a process of its own but where
//! the process can't give what it asks for. And files that say it themselves for the threads that they start: that holds for these alone. Beside
//! stock Lake.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// A library's name, its lines in the lakefile, and whether its modules have a process of their own: larger stacks than there are,
/// a limit on the memory and an exit on panic are a process's.
const LIBRARIES: [(&str, &str, bool); 10] = [
    ("Plain", "", false),
    ("Equals", "moreLeanArgs = [\"--tstack=8192\"]", false),
    ("Joined", "moreLeanArgs = [\"-s8192\"]", false),
    ("Apart", "moreLeanArgs = [\"-s\", \"8192\"]", false),
    ("Weak", "weakLeanArgs = [\"--tst=8192\"]", false),
    ("More", "moreLeanArgs = [\"--tstack=2097152\"]", true),
    ("Limit", "moreLeanArgs = [\"-qM4096\"]", true),
    ("Memory", "moreLeanArgs = [\"--mem=4096\"]", true),
    ("Panics", "moreLeanArgs = [\"-qe\"]", true),
    (SETS, "", false),
];

/// The library whose files say themselves how large a stack threads get from then on (`setThreadStackSize`), as AxiomMath/CFSG's do.
const SETS: &str = "Sets";
/// What each of its files begins with: a thread of its own gets 256 MiB for one task, and 8 MiB are left behind.
const SETS_BEGIN: &str = "module\npublic import Lean\nimport all Lean.Shell\nmeta def f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n + 1\nrun_cmd\n  Lean.Internal.setThreadStackSize (USize.ofNat (256 * 1024 * 1024))\n  let t ← IO.asTask (prio := .dedicated) (return f 60000)\n  Lean.logInfo m!\"{(← IO.ofExcept (← IO.wait t) : Nat)}\"\n  Lean.Internal.setThreadStackSize (USize.ofNat (8 * 1024 * 1024))\n";

/// What a module of each has: recursions of the interpreter's, in a command, in a task and in one with a thread of its own, that 8 MiB don't hold and
/// 1 GiB do; one that holds everywhere; and many tasks, for the threads to go from one module's to another's.
const MODULES: [(&str, &str); 5] = [
    (
        "Shallow",
        "#eval f 1000\n#eval (Task.spawn fun _ => f 1000).get\n",
    ),
    ("Deep", "#eval f 400000\n"),
    ("InATask", "#eval (Task.spawn fun _ => f 400000).get\n"),
    (
        "OfItsOwn",
        "#eval (Task.spawn (prio := .dedicated) fun _ => f 400000).get\n",
    ),
    (
        "Many",
        "open Lean Elab Command\nelab \"many\" : command => do\n  for i in [0:200] do\n    let n := mkIdent (.mkSimple s!\"t{i}\")\n    elabCommand (← `(theorem $n (a b : Nat) (h : a ≤ b) : a + 1 ≤ b + 1 := by omega))\nmany\n",
    ),
];
const RECURSION: &str = "import Lean\ndef f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n + 1\n";

/// Where 8 MiB don't hold a recursion of [`MODULES`]'.
fn ends(library: &str, module: &str) -> bool {
    // (a file that says it itself: the threads that start from then on, and those of the ordinary tasks are there)
    if library == SETS {
        return module == "OfItsOwn";
    }
    let small = ["Equals", "Joined", "Apart", "Weak"].contains(&library);
    small && ["Deep", "InATask", "OfItsOwn"].contains(&module)
}

/// The module whose answer stock Lean has by chance: the worker that takes its task has 8 MiB where it starts after the file's call, which it does now
/// and then on a machine that has much else to do (DIFFERENCES.md). So stock Lean isn't asked about it.
const BY_CHANCE: &str = "Sets.InATask: ";
/// And what slean says of it, each time, its lines in their order as text: no worker of its has less for the call.
const HOLDS: [&str; 3] = [
    "Sets.InATask: Built",
    "Sets.InATask: info: Sets/InATask.lean:12:0: 400000",
    "Sets.InATask: info: Sets/InATask.lean:7:0: 60000",
];

/// How `lean` ends there.
const DEEP_RECURSION: &str =
    "libc++abi: terminating due to uncaught exception of type lean::throwable: deep recursion";

/// In these two libraries there's one more module: a recursion that no stack holds.
const ENDLESS: &str = "partial def f (n : Nat) : Nat := 1 + f (n + 1)\n#eval f 0\n";
const WITH_ENDLESS: [&str; 2] = ["Plain", "Equals"];

/// Where slean's `lake build` differs from stock Lake's, and which modules had a process of their own that need none, or none that need one.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said = |side: &str, env: &[(&str, &str)]| -> Result<Vec<String>, String> {
        let ws = scratch.join(side);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        let names: Vec<String> = LIBRARIES.iter().map(|(l, ..)| format!("{l:?}")).collect();
        let mut lakefile = format!("name = \"w\"\ndefaultTargets = [{}]\n", names.join(", "));
        for (library, lines, _) in LIBRARIES {
            lakefile.push_str(&format!(
                "\n[[lean_lib]]\nname = {library:?}\nglobs = [\"{library}.+\"]\n{lines}\n"
            ));
            for (module, text) in MODULES {
                let begin = if library == SETS {
                    SETS_BEGIN
                } else {
                    RECURSION
                };
                let text = format!("{begin}{text}");
                write(&ws.join(format!("{library}/{module}.lean")), &text)?;
            }
            if WITH_ENDLESS.contains(&library) {
                write(&ws.join(format!("{library}/Endless.lean")), ENDLESS)?;
            }
        }
        write(&ws.join("lakefile.toml"), &lakefile)?;
        let built = run_in(&ws, lake, &["build"], env)?;
        // each module with what's said of it: `✔ [3/34] Built Plain.Deep (120ms)`, `info: Plain/Deep.lean:4:0: 400000`; a run that
        // ends: `✖ [4/34] Building Equals.Deep`, the first line of its error, `error: Lean exited with code 134`
        let mut lines: Vec<String> = Vec::new();
        let mut of = "";
        for l in built.out.lines() {
            let words: Vec<&str> = l.split_whitespace().collect();
            match words[..] {
                [_, _, what @ ("Built" | "Building"), module, ..] => {
                    of = module;
                    lines.push(format!("{of}: {what}"));
                }
                _ if ["info:", "error:", "warning:"]
                    .iter()
                    .any(|w| l.starts_with(w)) =>
                {
                    lines.push(format!("{of}: {l}"));
                }
                _ if l.contains("deep recursion was detected") => {
                    let (first, _) = l.split_once(" (potential").unwrap_or((l, ""));
                    lines.push(format!("{of}: {first}"));
                }
                _ => {}
            }
        }
        lines.push(format!("exit {}", built.code));
        lines.sort();
        Ok(lines)
    };
    let mut stock = said("stock", &[REFERENCE, sysroot])?;
    stock.retain(|l| !l.starts_with(BY_CHANCE));
    // What stock Lean refuses is what's meant to end there, module by module, and for the reason that it's meant to: where both sides refuse one in
    // the same words, this step would show nothing of it.
    let meant = LIBRARIES.iter().flat_map(|&(library, ..)| {
        let ends = MODULES.iter().filter(move |(m, _)| ends(library, m));
        let endless = WITH_ENDLESS.contains(&library).then_some("Endless");
        ends.map(|&(m, _)| m)
            .chain(endless)
            .map(move |m| format!("{library}.{m}"))
    });
    let mut meant: Vec<String> = meant.collect();
    meant.sort();
    let of = |what: &str| -> Vec<&str> {
        let said = stock.iter().filter_map(|l| l.split_once(": "));
        said.filter_map(|(module, says)| says.starts_with(what).then_some(module))
            .collect()
    };
    let (refused, ended) = (of("Building"), of(DEEP_RECURSION));
    // (and one that it takes says what 1 GiB holds)
    let holds = "Plain.Deep: info: Plain/Deep.lean:5:0: 400000".to_string();
    if refused != meant || ended != meant || !stock.contains(&holds) {
        return Err(format!(
            "stock Lake should end {meant:?} for their stacks, and says {stock:#?}"
        ));
    }
    let mut wrong: Vec<String> = Vec::new();
    // Interpreted, a recursion ends where it's told to; compiled just in time it may go as far as the thread's own stack (DIFFERENCES.md): then
    // it's there, or it says the same.
    for (side, threshold) in [("interpreted", "4000000000"), ("just in time", "200")] {
        let own = scratch.join(format!("{side}.log"));
        let log = format!("own-process={}", own.display());
        let tune = format!("jit-threshold={threshold}");
        let slean = said(side, &[sysroot, ("SLEAN_LOG", &log), ("SLEAN_TUNE", &tune)])?;
        let (by_itself, slean): (Vec<String>, Vec<String>) =
            slean.into_iter().partition(|l| l.starts_with(BY_CHANCE));
        if by_itself != HOLDS {
            wrong.push(format!(
                "{side}, slean says {by_itself:#?}, and not {HOLDS:#?}"
            ));
        }
        let goes_on = |l: &str| {
            let of = l.split(": ").next().unwrap_or_default();
            let (library, module) = of.split_once('.').unwrap_or_default();
            side != "interpreted" && ends(library, module)
        };
        for (who, lines, other) in [("slean", &slean, &stock), ("stock Lake", &stock, &slean)] {
            let only = lines.iter().filter(|l| !other.contains(l) && !goes_on(l));
            wrong.extend(only.map(|l| format!("{side}, {who} only: {l}")));
        }
        // (that's one of two things, and nothing else is let through: the module ends as in stock Lean, or it has the recursion's answer.
        // `Sets.OfItsOwn` alone could never have it: its thread has 8 MiB, which hold some 262,000 of the 400,000 calls, at 32 bytes each. If a
        // compiled call ever takes half of that, it's right with one line more, the 60000 of its file's head.)
        for module in meant.iter().filter(|m| goes_on(m)) {
            let of = |lines: &[String]| -> Vec<String> {
                let its = |l: &&String| l.split_once(": ").is_some_and(|(of, _)| of == module);
                lines.iter().filter(its).cloned().collect()
            };
            let (here, stock) = (of(&slean), of(&stock));
            let answers = matches!(&here[..], [built, answer] if *built == format!("{module}: Built") && answer.ends_with(": 400000"));
            if here != stock && !answers {
                wrong.push(format!(
                    "{side}, {module} neither ends as in stock Lean nor has its answer: {here:#?}"
                ));
            }
        }
        let own = std::fs::read_to_string(&own).unwrap_or_default();
        for (library, _, needs) in LIBRARIES {
            for (module, _) in MODULES {
                let file = Path::new(library).join(format!("{module}.lean: "));
                let file = file.display().to_string();
                if own.lines().any(|l| l.contains(&file)) != needs {
                    let had = if needs { "no process" } else { "a process" };
                    wrong.push(format!("{side}, {library}.{module} had {had} of its own"));
                }
            }
        }
    }
    Ok(wrong)
}
