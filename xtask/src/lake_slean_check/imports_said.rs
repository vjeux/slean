//! Step 174 (spec 031 FR147, GitHub #68): modules whose `lean`s are processes of their own, as each one on macOS and Windows. The first says what its imports hold before a second begins
//! beside it, and so do the others: how many modules they are, those of Lean's library among them, and what they take.

use super::{run_in, write};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// How many modules import nothing of the workspace.
const FREE: usize = 6;
/// A limit that no module comes near: one with it has a process of its own (spec 044 FR57).
const LAKEFILE: &str = "name = \"apart\"
defaultTargets = [\"Apart\"]

[[lean_lib]]
name = \"Apart\"
globs = [\"Apart.+\"]
moreLeanArgs = [\"-M\", \"60000\"]
";

/// What the build's log says of one of them: how many modules it imports besides those of Lean's library, and once these are there, how many they are in all and the MiB that they take.
#[derive(Debug)]
struct Process {
    known: usize,
    there: Option<(usize, usize)>,
}

/// What's wrong with a build in `ws` by `lake`.
pub(super) fn wrong(ws: &Path, lake: &Path, sysroot: (&str, &str)) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(ws);
    write(&ws.join("lakefile.toml"), LAKEFILE)?;
    write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    for k in 0..FREE {
        let text = format!("import Lean\ndef a{k} := {k}\n");
        write(&ws.join(format!("Apart/Free{k}.lean")), &text)?;
    }
    write(
        &ws.join("Apart/Above.lean"),
        "import Apart.Free0\nimport Apart.Free1\nexample : a0 + 1 = a1 := rfl\n",
    )?;
    let threads = ("LEAN_NUM_THREADS", "8");
    let env = [sysroot, threads, ("SLEAN_LOG", "lake-worker")];
    let o = run_in(ws, lake, &["build"], &env)?;
    let mut wrong = Vec::new();
    if o.code != 0 {
        wrong.push(format!("exit {}: {}{}", o.code, o.out, o.err));
        return Ok(wrong);
    }
    let mut all: BTreeMap<&str, Process> = BTreeMap::new();
    let mut first_two = Vec::new();
    for line in o.err.lines().chain(o.out.lines()) {
        let numbers = |text: &str| -> Vec<usize> {
            let words = text.split_whitespace();
            words.filter_map(|word| word.parse().ok()).collect()
        };
        let said = line.rsplit_once("] ").map_or(line, |(_, said)| said);
        let Some((pid, says)) = said.split_once(": ") else {
            continue;
        };
        if says.starts_with("a module's own process begins") {
            let known = numbers(says).first().copied().unwrap_or(usize::MAX);
            all.insert(pid, Process { known, there: None });
            first_two.push("begins");
        } else if let Some(its) = all.get_mut(pid)
            && says.contains("imports are there")
            && let [modules, mib] = numbers(says)[..]
        {
            its.there = Some((modules, mib));
            first_two.push("there");
        }
    }
    let known: Vec<usize> = all.values().map(|its| its.known).collect();
    let of = |n: usize| known.iter().filter(|known| **known == n).count();
    if all.len() != FREE + 1 || of(0) != FREE || of(2) != 1 {
        wrong.push(format!(
            "{FREE} processes import nothing and one imports two modules: {all:?}"
        ));
    }
    if first_two.get(..2) != Some(&["begins", "there"]) {
        wrong.push(format!(
            "a second one began before the first had said it: {first_two:?}"
        ));
    }
    let says_it = |its: &&Process| {
        its.there
            .is_some_and(|(modules, mib)| modules > its.known && mib > 0)
    };
    if !all.values().all(|its| says_it(&its)) {
        wrong.push(format!("not all have said it: {all:?}"));
    }
    let of_leans: BTreeSet<usize> = (all
        .values()
        .filter_map(|its| Some(its.there?.0 - its.known)))
    .collect();
    if of_leans.len() != 1 {
        wrong.push(format!(
            "`import Lean` isn't as many modules in each: {all:?}"
        ));
    }
    let made = ws.join(".lake/build/lib/lean/Apart");
    let left = std::fs::read_dir(&made).map_err(|e| format!("{}: {e}", made.display()))?;
    let names = left
        .flatten()
        .map(|file| file.file_name().to_string_lossy().into_owned());
    let left: Vec<String> = names
        .filter(|name| slean_base::replace::is_part(name))
        .collect();
    if !left.is_empty() {
        wrong.push(format!("the build has left {left:?}"));
    }
    Ok(wrong)
}
