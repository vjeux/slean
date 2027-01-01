//! Step 185 (spec 043 FR39): a module that somebody edits is built with what its commands did when it was built last. Several edits of one workspace, one after the other, with
//! `lake build` behind each: what the build says is what stock Lake's says of the same edits, and each file that it leaves is one of a build from nothing. And the commands of the
//! module that the edit doesn't reach aren't elaborated: the log of `lean`'s run says how many were, for an edit behind a build that failed, too.

use super::{comparable, write};
use slean_oracle::toolchain::users_command;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Below the module that's edited; its programs say a number and look a definition up by its name.
const BELOW: &str = "\
import Lean
import Std.Sync.Mutex
open Lean Elab Command
-- (it asks whether it's canceled, too: a reference that nobody has a name for)
elab \"says \" n:num : command => do
  if let some token := (← read).cancelTk? then if ← token.isSet then return
  logInfo m!\"said {n.getNat}\"
-- a linter that keeps what it has found out behind a lock: who takes that and frees it again leaves it as it was
initialize found : Std.Mutex (Option Nat) ← Std.Mutex.new none
initialize addLinter { run := fun _ => found.atomically do if (← get).isNone then set (some 1) }
elab \"size_of \" x:ident : command => do
  let some (.defnInfo d) := (← getEnv).find? x.getId | throwError \"no {x.getId}\"
  logInfo m!\"{x.getId}: {d.value.approxDepth}\"
-- what an initializer asks outside Lean, and a command that goes by the answers
initialize asked : String ← return s!\"{(← IO.getEnv \"ASKED_AT_THE_IMPORT\").getD \"\"} {← IO.FS.readFile \"asked.txt\"}\"
elab \"what_was_asked \" x:ident : command => do elabCommand (← `(def $x : String := $(quote asked)))
initialize counts : IO.Ref Nat ← IO.mkRef 0
elab \"counts\" : command => do counts.modify (· + 1); logInfo m!\"{← counts.get} so far\"
-- (a second's work, or two: that asks nobody for the time)
elab \"says_slowly\" : command => do
  let mut n : Nat := 3
  for _ in [0:27] do n := n * n + 1
  let last : Nat := n % 1000003
  logInfo m!\"slowly said {last}\"
elab \"sleeps\" : command => do IO.sleep 300; logInfo m!\"it has slept\"
";

/// The module: `(A)` is a definition, `(P)` a proof, `(N)` a number that's said, `(L)` lines more.
const MODULE: &str = "\
import W.Below
/-! The module that's edited. -/
namespace Edited
def one : Nat := (A)
theorem first (a b : Nat) : a + b = b + a := (P)
(L)@[simp] theorem second (a : Nat) : a * 1 = a := Nat.mul_one a
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
deriving Repr
def Tree.size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size
instance : Inhabited (Tree Nat) := ⟨.leaf⟩
says (N)
size_of Edited.one
#eval (Tree.node .leaf 3 .leaf).size + one
counts
what_was_asked answers
theorem third (t : Tree Nat) (h : t.size = 0) : t.size * 1 = 0 := by simp [h]
theorem unused (a b : Nat) (h : a = b) : b = a := h.symm
#eval show IO Unit from do IO.println (← IO.FS.readFile \"told.txt\").trimAscii
end Edited
";
/// Above it.
const ABOVE: &str = "import W.Edited\ntheorem uses (a b : Nat) : a + b = b + a := Edited.first a b\n#eval Edited.one\n";

/// A command that changes something outside Lean: it adds a line to a file.
const ADDS: &str =
    "#eval show IO Unit from do (← IO.FS.Handle.mk \"lines.txt\" .append).putStrLn \"a line\"\n";

/// A command that takes longer over what it says than whoever ends the process waits for it.
const SLOW: &str = "says_slowly\n";

/// A command that sleeps: what it finds then may be a linter's of a command below it, which waits for those above it in a build that's given its commands.
const SLEEPS: &str = "sleeps\n";

/// The slow one, and a program below it that ends the process.
const ENDS: &str = "says_slowly\n#eval show IO Unit from IO.Process.exit 3\n";

/// What a build may do with the module's 22 commands.
enum Runs {
    /// So many run again at the most.
    AtMost(usize),
    /// It ends before it would change something outside, or sleep, and runs once more, with nothing given back.
    Anew,
}
use Runs::{Anew, AtMost};

/// The edits: each with what the module's letters stand for, what the file says that it reads, what the initializer is told, and what may run.
const EDITS: &[(&str, [&str; 4], &str, &str, Runs)] = &[
    (
        "the first text",
        ["1", "Nat.add_comm a b", "7", ""],
        "a",
        "one",
        AtMost(22),
    ),
    // (its build keeps nothing yet: the module was built from nothing before)
    (
        "a proof",
        ["1", "by omega", "7", ""],
        "a",
        "one",
        AtMost(22),
    ),
    (
        "another proof",
        ["1", "by rw [Nat.add_comm]", "7", ""],
        "a",
        "one",
        AtMost(9),
    ),
    (
        "a proof with an error",
        ["1", "by exact zzz", "7", ""],
        "a",
        "one",
        AtMost(9),
    ),
    (
        "the same, behind a build that failed",
        ["1", "by exact yyy", "7", ""],
        "a",
        "one",
        AtMost(9),
    ),
    (
        "the error is gone",
        ["1", "by omega", "7", ""],
        "a",
        "one",
        AtMost(9),
    ),
    (
        "a definition",
        ["2", "by omega", "7", ""],
        "a",
        "one",
        AtMost(13),
    ),
    (
        "a proof, and what an initializer asks",
        ["2", "by simp [Nat.add_comm]", "7", ""],
        "a",
        "two",
        AtMost(22),
    ),
    (
        "a proof again",
        ["2", "by omega", "7", ""],
        "a",
        "two",
        AtMost(9),
    ),
    (
        "lines more",
        ["2", "by omega", "7", "\n\n-- a line\n"],
        "a",
        "two",
        AtMost(14),
    ),
    (
        "a number that's said",
        ["2", "by omega", "8", "\n\n-- a line\n"],
        "a",
        "two",
        AtMost(12),
    ),
    (
        "and the file that it reads",
        ["2", "by omega", "9", ""],
        "b",
        "two",
        AtMost(14),
    ),
    (
        "the first text again",
        ["1", "Nat.add_comm a b", "7", ""],
        "a",
        "two",
        AtMost(22),
    ),
    (
        "a program changes a file",
        ["1", "by omega", "7", ADDS],
        "a",
        "two",
        Anew,
    ),
    // (such a build keeps nothing)
    (
        "a proof beside it",
        ["1", "by rw [Nat.add_comm]", "7", ADDS],
        "a",
        "two",
        AtMost(23),
    ),
    (
        "it changes nothing any more",
        ["1", "by omega", "7", ""],
        "a",
        "two",
        AtMost(22),
    ),
    (
        "another proof behind it",
        ["1", "by rw [Nat.add_comm]", "7", ""],
        "a",
        "two",
        AtMost(9),
    ),
    (
        "one that takes its time",
        ["1", "by omega", "7", SLOW],
        "a",
        "two",
        AtMost(10),
    ),
    // (what the one above it has to say isn't lost, though that runs beside)
    (
        "a program below it ends the process",
        ["1", "by rw [Nat.add_comm]", "7", ENDS],
        "a",
        "two",
        AtMost(24),
    ),
    (
        "it doesn't any more",
        ["1", "by omega", "7", SLOW],
        "a",
        "two",
        AtMost(24),
    ),
    (
        "one that sleeps",
        ["1", "by omega", "7", SLEEPS],
        "a",
        "two",
        Anew,
    ),
    // (such a build keeps nothing, either)
    (
        "a proof beside that",
        ["1", "by rw [Nat.add_comm]", "7", SLEEPS],
        "a",
        "two",
        AtMost(23),
    ),
];

fn text(edit: &[&str; 4]) -> String {
    let [a, p, n, l] = edit;
    MODULE
        .replace("(A)", a)
        .replace("(P)", p)
        .replace("(N)", n)
        .replace("(L)", l)
}

/// Every file of the build below `ws`, by its path; of a pack what it's known by, and what it has besides that isn't its commands.
fn files_of(ws: &Path) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let root = ws.join(".lake/build");
    let mut all = BTreeMap::new();
    let mut dirs = vec![root.clone()];
    while let Some(dir) = dirs.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for file in entries.flatten().map(|e| e.path()) {
            if file.is_dir() {
                dirs.push(file);
                continue;
            }
            let name = file
                .strip_prefix(&root)
                .unwrap_or(&file)
                .display()
                .to_string();
            // (the last build's, which the next one takes; and a failed one's)
            if name.ends_with(".slean.last") {
                continue;
            }
            let bytes = std::fs::read(&file).map_err(|e| format!("{name}: {e}"))?;
            // (a build that fails leaves an empty one)
            let bytes = match name.ends_with(".slean") && !bytes.is_empty() {
                true => {
                    let pack = slean_pack::raw::Pack::of_bytes(bytes);
                    let pack = pack.map_err(|e| format!("{name}: {e:?}"))?;
                    pack.content_id.to_vec()
                }
                false => bytes,
            };
            all.insert(name, bytes);
        }
    }
    Ok(all)
}

struct Side<'a> {
    ws: PathBuf,
    lake: &'a Path,
    toolchain: (&'a str, &'a str),
}

impl Side<'_> {
    fn begins(&self) -> Result<(), String> {
        let _ = std::fs::remove_dir_all(&self.ws);
        let lakefile = "name = \"w\"\ndefaultTargets = [\"W\"]\n[[lean_lib]]\nname = \"W\"\nglobs = [\"W.+\"]\n";
        write(&self.ws.join("lakefile.toml"), lakefile)?;
        write(&self.ws.join("W/Below.lean"), BELOW)?;
        write(&self.ws.join("W/Above.lean"), ABOVE)
    }

    fn edits(&self, edit: &[&str; 4], told: &str, asked: &str) -> Result<(), String> {
        write(&self.ws.join("told.txt"), told)?;
        write(&self.ws.join("asked.txt"), asked)?;
        write(&self.ws.join("W/Edited.lean"), &text(edit))
    }

    /// How many lines its programs have added to a file.
    fn lines(&self) -> usize {
        std::fs::read_to_string(self.ws.join("lines.txt")).map_or(0, |all| all.lines().count())
    }

    /// What a build says; and with a `log` how many commands ran of how many, if one of its runs was given any, and whether that one ended for the module to be built anew.
    #[allow(clippy::type_complexity)]
    fn builds(
        &self,
        asked: &str,
        log: Option<&Path>,
    ) -> Result<((i32, Vec<String>), Option<(usize, usize)>, bool), String> {
        let mut c = users_command(self.lake);
        c.arg("build").current_dir(&self.ws).envs([self.toolchain]);
        c.env("ASKED_AT_THE_IMPORT", asked);
        if let Some(log) = log {
            let _ = std::fs::remove_file(log);
            c.env("SLEAN_LOG", format!("incr={}", log.display()));
        }
        let ran = c
            .output()
            .map_err(|e| format!("{}: {e}", self.lake.display()))?;
        let text = |bytes: Vec<u8>| String::from_utf8_lossy(&bytes).into_owned();
        let said = super::Outcome {
            code: ran.status.code().unwrap_or(-1),
            out: text(ran.stdout),
            err: text(ran.stderr),
        };
        let log = log.and_then(|log| std::fs::read_to_string(log).ok());
        let anew = log
            .as_ref()
            .is_some_and(|log| log.contains("begins anew: "));
        let ran = log.map(|log| {
            let is = |line: &&str| line.contains("slean commands: ");
            // (one that runs only since a proof above it is still at work does so on one machine, and not on another)
            let counts =
                |line: &&str| line.contains(" runs: ") && !line.contains("nobody knows yet");
            let runs = log.lines().filter(is).filter(counts);
            let all = log.lines().find_map(|l| {
                let (_, rest) = l.split_once("commands: ")?;
                rest.split_once(" in ")?.0.trim().parse().ok()
            });
            (runs.count(), all.unwrap_or(0))
        });
        let (code, mut says) = comparable(&said, &self.ws.join("W"));
        // (which jobs ran, and by which command: slean's leaves modules above as they are, and has files of its own)
        let is_a_job_s = |line: &str| {
            line.starts_with("trace: ")
                || [" Built ", " Building ", " Replayed "]
                    .iter()
                    .any(|word| line.contains(word))
        };
        says.retain(|line| !is_a_job_s(line));
        Ok(((code, says), ran.filter(|(_, all)| *all > 0), anew))
    }
}

/// What such builds say or leave otherwise than they should.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    toolchain: (&str, &str),
) -> Result<Vec<String>, String> {
    let stocks = super::reference_lake()?;
    let sysroot = crate::util::lean_sysroot()?;
    let sysroot = sysroot.to_string_lossy();
    let of = |name: &str| scratch.join(name).join("ws");
    let slean = Side {
        ws: of("slean"),
        lake,
        toolchain,
    };
    let stock = Side {
        ws: of("stock"),
        lake: &stocks,
        toolchain: ("LEAN_SYSROOT", &sysroot),
    };
    slean.begins()?;
    stock.begins()?;
    let log = scratch.join("runs.txt");
    let mut wrong = Vec::new();
    let mut gave = 0;
    for (name, edit, told, asked, runs) in EDITS {
        slean.edits(edit, told, asked)?;
        stock.edits(edit, told, asked)?;
        let (says, ran, anew) = slean.builds(asked, Some(&log))?;
        let (stocks, ..) = stock.builds(asked, None)?;
        if says != stocks {
            wrong.push(format!(
                "{name}: it says\n{}\nstock Lake:\n{}",
                says.1.join("\n"),
                stocks.1.join("\n")
            ));
        }
        if let Some((ran, all)) = ran {
            gave += usize::from(ran < all);
            if let AtMost(most) = runs
                && ran > *most
            {
                wrong.push(format!(
                    "{name}: {ran} commands of {all} ran, for {most} at most"
                ));
            }
        }
        if anew != matches!(runs, Anew) {
            wrong.push(format!("{name}: whether it was built anew: {anew}"));
        }
        // (nothing outside is changed twice)
        let lines = slean.lines();
        if lines != stock.lines() {
            wrong.push(format!(
                "{name}: its programs have added {lines} lines, stock Lake's {}",
                stock.lines()
            ));
        }
        // (one that fails leaves what it found, and a build from nothing finds nothing)
        if says.0 != 0 {
            continue;
        }
        // (a build from nothing in the same place)
        let left = files_of(&slean.ws)?;
        let (aside, own) = (
            slean.ws.with_extension("aside"),
            slean.ws.join(".lake/build"),
        );
        let _ = std::fs::remove_dir_all(&aside);
        std::fs::rename(&own, &aside).map_err(|e| format!("{}: {e}", own.display()))?;
        let (clean, ..) = slean.builds(asked, None)?;
        write(&slean.ws.join("lines.txt"), &"a line\n".repeat(lines))?;
        let from_nothing = files_of(&slean.ws)?;
        let _ = std::fs::remove_dir_all(&own);
        std::fs::rename(&aside, &own).map_err(|e| format!("{}: {e}", aside.display()))?;
        let names: std::collections::BTreeSet<&String> =
            left.keys().chain(from_nothing.keys()).collect();
        let others = names
            .into_iter()
            .filter(|n| left.get(*n) != from_nothing.get(*n));
        let others: Vec<&str> = others.map(String::as_str).collect();
        if !others.is_empty() {
            wrong.push(format!(
                "{name}: other files than a build from nothing leaves: {}",
                others.join(", ")
            ));
        }
        if clean.0 != says.0 {
            wrong.push(format!(
                "{name}: it ends with {}, and a build from nothing with {}",
                says.0, clean.0
            ));
        }
    }
    // (else nothing of this was asked)
    if gave < 5 {
        wrong.push(format!("only {gave} builds gave a command back"));
    }
    Ok(wrong)
}
