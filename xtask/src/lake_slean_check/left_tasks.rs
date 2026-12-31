//! Step 100 (spec 044 FR39): what the tasks a file leaves running at its end do, as after stock Lean's
//! `lean`, whose process is gone.

use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Modules that leave tasks, by name: `@` is the directory their tasks write in, `$` the priority of the
/// tasks they start: the pool's, or a thread of their own. A task that does something late waits for `@.go`,
/// which the last module of the build makes ([`LAST`]): whatever the machine does, its own file ended before.
const MODULES: &[(&str, &str)] = &[
    (
        "Asleep",
        "let _ ← IO.asTask $ do\n    IO.sleep 1500\n    %\n    IO.FS.writeFile \"@/Asleep\" \"late\"",
    ),
    (
        "Computing",
        "let _ ← IO.asTask $ do\n    while !(← System.FilePath.pathExists \"@.go\") do pure ()\n    IO.FS.writeFile \"@/Computing\" \"late\"",
    ),
    (
        "Prints",
        "let _ ← IO.asTask $ do\n    %\n    IO.println \"PRINTED LATE\"\n    IO.eprintln \"PRINTED LATE\"",
    ),
    (
        "Checks",
        "let _ ← IO.asTask $ do\n    while !(← System.FilePath.pathExists \"@.go\") && !(← IO.checkCanceled) do IO.sleep 50\n    IO.FS.writeFile \"@/Checks\" \"late\"",
    ),
    (
        "Spawns",
        "let _ ← IO.asTask $ do\n    %\n    let _ ← IO.Process.output { cmd := \"touch\", args := #[\"@/Spawns\"] }",
    ),
    (
        "Loops",
        "let _ ← IO.asTask $ do\n    while true do IO.sleep 50",
    ),
    (
        "Queued",
        "for _ in [0:300] do\n    let _ ← IO.asTask $ do\n      IO.sleep 100",
    ),
];

/// Modules whose tasks add theorems for ever and have to know what the kernel says of each (`Elab.async` off), which another one before it keeps from having
/// its turn: in stock Lean whoever waits for one lets another task run. Each such module (`NAME`) leaves four of them.
const THEOREMS: [&str; 3] = ["Theorems", "MoreTheorems", "StillMoreTheorems"];
const ADDS_THEOREMS: &str = "\
import Lean
namespace L.NAME
open Lean Meta Elab
set_option maxRecDepth 100000
def work (seed : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => ((seed + n) * (seed + n) % 7 != 9) && work seed n
def add (name : Name) (seed : Nat) (wait : Bool) : MetaM Unit := do
  let type ← mkEq (mkApp2 (mkConst ``work) (mkNatLit seed) (mkNatLit 100)) (mkConst ``Bool.true)
  let value ← mkDecideProof type
  withOptions (Elab.async.set · !wait) do addDecl <| .thmDecl { name, levelParams := [], type, value }
run_meta do
  let task ← Core.wrapAsync (cancelTk? := none) fun (i : Nat) => do
    (do let mut k := 0
        while true do
          k := k + 1
          add (.num (.num `queued i) k) k (wait := false)
          add (.num (.num `waits i) k) (k + 1) (wait := true) : MetaM Unit).run'
  for i in [0:4] do discard <| (task i).asTask
";

/// Modules that leave a task waiting for a promise: forgotten with the promise, waited for in a thread
/// of its own, or let run, by the promise's value or its end; and what each does before it ends: it waits
/// for the file of a task that runs, or gives one that must not a moment to show itself.
const PROMISES: &[(&str, &str, &str)] = &[
    (
        "Forgotten",
        "  let p ← IO.Promise.new (α := Nat)\n  let _ ← IO.mapTask (t := p.result?) fun r => IO.FS.writeFile \"@/Forgotten\" s!\"{r}\"\n  Runtime.forget p\n",
        "IO.sleep 300",
    ),
    (
        "Awaited",
        "  let p ← IO.Promise.new (α := Nat)\n  Runtime.forget p\n  let _ ← IO.asTask (prio := .dedicated) do\n    let r ← IO.wait p.result?\n    IO.FS.writeFile \"@/Awaited\" s!\"{r}\"\n",
        "IO.sleep 300",
    ),
    (
        "Dropped",
        "  let p ← IO.Promise.new (α := Nat)\n  let _ ← IO.mapTask (t := p.result?) fun r => IO.FS.writeFile \"@/Dropped\" s!\"{r}\"\n  if (← IO.monoMsNow) == 0 then p.resolve 1\n",
        "show IO Unit from do\n  while !(← System.FilePath.pathExists \"@/Dropped\") do IO.sleep 20",
    ),
    (
        "Resolved",
        "  let p ← IO.Promise.new (α := Nat)\n  let _ ← IO.mapTask (t := p.result?) fun r => IO.FS.writeFile \"@/Resolved\" s!\"{r}\"\n  p.resolve 7\n",
        "show IO Unit from do\n  while !(← System.FilePath.pathExists \"@/Resolved\") do IO.sleep 20",
    ),
];

/// Initializers of modules that others import. What they print is the importing module's, and what the
/// functions of the extensions they register print, and the tasks that their values or the extensions'
/// states hold, for which stock Lean's import waits. `%` prints late. The task that nothing holds goes on
/// when its importing file has ended ([`LAST`]); the last module, which imports it too, starts none.
const INITIALIZERS: &[(&str, &str)] = &[
    (
        "Held",
        "initialize held : Task (Except IO.Error Unit) ← IO.asTask %",
    ),
    (
        "InThread",
        "initialize inThread : Task (Except IO.Error Unit) ← IO.asTask (prio := .dedicated) %",
    ),
    (
        "InRef",
        "initialize inRef : IO.Ref (Task (Except IO.Error Unit)) ← do IO.mkRef (← IO.asTask %)",
    ),
    (
        "InClosure",
        "initialize inClosure : Unit → Bool ← do\n  let t ← IO.asTask %\n  return fun _ => match t.get with | .ok _ => true | _ => false",
    ),
    (
        "Mapped",
        "initialize mapped : Task Bool ← do\n  let t ← IO.asTask %\n  return t.map fun | .ok _ => true | _ => false",
    ),
    (
        "NotHeld",
        "initialize\n  unless ← System.FilePath.pathExists \"@.started\" do\n    IO.FS.writeFile \"@.started\" \"\"\n    let _ ← IO.asTask $ do\n      while !(← System.FilePath.pathExists \"@.go\") do IO.sleep 50\n      IO.FS.writeFile \"@/NotHeld\" \"late\"\n      IO.eprintln \"INIT NotHeld\"",
    ),
    ("NoTask", "initialize do %"),
    (
        "Extension",
        "import Lean\nopen Lean\ninitialize ext : PersistentEnvExtension Nat Nat (Task Bool) ← registerPersistentEnvExtension {\n  mkInitial := do\n    %\n    return Task.pure true\n  addImportedFn := fun _ => do\n    %\n    let t ← IO.asTask %\n    return t.map fun | .ok _ => true | _ => false\n  addEntryFn := fun s _ => s\n  exportEntriesFn := fun _ => #[] }",
    ),
    (
        "PureState",
        "import Lean\nopen Lean\ninitialize ext : PersistentEnvExtension Nat Nat Nat ← registerPersistentEnvExtension {\n  mkInitial := pure 0\n  addImportedFn := fun _ => do\n    %\n    return 1\n  addEntryFn := fun s _ => s\n  exportEntriesFn := fun _ => #[] }",
    ),
];

/// Waits for the last module of the build ([`MODULES`]' `%`).
const UNTIL_LAST: &str = "while !(← System.FilePath.pathExists \"@.go\") do IO.sleep 50";

/// The last module of the build: it lets late tasks go on, and writes, once they had their time, the files
/// they wrote.
const LAST: &str = "#eval IO.FS.writeFile \"@.go\" \"\"\n#eval IO.sleep 2000\n#eval show IO Unit from do\n  let files := (← System.FilePath.readDir \"@\").map (·.fileName)\n  let mut text := \"\"\n  for f in files.qsort (· < ·) do\n    text := text ++ s!\"{f}: {← IO.FS.readFile (\"@/\" ++ f)}\\n\"\n  IO.FS.writeFile \"@.txt\" text\n";

/// Runs `exe args` in `dir`: its exit code (none when it wasn't done after `limit`: it is killed) and what
/// it printed, through the file `log`.
pub(super) fn run(
    dir: &Path,
    log: &Path,
    exe: &Path,
    args: &[&str],
    env: &[(&str, &str)],
    limit: Duration,
) -> Result<(Option<i32>, String), String> {
    let at = |e: std::io::Error| format!("{}: {e}", exe.display());
    let out = std::fs::File::create(log).map_err(at)?;
    let mut child = Command::new(exe)
        .args(args)
        .current_dir(dir)
        .envs(env.iter().copied())
        .stdin(Stdio::null())
        .stdout(out.try_clone().map_err(at)?)
        .stderr(out)
        .spawn()
        .map_err(at)?;
    let end = Instant::now() + limit;
    let code = loop {
        if let Some(s) = child.try_wait().map_err(at)? {
            break Some(s.code().unwrap_or(-1));
        }
        if Instant::now() > end {
            child.kill().map_err(at)?;
            child.wait().map_err(at)?;
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let text = std::fs::read(log).map_err(at)?;
    Ok((code, String::from_utf8_lossy(&text).into_owned()))
}

/// The lines [`INITIALIZERS`] printed in a build's output, each with the module it is reported for.
fn printed_by_initializers(out: &str) -> Vec<String> {
    let mut module = "";
    let mut lines = Vec::new();
    for line in out.lines() {
        if let Some((_, built)) = line.split_once("Built ") {
            module = built.split(' ').next().unwrap_or(built);
        } else if line.starts_with("INIT ") {
            lines.push(format!("{module}: {line}"));
        }
    }
    lines.sort();
    lines
}

/// What differs from stock Lean's after a build of modules that leave tasks, with one thread and with the
/// machine's, and after each module's `lean`: the files their tasks wrote, whether one printed after its
/// file's end, the exit code; and a build that takes 20 s longer than stock's, or more where the machine
/// has more to do than it can at once.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = super::reference_lake()?;
    let one = (sysroot, ("LEAN_NUM_THREADS", "1"));
    let runs: [(&str, bool, Vec<(&str, &str)>); 3] = [
        ("lake build", true, vec![sysroot]),
        ("lake build, one thread", true, vec![one.0, one.1]),
        ("lean", false, vec![sysroot]),
    ];
    let mut wrong = Vec::new();
    for (what, build, env) in runs {
        let mut saw: Vec<(String, Duration)> = Vec::new();
        for (side, lake) in [("stock", stock.as_path()), ("slean", lake)] {
            let ws = scratch.join(what.replace([' ', ','], "")).join(side);
            let late = ws.join("late");
            std::fs::create_dir_all(&late).map_err(|e| format!("{}: {e}", late.display()))?;
            let text = |t: &str| t.replace('@', &crate::util::in_lean(&late));
            let mut names = Vec::new();
            for (suffix, prio) in [("", ""), ("Thread", "(prio := .dedicated)")] {
                for (name, body) in MODULES {
                    let name = format!("{name}{suffix}");
                    let body = text(&body.replace('$', prio).replace('%', UNTIL_LAST));
                    let body = format!("#eval show IO Unit from do\n  {body}\n");
                    super::write(&ws.join(format!("L/{name}.lean")), &body)?;
                    names.push(name);
                }
            }
            for name in THEOREMS {
                super::write(
                    &ws.join(format!("L/{name}.lean")),
                    &ADDS_THEOREMS.replace("NAME", name),
                )?;
                names.push(name.to_string());
            }
            for (name, body, end) in PROMISES {
                let body = text(&format!("#eval show IO Unit from do\n{body}#eval {end}\n"));
                super::write(&ws.join(format!("L/{name}.lean")), &body)?;
                names.push(name.to_string());
            }
            // (built only: a `lean` run on a file finds no module's `.olean` here)
            for (name, body) in INITIALIZERS.iter().filter(|_| build) {
                let print = format!("(do IO.sleep 700; IO.eprintln \"INIT {name}\")");
                super::write(
                    &ws.join(format!("L/{name}.lean")),
                    &format!("{}\n", text(&body.replace('%', &print).replace('$', ""))),
                )?;
                // (with all of Lean, an import large enough to be shared: the second module's is, and the
                // third one takes it)
                let shared = ["First", "Second", "Third"].map(|n| (n, "import Lean\n"));
                let users = [("Imports", "")].into_iter().chain(shared);
                for (user, lean) in users.take(match *name {
                    "Held" | "NoTask" | "Extension" | "PureState" => 4,
                    _ => 1,
                }) {
                    super::write(
                        &ws.join(format!("L/{user}{name}.lean")),
                        &format!("{lean}import L.{name}\n"),
                    )?;
                }
            }
            let env: Vec<(&str, &str)> = match side {
                "stock" => env.iter().copied().filter(|v| v.0 != sysroot.0).collect(),
                _ => env.clone(),
            };
            let start = Instant::now();
            let mut codes = Vec::new();
            let mut printed = String::new();
            let mut ran = |exe: &Path, args: &[&str]| -> Result<(), String> {
                let (code, out) = run(
                    &ws,
                    &ws.join("log.txt"),
                    exe,
                    args,
                    &env,
                    Duration::from_secs(120),
                )?;
                codes.push(code);
                printed.push_str(&out);
                Ok(())
            };
            if build {
                super::write(
                    &ws.join("lakefile.toml"),
                    "name = \"w\"\ndefaultTargets = [\"L\"]\n\n[[lean_lib]]\nname = \"L\"\nglobs = [\"L.+\"]\n",
                )?;
                let first = names.iter().map(String::as_str).chain(["ImportsNotHeld"]);
                let imports: String = first.map(|n| format!("import L.{n}\n")).collect();
                super::write(
                    &ws.join("L/ZLast.lean"),
                    &format!("{imports}{}", text(LAST)),
                )?;
                ran(lake, &["build"])?;
            } else {
                let lean = lake.with_file_name(if cfg!(windows) { "lean.exe" } else { "lean" });
                for n in &names {
                    ran(&lean, &[&format!("L/{n}.lean")])?;
                }
                super::write(&ws.join("L/ZLast.lean"), &text(LAST))?;
                ran(&lean, &["L/ZLast.lean"])?;
            }
            let files = std::fs::read_to_string(ws.join("late.txt")).unwrap_or_default();
            saw.push((
                format!(
                    "exit {codes:?}, files {files:?}, printed after the end: {}, by initializers: \
                     {:?}{}",
                    printed.contains("PRINTED LATE"),
                    printed_by_initializers(&printed),
                    if codes.iter().all(|c| *c == Some(0)) {
                        String::new()
                    } else {
                        format!("\n{printed}")
                    }
                ),
                start.elapsed(),
            ));
        }
        let [(right, right_time), (own, own_time)] = &saw[..] else {
            continue;
        };
        if own != right {
            wrong.push(format!("{what}: {own}; stock Lean: {right}"));
        }
        let load = std::fs::read_to_string("/proc/loadavg").unwrap_or_default();
        let load: f64 = load.split(' ').next().unwrap_or("").parse().unwrap_or(0.0);
        let cpus = std::thread::available_parallelism().map_or(1, usize::from);
        let busy = (load / cpus as f64).max(1.0);
        if *own_time > *right_time + Duration::from_secs(20).mul_f64(busy) {
            wrong.push(format!("{what}: {own_time:?}; stock Lean: {right_time:?}"));
        }
    }
    Ok(wrong)
}
