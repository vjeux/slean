//! `cargo xtask errors-alone`: what an error in the middle of a run ends, on a toolchain of the release's profile: in
//! a `lake build` the module it is in and no other (spec 044 FR10), and in a file nothing, where stock Lean
//! reports it and goes on (spec 015 FR29, FR90). A program that `lean --run` runs ends with it, after what it printed.
//!
//! The profile matters. A release cannot unwind (spec 010 DEC-4), and the toolchains that the other checks run on
//! can: where those unwind to a handler and the build goes on, a release has to end the module's session, or it
//! ends `lake` and every module with it. So a toolchain of any other profile is refused here, not checked.
//!
//! Every case runs on stock Lean first, and one whose error does not show there is refused: what fails for another
//! reason on both sides (an argument that a function does not have) is no case, though both do the same.

use crate::util::{Args, repo_root};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

pub const USAGE: &str = "  errors-alone --toolchain DIR [--stock DIR]
      spec 044 FR10, spec 015 FR29: with the toolchain DIR, one of the release's profile (`cargo xtask slean
      --lto`, or an unpacked release): `lake build` of 24 healthy modules beside 7 whose run ends in the
      middle, each in a way of its own (an error of the interpreter's in a thunk, an action, a macro and a
      compiled loop, a string that is no UTF-8, a stack that overflows, a size no machine has): the 24 are
      built, and each of the others says its own error. Beside them, modules with an error in a function
      that interpreted code is given: each reports it and goes on. Then files that call a function without an
      implementation from the library's functions, tactics, tasks and loops: each goes on or ends as stock
      Lean's. Then two programs by `lean --run`, each function of theirs compiled at its first call, whose
      error ends them under compiled code, after what they printed. Every case runs on stock Lean first (--stock DIR, default: elan's), and is refused if its error
      does not show.
";

/// The healthy modules, some of which are still running when the others end.
const HEALTHY: usize = 24;

/// A function without an implementation, and what both sides say when it is called.
const MISSING: &str = "@[extern \"no_such_function\"] opaque missing (n : Nat) : Nat";
const CALLED: &str = "native implementation of external declaration 'missing'";

/// A module whose run ends in the middle: its text, after `import Lean` and [`MISSING`], and what its error says
/// in stock Lean and in slean.
struct Ending {
    name: &'static str,
    text: &'static str,
    stock: &'static str,
    slean: &'static str,
}

const ENDING: &[Ending] = &[
    Ending {
        name: "Thunk",
        text: "theorem t : (Thunk.mk fun _ => missing 3).get = 3 := by native_decide\n",
        stock: CALLED,
        slean: CALLED,
    },
    Ending {
        name: "Action",
        text: ACTION,
        stock: CALLED,
        slean: CALLED,
    },
    Ending {
        name: "Macro",
        text: MACRO,
        stock: CALLED,
        slean: CALLED,
    },
    Ending {
        name: "Loop",
        text: LOOP,
        stock: CALLED,
        slean: CALLED,
    },
    Ending {
        name: "Text",
        text: "axiom no (p : Prop) : p\ndef text (n : Nat) : String := @String.ofByteArray (ByteArray.mk #[0xff, 0xfe, n.toUInt8]) (no _)\n#eval show IO Unit from do IO.println (text 3)\n",
        stock: "invalid UTF-8 string",
        slean: "UTF-8",
    },
    Ending {
        name: "Overflow",
        text: "partial def deep (n : Nat) : Nat := 1 + deep (n + 1)\n#eval deep 0\n",
        stock: "deep recursion was detected",
        slean: "deep recursion was detected",
    },
    Ending {
        name: "Size",
        text: "@[noinline] def size (n : Nat) : Nat := (ByteArray.emptyWithCapacity (1 <<< n)).size\n#eval size 60\n",
        stock: "INTERNAL PANIC: out of memory",
        slean: "INTERNAL PANIC: out of memory",
    },
];

/// Modules in which an interpreted function gets another one and calls it, whose error stock Lean reports before
/// it goes on: the text of each, after `import X.Cell` ([`CELL`]) and [`MISSING`], and what both say. In a
/// `lake build` a module is a session, where a function value holds its environment's number, and an earlier
/// command's another one's (spec 015 FR29).
const GOES_ON: &[(&str, &str, &str)] = &[
    (
        "Given",
        "@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)\n#eval twice missing 3\n",
        CALLED,
    ),
    (
        "GivenInAProof",
        "@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)\nexample : twice (fun n => missing n + 1) 3 = 3 := by native_decide\n",
        CALLED,
    ),
    (
        "Initialized",
        "initialize own : Nat ← pure 4\n@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)\n#eval twice (fun n => n + own) 3\n",
        "cannot evaluate `[init]` declaration 'own' in the same module",
    ),
    (
        "GivenEarlier",
        "#eval cell.set (fun n => missing n + 1)\nexample : kept 3 = 3 := by native_decide\n",
        CALLED,
    ),
];

/// A module with a place for a function, for [`GOES_ON`]'s. (Theirs have no `unsafe` code, which would give each a process
/// of its own, spec 044 FR50.)
const CELL: &str = "import Lean\ninitialize cell : IO.Ref (Nat → Nat) ← IO.mkRef id\nunsafe def keptU (n : Nat) : Nat := (unsafeBaseIO cell.get) n\n@[implemented_by keptU] def kept (n : Nat) : Nat := n\n";

const ACTION: &str = "#eval show IO Unit from do IO.println s!\"{missing 3}\"\n";
const MACRO: &str = "open Lean in\nmacro \"one\" : term => do\n  let xs := (List.range 3).map fun x => x + missing x\n  return Syntax.mkNatLit xs.length\n#check one\n";
const LOOP: &str = "@[noinline] def step (n : Nat) : Nat := missing n\ndef loop : Nat → Nat → Nat\n  | 0, s => step s\n  | n + 1, s => loop n (s + n % 7)\ntheorem t : loop 100000 0 = 3 := by native_decide\n";

/// Commands that stock Lean reports [`MISSING`]'s error for, one each, and goes on: evaluations, and statements
/// for `native_decide` in which a function of the library calls it.
const EVALUATED: &[&str] = &[
    "#eval missing 3",
    "#eval (List.range 3).map missing",
    "def values : List Nat := (List.range 3).map missing\n#eval values.length",
];
const REPORTED: &[&str] = &[
    "missing 3 = 3",
    "((List.range 3).map missing).length = 3",
    "[1, 2, 3].foldl (fun s x => s + missing x) 0 = 3",
    "([3, 1, 2].mergeSort fun a b => missing a ≤ b).length = 3",
    "(#[1, 2, 3].map missing).size = 3",
    "#[1, 2, 3].foldl (fun s x => s + missing x) 0 = 3",
    "(#[1, 2, 3].filter fun x => missing x == 1).size = 1",
    "(#[3, 1, 2].qsort fun a b => missing a < b).size = 3",
    "#[1, 2, 3].binSearch 2 (fun a b => missing a < b) = some 2",
    "(#[1, 2, 3].modify 1 missing).size = 3",
    "(\"abc\".map fun c => Char.ofNat (missing c.toNat)).length = 3",
    "\"abc\".foldl (fun s c => s + missing c.toNat) 0 = 3",
    "(\"abc\".any fun c => missing c.toNat == 1) = true",
    "Nat.fold 3 (fun i _ s => s + missing i) 0 = 3",
    "Nat.repeat missing 3 1 = 3",
    "(some 3).map missing = some 3",
    "dbgTraceIfShared \"x\" (missing 3) = 3",
    "(Std.HashMap.ofList [(1, 2), (3, 4)]).fold (fun s k v => s + missing k + v) 0 = 3",
    "((Std.HashMap.ofList [(1, 2), (3, 4)]).map fun k v => missing k + v).size = 2",
    "(Std.TreeMap.ofList [(1, 2), (3, 4)] fun a b => compare (missing a) b).size = 2",
    // the runtime's own code calls the function
    "(Thunk.mk fun _ => missing 3).get = 3",
    "((Thunk.mk fun _ => 3).map missing).get = 3",
    "(dbgTrace \"x\" fun _ => missing 3) = 3",
    "(dbgSleep 1 fun _ => missing 3) = 3",
    "((Task.pure 3).map (sync := true) missing).get = 3",
    "((Task.pure 3).bind (sync := true) fun x => Task.pure (missing x)).get = 3",
    "mapped () = 3",
    // a loop compiled while it runs does, once with a closure
    "loop 100000 0 = 3",
    "loopOf (fun x => missing x) 100000 0 = 3",
    // and after all of them
    "missing 4 = 4",
];
/// What [`REPORTED`]'s statements are about.
const DEFINED: &str = "def mapped (_ : Unit) : Nat := unsafe unsafeBaseIO do
  let t ← BaseIO.mapTask (sync := true) (fun x => pure (missing x)) (Task.pure 3)
  return t.get
@[noinline] def step (n : Nat) : Nat := missing n
def loop : Nat → Nat → Nat
  | 0, s => step s
  | n + 1, s => loop n (s + n % 7)
@[noinline] def apply (f : Nat → Nat) (n : Nat) : Nat := f n
def loopOf (g : Nat → Nat) : Nat → Nat → Nat
  | 0, s => apply g s
  | n + 1, s => loopOf g n (s + n % 7)
";

/// What stock Lean's process ends for, in the middle of the file.
const ENDS: &[(&str, &str)] = &[
    ("an action", ACTION),
    ("a macro", MACRO),
    (
        "a tactic",
        "open Lean Elab Tactic in\nelab \"counts\" : tactic => do\n  let xs := (List.range 3).map fun x => x + missing x\n  logInfo m!\"{xs.length}\"\nexample : True := by\n  counts\n  trivial\n",
    ),
    (
        "a task",
        "example : (Task.spawn fun _ => missing 3).get = 3 := by native_decide\n",
    ),
];

/// Programs that end with an error of the interpreter's under compiled code: what each is, its text, and the error.
/// The second calls a function without IR through a closure, from the library's `List.map`.
const PROGRAMS: &[(&str, &str, &str)] = &[
    (
        "a function without an implementation",
        "@[extern \"no_such_function\"] opaque missing : Nat → Nat
def compute (n : Nat) : Nat := missing n + 1
def main : IO Unit := do
  IO.println \"before\"
  IO.println (toString (compute 3))
  IO.println \"after\"
",
        CALLED,
    ),
    (
        "a declaration without IR",
        "import Lean
open Lean IR
def callsMissing (n : Nat) : Nat := n + 1
run_cmd Elab.Command.liftCoreM do
  IR.addDecl (.fdecl `callsMissing #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object
    (.vdecl ⟨2⟩ .object (.fap `missingDecl #[]) (.ret (.var ⟨2⟩))) { maxJp := 0, maxVar := 2 })
def main : IO Unit := do
  IO.println \"before\"
  IO.println ([1, 2].map callsMissing)
  IO.println \"after\"
",
        "(interpreter) unknown declaration 'missingDecl'",
    ),
];

/// What `lean` does with a file after an error in it.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Then {
    GoesOn,
    Ends,
}

/// A file's run: its exit code as a shell counts it, and what it printed.
#[derive(Clone, PartialEq, Debug)]
struct Ran {
    code: Option<i32>,
    text: String,
}

/// What the last command of every file prints, unless the file ended before it.
const LAST: &str = "\"the last command\"";

impl Ran {
    /// How often [`MISSING`] was reported.
    fn reported(&self) -> usize {
        self.text.matches(CALLED).count()
    }

    fn went_on(&self) -> bool {
        self.code == Some(1) && self.text.contains(LAST)
    }

    /// Whether it ended as a process that aborts, and said so.
    fn ended(&self) -> bool {
        self.code == Some(134) && !self.text.contains(LAST) && self.reported() == 1
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = ["toolchain", "stock"];
    let args = Args::parse(args, &known)?;
    args.check(&known)?;
    let toolchain = PathBuf::from(args.value("toolchain").ok_or("--toolchain DIR")?);
    let stock = args
        .value("stock")
        .map_or_else(slean_test_env::stock_toolchain, |d| Ok(PathBuf::from(d)))?;
    let said = check(&toolchain, &stock, &repo_root().join("target/errors-alone"))?;
    println!("errors-alone: OK, {said}");
    Ok(())
}

/// [`USAGE`]'s check in the directory `dir`: what held, or what did not.
pub fn check(toolchain: &Path, stock: &Path, dir: &Path) -> Result<String, String> {
    // (their programs start in directories of their own, where a path relative to here leads nowhere)
    let whole = |d: &Path| {
        d.canonicalize()
            .map_err(|e| format!("{}: {e}", d.display()))
    };
    let (toolchain, stock) = (&whole(toolchain)?, &whole(stock)?);
    let profile = std::fs::read_to_string(toolchain.join("slean-profile.txt")).unwrap_or_default();
    if profile.trim() != "release" {
        return Err(format!(
            "{}: a build of the profile `{}`, which can unwind: it says nothing about a release (`cargo xtask slean --lto` builds one like it)",
            toolchain.display(),
            profile.trim()
        ));
    }
    let _ = std::fs::remove_dir_all(dir);
    let (said, wrong): (Vec<_>, Vec<_>) = [in_a_build, in_a_file, in_a_program]
        .iter()
        .map(|part| part(toolchain, stock, dir))
        .partition(Result::is_ok);
    let texts = |parts: Vec<Result<String, String>>, by: &str| {
        let text = |r: Result<String, String>| r.unwrap_or_else(|e| e);
        parts.into_iter().map(text).collect::<Vec<_>>().join(by)
    };
    match wrong.is_empty() {
        true => Ok(texts(said, "; ")),
        false => Err(texts(wrong, "\n")),
    }
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::create_dir_all(path.parent().unwrap_or(path))
        .and_then(|()| std::fs::write(path, text))
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn tool(toolchain: &Path, name: &str) -> Command {
    let exe = if cfg!(windows) { ".exe" } else { "" };
    let mut c = users_command(toolchain.join("bin").join(format!("{name}{exe}")));
    c.env("SLEAN_CDN", "0");
    c
}

fn ran(mut c: Command) -> Result<Ran, String> {
    let out = c.output().map_err(|e| format!("{c:?}: {e}"))?;
    let text = [&out.stdout, &out.stderr].map(|t| String::from_utf8_lossy(t));
    Ok(Ran {
        code: shell_code(out.status),
        text: text.concat(),
    })
}

/// An exit status as a shell counts it: 128 and the signal, for a process that one ended.
fn shell_code(status: ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return Some(128 + signal);
    }
    status.code()
}

/// `lake build` of the healthy modules beside [`ENDING`]'s, with stock Lean and with `toolchain`.
fn in_a_build(toolchain: &Path, stock: &Path, dir: &Path) -> Result<String, String> {
    let build = |tools: &Path, side: &str| {
        let dir = dir.join(format!("build-{side}"));
        write(
            &dir.join("lakefile.toml"),
            "name = \"x\"\ndefaultTargets = [\"X\"]\n\n[[lean_lib]]\nname = \"X\"\nglobs = [\"X.+\"]\n",
        )?;
        for e in ENDING {
            let text = format!("import Lean\n{MISSING}\n{}", e.text);
            write(&dir.join(format!("X/{}.lean", e.name)), &text)?;
        }
        write(&dir.join("X/Cell.lean"), CELL)?;
        for (name, text, _) in GOES_ON {
            let text = format!("import X.Cell\n{MISSING}\n{text}#eval {LAST}\n");
            write(&dir.join(format!("X/{name}.lean")), &text)?;
        }
        for i in 0..HEALTHY {
            let text = format!("#eval IO.sleep {}\ntheorem h : {i} = {i} := rfl\n", 100 * i);
            write(&dir.join(format!("X/Healthy{i}.lean")), &text)?;
        }
        let mut lake = tool(tools, "lake");
        lake.arg("build").current_dir(&dir);
        ran(lake)
    };
    let theirs = build(stock, "stock")?;
    if let Some(wrong) = wrong(&theirs, |e| e.stock) {
        return Err(format!(
            "no case: stock Lean's own build is not as it should be: {wrong}\n{}",
            theirs.text
        ));
    }
    let ours = build(toolchain, "slean")?;
    match wrong(&ours, |e| e.slean) {
        Some(wrong) => Err(format!("{wrong}\n{}", ours.text)),
        None => Ok(format!(
            "{HEALTHY} healthy modules built beside {} that ended in the middle and {} that reported an error and went on",
            ENDING.len(),
            GOES_ON.len()
        )),
    }
}

/// What is wrong with a build in which each of [`ENDING`]'s modules should say `says`, and each of [`GOES_ON`]'s its
/// error and its last command's answer.
fn wrong(build: &Ran, says: impl Fn(&Ending) -> &str) -> Option<String> {
    // each module's part: `✖ [3/20] Building X.Thunk (2s)` or `✔ [4/20] Built X.Healthy1 (1s)`, and what follows
    let mut parts: Vec<(&str, String)> = Vec::new();
    for l in build.text.lines() {
        let started = l.split_once("] ").and_then(|(_, what)| {
            let name = what
                .strip_prefix("Building X.")
                .or_else(|| what.strip_prefix("Built X."))?;
            name.split(' ').next()
        });
        match (started, parts.last_mut()) {
            (Some(name), _) => parts.push((name, format!("{l}\n"))),
            (None, Some((_, part))) => *part += &format!("{l}\n"),
            (None, None) => {}
        }
    }
    let of = |name: &str| parts.iter().find(|(n, _)| *n == name).map(|(_, part)| part);
    let mut wrong = Vec::new();
    // (as Lake exits when a module failed)
    if build.code != Some(1) {
        wrong.push(format!("`lake build` ended with {:?}, not 1", build.code));
    }
    let healthy: Vec<String> = (0..HEALTHY).map(|i| format!("Healthy{i}")).collect();
    let lost: Vec<&str> = healthy
        .iter()
        .map(String::as_str)
        .filter(|name| !of(name).is_some_and(|part| part.contains("] Built ")))
        .collect();
    if !lost.is_empty() {
        wrong.push(format!(
            "{} of {HEALTHY} healthy modules not built: {}",
            lost.len(),
            lost.join(", ")
        ));
    }
    for e in ENDING {
        if !of(e.name).is_some_and(|part| part.contains(says(e))) {
            wrong.push(format!("X.{} does not say \"{}\"", e.name, says(e)));
        }
    }
    for (name, _, error) in GOES_ON {
        let part = of(name).map_or("", String::as_str);
        for says in [*error, LAST] {
            if !part.contains(says) {
                wrong.push(format!("X.{name} does not say `{says}`"));
            }
        }
    }
    (!wrong.is_empty()).then(|| wrong.join("\n"))
}

/// The files: what each does, the errors in it, what follows them, and its text after [`MISSING`].
fn files() -> Vec<(&'static str, usize, Then, String)> {
    let proved = REPORTED
        .iter()
        .map(|s| format!("example : {s} := by native_decide"));
    let commands: Vec<String> = EVALUATED
        .iter()
        .map(|s| s.to_string())
        .chain(proved)
        .collect();
    let all = (
        "evaluations and the library's functions",
        commands.len(),
        Then::GoesOn,
        format!("{DEFINED}{}\n", commands.join("\n")),
    );
    let one = |&(what, text): &(&'static str, &str)| (what, 1, Then::Ends, text.to_string());
    std::iter::once(all).chain(ENDS.iter().map(one)).collect()
}

/// Each of [`files`] with stock Lean, then with `toolchain`.
fn in_a_file(toolchain: &Path, stock: &Path, dir: &Path) -> Result<String, String> {
    let files = files();
    let mut wrong = Vec::new();
    for (i, (what, errors, then, text)) in files.iter().enumerate() {
        let file = dir.join(format!("files/F{i}.lean"));
        write(
            &file,
            &format!("import Lean\n{MISSING}\n{text}#eval {LAST}\n"),
        )?;
        let lean = |tools: &Path| {
            let mut lean = tool(tools, "lean");
            lean.arg(&file).current_dir(dir);
            ran(lean)
        };
        let theirs = lean(stock)?;
        if let Some(why) = no_case(&theirs, *errors, *then) {
            wrong.push(format!("{what}: no case: {why}\n{}", theirs.text));
            continue;
        }
        let ours = lean(toolchain)?;
        if let Some(why) = differs(&theirs, &ours, *then) {
            wrong.push(format!("{what}: {why}\n{}", ours.text));
        }
    }
    if !wrong.is_empty() {
        return Err(wrong.join("\n"));
    }
    let of = |then| files.iter().filter(|f| f.2 == then).count();
    Ok(format!(
        "{} errors of a file reported as by stock Lean, {} that end it in both",
        files[0].1,
        of(Then::Ends)
    ))
}

/// Each of [`PROGRAMS`] by `lean --run`, with stock Lean, then with `toolchain`, which compiles every function at its
/// first call.
fn in_a_program(toolchain: &Path, stock: &Path, dir: &Path) -> Result<String, String> {
    let mut wrong = Vec::new();
    for (i, (what, text, error)) in PROGRAMS.iter().enumerate() {
        let file = dir.join(format!("programs/P{i}.lean"));
        write(&file, text)?;
        let run = |tools: &Path| {
            let mut lean = tool(tools, "lean");
            lean.arg("--run").arg(&file).current_dir(dir);
            lean.env("SLEAN_TUNE", "jit-threshold=1");
            ran(lean)
        };
        let theirs = run(stock)?;
        if !ended_with(&theirs, error) {
            wrong.push(format!("{what}: no case: stock Lean says\n{}", theirs.text));
            continue;
        }
        let ours = run(toolchain)?;
        if ours != theirs {
            wrong.push(format!(
                "{what}: `lean --run` not as stock Lean's, which says\n{}and slean's, with {:?},\n{}",
                theirs.text, ours.code, ours.text
            ));
        }
    }
    match wrong.is_empty() {
        true => Ok(format!(
            "{} programs that end with an error under compiled code",
            PROGRAMS.len()
        )),
        false => Err(wrong.join("\n")),
    }
}

/// Whether a program ended with `error` alone, after what it printed before.
fn ended_with(program: &Ran, error: &str) -> bool {
    let printed = program.text.starts_with("before\n") && !program.text.contains("after\n");
    program.code == Some(1) && printed && program.text.contains(error)
}

/// Why stock Lean's run of a file is no case: its errors did not happen, or something else did.
fn no_case(stock: &Ran, errors: usize, then: Then) -> Option<String> {
    let reported = stock.reported();
    let as_said = match then {
        Then::GoesOn => stock.went_on(),
        Then::Ends => stock.ended(),
    };
    if reported != errors {
        Some(format!(
            "stock Lean reports the error {reported} times, not {errors}"
        ))
    } else {
        (!as_said).then(|| format!("stock Lean does something else, with {:?}", stock.code))
    }
}

/// What is wrong with slean's run of a file, given stock Lean's.
fn differs(stock: &Ran, slean: &Ran, then: Then) -> Option<String> {
    match then {
        Then::GoesOn if slean != stock => Some(format!(
            "not as stock Lean's run, which says\n{}and slean's, with {:?},",
            stock.text, slean.code
        )),
        Then::Ends if !slean.ended() => Some(format!(
            "stock Lean's process ends there with 134; slean's run, with {:?}:",
            slean.code
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A build's output in which every healthy module is built and every other one says its error.
    fn right() -> Ran {
        let mut text = String::new();
        for i in 0..HEALTHY {
            text += &format!("✔ [{i}/31] Built X.Healthy{i} (1s)\n");
        }
        for e in ENDING {
            text += &format!("✖ [30/31] Building X.{} (1s)\nerror: {}\n", e.name, e.slean);
        }
        for (name, _, error) in GOES_ON {
            text += &format!("✖ [31/31] Building X.{name} (1s)\nerror: {error}\ninfo: {LAST}\n");
        }
        Ran {
            code: Some(1),
            text,
        }
    }

    /// spec 044 FR10: a build is wrong that ended with another code, lost a healthy module, or gave one module's
    /// error to another; `Healthy1` is not taken for `Healthy10`.
    #[test]
    fn a_build_is_right_when_only_the_ending_modules_failed() {
        let right = right();
        let of = |code, text: String| wrong(&Ran { code, text }, |e| e.slean).unwrap_or_default();
        assert_eq!(of(Some(1), right.text.clone()), "");
        assert!(of(Some(134), String::new()).contains("24 of 24 healthy modules not built"));
        assert!(of(None, right.text.clone()).contains("ended with None"));
        let lost = right
            .text
            .replace("Built X.Healthy1 ", "Building X.Healthy1 ");
        assert_eq!(
            of(Some(1), lost),
            "1 of 24 healthy modules not built: Healthy1"
        );
        let silent = right
            .text
            .replace("error: INTERNAL PANIC: out of memory\n", "");
        assert_eq!(
            of(Some(1), silent),
            "X.Size does not say \"INTERNAL PANIC: out of memory\""
        );
        let ended = right.text.replacen(&format!("info: {LAST}\n"), "", 1);
        assert_eq!(
            of(Some(1), ended),
            format!("X.{} does not say `{LAST}`", GOES_ON[0].0)
        );
        // (slean's words for a text that's no text are not stock Lean's, all others are)
        assert_eq!(
            wrong(&right, |e| e.stock).unwrap_or_default(),
            "X.Text does not say \"invalid UTF-8 string\""
        );
    }

    /// spec 035 FR34: the release gate names the archive it unpacked by a path relative to where the gate
    /// runs: the toolchain's `lake` is found though it starts in a directory of its own.
    #[cfg(unix)]
    #[test]
    fn a_relative_toolchain_s_lake_is_found() {
        let d = PathBuf::from(format!("../target/errors-alone-{}", std::process::id()));
        std::fs::create_dir_all(d.join("bin")).unwrap();
        std::fs::write(d.join("slean-profile.txt"), "release\n").unwrap();
        // (a `lake` that builds nothing and succeeds)
        std::os::unix::fs::symlink("/bin/true", d.join("bin/lake")).unwrap();
        let why = check(&d, &d, &d.join("work")).unwrap_err();
        std::fs::remove_dir_all(&d).unwrap();
        assert!(why.contains("ended with Some(0)"), "{why}");
    }

    /// A toolchain that can unwind is refused, not checked.
    #[test]
    fn a_toolchain_of_another_profile_is_refused() {
        let d = std::env::temp_dir().join(format!("slean-errors-alone-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        for profile in ["gate\n", ""] {
            std::fs::write(d.join("slean-profile.txt"), profile).unwrap();
            let why = check(&d, &d, &d.join("work")).unwrap_err();
            assert!(why.contains("can unwind"), "{why}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 015 FR29: a program is a case where stock Lean's run ends with the error after what it printed.
    #[test]
    fn a_program_is_a_case_when_the_error_ends_it() {
        let run = |code, text: String| Ran {
            code: Some(code),
            text,
        };
        assert!(ended_with(&run(1, format!("before\n{CALLED}\n")), CALLED));
        for (code, text) in [
            (0, format!("before\n{CALLED}\n")),
            (134, format!("before\n{CALLED}\n")),
            (1, format!("{CALLED}\n")),
            (1, format!("before\nafter\n{CALLED}\n")),
            (
                1,
                "before\nF.lean:3:1: error: Unknown identifier\n".to_string(),
            ),
        ] {
            assert!(
                !ended_with(&run(code, text.clone()), CALLED),
                "{code}: {text}"
            );
        }
    }

    /// spec 015 FR29: a file is a case where stock Lean's run shows its errors and does what the list says.
    #[test]
    fn a_file_is_a_case_when_its_errors_show_in_stock_lean() {
        let run = |code, text: String| Ran {
            code: Some(code),
            text,
        };
        let on = run(1, format!("F.lean:3:1: error: {CALLED}\n{LAST}\n"));
        let ended = run(134, format!("terminated: {CALLED}\n"));
        // it failed for another reason, on both sides alike
        let other = run(1, format!("error: Invalid argument name `sync`\n{LAST}\n"));
        assert!(no_case(&other, 1, Then::GoesOn).is_some());
        assert_eq!(differs(&other, &other, Then::GoesOn), None);
        for (stock, then) in [(&on, Then::GoesOn), (&ended, Then::Ends)] {
            assert_eq!(no_case(stock, 1, then), None, "{then:?}");
            assert!(no_case(stock, 2, then).is_some(), "{then:?}");
        }
        assert!(no_case(&on, 1, Then::Ends).is_some());
        assert!(no_case(&ended, 1, Then::GoesOn).is_some());
        let silent = run(137, String::new());
        for (stock, right, then) in [(&on, &on, Then::GoesOn), (&ended, &ended, Then::Ends)] {
            assert_eq!(differs(stock, right, then), None, "{then:?}");
            for slean in [&on, &ended, &silent] {
                let told = differs(stock, slean, then).is_some();
                assert_eq!(told, slean != right, "{then:?}: {slean:?}");
            }
        }
    }
}
