//! Step 170 (spec 035 FR51): a program that slean links runs on a machine that has no Lean, as stock Lean's does. Each program here reaches
//! something of Lean's in another way; it's copied alone into a box, a file system with nothing but the C library, and says there what
//! stock Lean's says.

use super::write;
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The programs: a name and its root module.
const PROGRAMS: &[(&str, &str)] = &[
    (
        "nothing",
        r#"def main : IO Unit := IO.println "nothing of Lean's"
"#,
    ),
    // a small part of Lean
    (
        "json",
        r#"import Lean.Data.Json
open Lean
def main (args : List String) : IO Unit := do
  let j := Json.mkObj [("args", toJson args), ("n", toJson (1.5 : Float))]
  IO.println s!"{j.compress} {(Json.parse "[1, {\"a\": null}]").toOption.map Json.pretty}"
"#,
    ),
    // what builtin attributes register, reached through their tables alone: parsers, elaborators, the recursor of a type and what the pretty
    // printer says of it. (Nothing is imported: the box has no module of Lean's.)
    (
        "elaborates",
        r#"import Lean
open Lean Elab Command
def source := "prelude
set_option pp.all true
universe u
#check Sort u
axiom A : Sort 1
axiom a : A
noncomputable def f (x : A) : A := x
#print f
#check fun (x : A) => f x
theorem t : A := b
inductive N : Type where | zero : N | succ : N → N
#print N.rec
theorem same (P : N → Prop) (n : N) (h : P n) : P n := by intro_nothing
theorem same' (P : N → Prop) (n : N) (h : P n) : P n := by exact h
#print axioms same'
"
def main : IO Unit := do
  let context := Parser.mkInputContext source "<box>"
  let (_, parser, messages) ← Parser.parseHeader context
  let state ← IO.processCommands context parser (Command.mkState (← mkEmptyEnvironment) messages {})
  for m in state.commandState.messages.toList do IO.print (← m.toString)
  IO.println s!"{(← getBuiltinAttributeNames).length}"
"#,
    ),
    // the kernel, and the interpreter asked for a name that nobody has
    (
        "evaluates",
        r#"import Lean
open Lean Meta
unsafe def main : IO Unit := do
  let env ← mkEmptyEnvironment
  let decl := Declaration.axiomDecl { name := `Here, levelParams := [], type := .sort 1, isUnsafe := false }
  match env.addDeclCore 0 0 decl none with
  | .ok env => IO.println s!"{env.contains `Here} {(env.evalConst Nat {} `nowhere).toOption}"
  | .error _ => IO.println "refused"
"#,
    ),
    // a module's file, which is stock Lean's in both boxes; its constants, the pretty printer, the unifier and the kernel on them
    (
        "reads",
        r#"import Lean
open Lean Meta
def main : IO Unit := do
  searchPathRef.set ["/modules"]
  let env ← importModules #[{ module := `Init.Prelude }] {}
  let some c := env.find? ``List.rec | IO.println "no List.rec"
  let about : MetaM (Format × Bool) := do
    let ten := mkApp2 (mkConst ``Nat.add) (mkRawNatLit 4) (mkRawNatLit 6)
    return (← ppExpr c.type, ← isDefEq ten (mkRawNatLit 10))
  let ((shown, same), _, _) ← about.toIO { fileName := "", fileMap := default } { env }
  let extend := env.addDeclCore 0 0 (.defnDecl
    { name := `four, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit 4, hints := .abbrev, safety := .safe }) none
  let extended := match extend with | .ok env => env.contains `four | .error _ => false
  IO.println s!"{env.constants.fold (fun n _ _ => n + 1) 0} constants\n{shown}\n{same} {extended}"
"#,
    ),
    // closures in a constant, an `initialize` that adds to a table of the program's own, an exported function that C calls
    (
        "keeps",
        r#"import Lean.Data.Json
import Keeps
open Lean
@[export shown] def shown (n : UInt32) : UInt32 := n * 2
@[extern "calls_shown"] opaque callsShown (n : UInt32) : UInt32
def printers : List (String × (Json → String)) := [("pretty", Json.pretty), ("compress", Json.compress)]
def main : IO Unit := do
  for (n, p) in printers do IO.println s!"{n}: {p (toJson [1, 2])}"
  IO.println s!"{callsShown 21} {(← table.get)}"
"#,
    ),
    // errors that pass Lean's code and slean's, a panic's message, and a program's own exit code
    (
        "fails",
        r#"import Lean
open Lean
def main (args : List String) : IO UInt32 := do
  try discard <| importModules #[{module := `Nowhere}] {} catch e => IO.println s!"caught: {e}"
  let n := (args.toArray.map String.length)[7]!
  let env ← mkEmptyEnvironment
  let inferred := (Meta.inferType (mkConst `nowhere)).run' {}
  let r ← ((inferred.run' { fileName := "", fileMap := default } { env }).toIO' : IO _)
  IO.println s!"{n} {match r with | .ok _ => "a type" | .error _ => "an error"}"
  return 7
"#,
    ),
];

/// What `keeps` imports, and its C.
const KEEPS: &str =
    "initialize table : IO.Ref (List Nat) ← IO.mkRef [1]\ninitialize table.modify (2 :: ·)\n";
const KEEPS_C: &str = r#"unsigned shown(unsigned);
unsigned calls_shown(unsigned n) { return shown(n) + 1; }
"#;

/// Writes the package that has the programs into `ws`.
fn package(ws: &Path) -> Result<(), String> {
    let mut lakefile = String::from("name = \"alone\"\n[[lean_lib]]\nname = \"Keeps\"\n");
    for (name, root) in PROGRAMS {
        let more = if *name == "keeps" {
            "moreLinkArgs = [\"keeps.c\"]\n"
        } else {
            ""
        };
        lakefile += &format!("[[lean_exe]]\nname = \"{name}\"\nroot = \"Root_{name}\"\n{more}");
        write(&ws.join(format!("Root_{name}.lean")), root)?;
    }
    write(&ws.join("Keeps.lean"), KEEPS)?;
    write(&ws.join("keeps.c"), KEEPS_C)?;
    write(&ws.join("lakefile.toml"), &lakefile)
}

/// A box: a directory that's to be a program's whole file system, with the C library of this machine and a module of stock Lean's.
struct OneBox {
    root: PathBuf,
}

/// What a program of slean's may ask a machine for (spec 035 FR51).
const THE_C_LIBRARYS: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libdl.so.2",
    "libpthread.so.0",
    "librt.so.1",
    "ld-linux-x86-64.so.2",
];

impl OneBox {
    fn new(root: PathBuf) -> Result<OneBox, String> {
        let _ = std::fs::remove_dir_all(&root);
        for dir in ["lib64", "tmp", "proc", "dev"] {
            let dir = root.join(dir);
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        }
        for device in ["urandom", "null"] {
            write(&root.join("dev").join(device), "")?;
        }
        for library in THE_C_LIBRARYS {
            let from = Command::new("cc")
                .arg(format!("-print-file-name={library}"))
                .output();
            let from = from.map_err(|e| format!("cc: {e}"))?;
            let from = String::from_utf8_lossy(&from.stdout).trim().to_string();
            let to = root.join("lib64").join(library);
            std::fs::copy(&from, &to).map_err(|e| format!("{from}: {e}"))?;
            // (where this machine has it, too: Debian's and Ubuntu's loader doesn't look in /lib64)
            let real = std::fs::canonicalize(&from).map_err(|e| format!("{from}: {e}"))?;
            let its = real.parent().and_then(|d| d.strip_prefix("/").ok());
            let its = root.join(its.ok_or_else(|| format!("{from}: no directory"))?);
            std::fs::create_dir_all(&its).map_err(|e| format!("{}: {e}", its.display()))?;
            std::fs::copy(&from, its.join(library)).map_err(|e| format!("{from}: {e}"))?;
        }
        // (what the program `reads`: the module of stock Lean's, on both sides)
        let library = crate::util::lean_sysroot()?.join("lib/lean/Init");
        let modules = root.join("modules/Init");
        std::fs::create_dir_all(&modules).map_err(|e| format!("{}: {e}", modules.display()))?;
        for extension in ["olean", "olean.server", "olean.private"] {
            let file = format!("Prelude.{extension}");
            let from = library.join(&file);
            std::fs::copy(&from, modules.join(&file))
                .map_err(|e| format!("{}: {e}", from.display()))?;
        }
        Ok(OneBox { root })
    }

    /// What `program` says and how it ends, with `args`, alone in the box.
    fn run(&self, program: &Path, args: &[&str]) -> Result<String, String> {
        let there = self.root.join("program");
        std::fs::copy(program, &there).map_err(|e| format!("{}: {e}", program.display()))?;
        // (a user may do so in a name space of users: no privilege is needed. Each machine has the two devices.)
        const ALONE: &str = "mount --bind /dev/urandom $0/dev/urandom && mount --bind /dev/null $0/dev/null && \
                             exec unshare --root=$0 /program \"$@\"";
        let mut run = Command::new("unshare");
        run.args(["--user", "--map-root-user", "--mount", "--pid", "--fork"]);
        run.args(["sh", "-c", ALONE]).arg(&self.root).args(args);
        // (a backtrace has addresses in it)
        run.env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("LEAN_BACKTRACE", "0");
        let ran = run.output().map_err(|e| format!("unshare: {e}"))?;
        let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok(format!("{}\n{said}", ran.status))
    }
}

/// Builds the package in `ws` with `lake`, and returns what each program says in the box.
fn said(
    ws: &Path,
    lake: &Path,
    one_box: &OneBox,
    env: &[(&str, &str)],
) -> Result<Vec<String>, String> {
    package(ws)?;
    let mut all = Vec::new();
    for (name, _) in PROGRAMS {
        let mut build = users_command(lake);
        build
            .args(["build", name])
            .envs(env.iter().copied())
            .current_dir(ws);
        let built = build
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        if !built.status.success() {
            let said = String::from_utf8_lossy(&[built.stdout, built.stderr].concat()).into_owned();
            all.push(format!("{name}: the build fails:\n{said}"));
            continue;
        }
        let program = ws.join(".lake/build/bin").join(name);
        all.push(format!("{name}: {}", one_box.run(&program, &["a", "b"])?));
    }
    Ok(all)
}

/// How the programs differ from stock Lean's, each alone in a box.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let one_box = OneBox::new(scratch.join("box"))?;
    let stock = said(
        &scratch.join("stock"),
        &super::reference_lake()?,
        &one_box,
        &[],
    )?;
    if let Some(fails) = stock
        .iter()
        .find(|s| s.contains("the build fails") || s.contains(": 127"))
    {
        return Err(format!("stock Lean: {fails}"));
    }
    let slean = said(&scratch.join("slean"), lake, &one_box, &[sysroot])?;
    let mut wrong: Vec<String> = (stock.iter().zip(&slean))
        .filter(|(a, b)| a != b)
        .map(|(a, b)| format!("{b}\nstock Lean:\n{a}"))
        .collect();
    // (positive control: a program that isn't alone doesn't start there)
    let here = std::env::current_exe().map_err(|e| e.to_string())?;
    if one_box.run(&here, &[])?.starts_with("exit status: 0") {
        wrong.push("this program, which needs a library that the box hasn't, runs there".into());
    }
    Ok(wrong)
}
