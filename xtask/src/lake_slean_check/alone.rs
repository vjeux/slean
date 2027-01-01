//! Step 170 (spec 035 FR51): a program that slean links runs on a machine that has no Lean, as stock Lean's does. Each program here reaches
//! something of Lean's in another way; it's copied alone into a box, a file system with nothing but the C library, and says there what
//! stock Lean's says. Windows and macOS have no such box: there it's in an empty directory, and nothing that it's given names a toolchain.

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
    // what the program compiles itself, called so often that slean makes machine code of it: a loop that calls a closure at each step (spec 015
    // FR15). By the environment alone, since such a program has no function that an interpreter could find by a name. (Red first: that code found
    // no `lean_apply_1`, and the program ended.)
    (
        "calls",
        r#"import Lean
open Lean
unsafe def main : IO Unit := do
  searchPathRef.set ["/modules"]
  let env ← importModules #[{ module := `Init.Prelude }] {}
  let nat := mkConst ``Nat
  let list := mkApp (mkConst ``List [0]) nat
  let nn := mkForall `x .default nat nat
  -- loop (f : Nat → Nat) (i : Nat) (l : List Nat) : Nat := match l with | [] => i | x :: t => loop f (f i) t
  let binders := #[(`f, nn), (`i, nat), (`l, list)]
  let type := binders.foldr (fun (n, t) r => mkForall n .default t r) nat
  let body := mkAppN (mkConst ``List.casesOn [1, 0]) #[nat, mkLambda `l .default list nat, .bvar 0, .bvar 1,
    mkLambda `x .default nat (mkLambda `t .default list (mkApp3 (mkConst `loop) (.bvar 4) (mkApp (.bvar 4) (.bvar 3)) (.bvar 0)))]
  let value := binders.foldr (fun (n, t) r => mkLambda n .default t r) body
  let decl := Declaration.mutualDefnDecl [{ name := `loop, levelParams := [], type, value, hints := .opaque, safety := .unsafe }]
  let go : CoreM Unit := do
    addDecl decl
    compileDecl decl
    let run ← evalConst ((Nat → Nat) → Nat → List Nat → Nat) `loop
    let l := List.replicate 100 1
    let mut n := 0
    for _ in [0:20000] do n := run (· + 1) n l
    IO.println s!"{n}"
  let _ ← go.toIO { fileName := "", fileMap := default } { env }
"#,
    ),
    // and one that writes into arrays of bytes and of numbers, though it never gets there. (Up to Lean 4.34 another function copies a shared one than since,
    // and a program found none there.)
    (
        "writes",
        r#"import Lean
open Lean
unsafe def test (α ε : Type) (arr elem set : Name) (a : α) (v : ε) (size : α → Nat) : IO Unit := do
  let env ← importModules #[{ module := `Init.Data.ByteArray.Basic }, { module := `Init.Data.FloatArray.Basic }] {}
  let unit := mkConst ``Unit
  let list := mkApp (mkConst ``List [0]) unit
  let array := mkConst arr
  let args (a l : Expr) := mkAppN (mkConst `loop) #[.bvar 6, a, .bvar 4, .bvar 3, l]
  let binders := #[(`b, mkConst ``Bool), (`a, array), (`i, mkConst ``Nat), (`v, mkConst elem), (`l, list)]
  let type := binders.foldr (fun (n, t) r => mkForall n .default t r) array
  let again := mkApp4 (mkConst ``Bool.casesOn [1]) (mkLambda `b .default (mkConst ``Bool) array) (.bvar 6)
    (args (.bvar 5) (.bvar 0)) (args (mkApp3 (mkConst set) (.bvar 5) (.bvar 4) (.bvar 3)) (.bvar 0))
  let body := mkAppN (mkConst ``List.casesOn [1, 0]) #[unit, mkLambda `l .default list array, .bvar 0, .bvar 3,
    mkLambda `x .default unit (mkLambda `t .default list again)]
  let value := binders.foldr (fun (n, t) r => mkLambda n .default t r) body
  let decl := Declaration.mutualDefnDecl [{ name := `loop, levelParams := [], type, value, hints := .opaque, safety := .unsafe }]
  let go : CoreM Unit := do
    addDecl decl
    compileDecl decl
    let run ← evalConst (Bool → α → Nat → ε → List Unit → α) `loop
    let l := List.replicate 100 ()
    let mut a := a
    for _ in [0:20000] do a := run false a 0 v l
    IO.println s!"{arr}: {size a}"
  let _ ← go.toIO { fileName := "", fileMap := default } { env }
unsafe def main : IO Unit := do
  searchPathRef.set ["/modules"]
  test ByteArray UInt8 ``ByteArray ``UInt8 ``ByteArray.set! (ByteArray.mk #[1, 2, 3]) 7 ByteArray.size
  test FloatArray Float ``FloatArray ``Float ``FloatArray.set! (FloatArray.mk #[1, 2]) 7 FloatArray.size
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

/// Where the programs' sources say that the modules are which they read.
const MODULES: &str = "/modules";

/// Writes the package that has the programs into `ws`, for a box whose modules are at `modules`.
fn package(ws: &Path, modules: &str) -> Result<(), String> {
    let mut lakefile = String::from("name = \"alone\"\n[[lean_lib]]\nname = \"Keeps\"\n");
    for (name, root) in PROGRAMS {
        let more = if *name == "keeps" {
            "moreLinkArgs = [\"keeps.c\"]\n"
        } else {
            ""
        };
        lakefile += &format!("[[lean_exe]]\nname = \"{name}\"\nroot = \"Root_{name}\"\n{more}");
        let root = root.replace(MODULES, modules);
        write(&ws.join(format!("Root_{name}.lean")), &root)?;
    }
    write(&ws.join("Keeps.lean"), KEEPS)?;
    write(&ws.join("keeps.c"), KEEPS_C)?;
    write(&ws.join("lakefile.toml"), &lakefile)
}

/// A box: a directory that's to be a program's whole file system, with the C library of this machine and stock Lean's `Init`.
struct OneBox {
    root: PathBuf,
    /// Where the modules are that the programs read, stock Lean's own on both sides. (On Linux the box has them as `/modules/Init`.)
    modules: PathBuf,
}

/// What a program of slean's may ask a machine for (spec 035 FR51).
#[cfg(target_os = "linux")]
const THE_C_LIBRARYS: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libdl.so.2",
    "libpthread.so.0",
    "librt.so.1",
    "ld-linux-x86-64.so.2",
];

#[cfg(not(target_os = "linux"))]
impl OneBox {
    fn new(root: PathBuf) -> Result<OneBox, String> {
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).map_err(|e| format!("{}: {e}", root.display()))?;
        let modules = crate::util::lean_sysroot()?.join("lib").join("lean");
        Ok(OneBox { root, modules })
    }

    /// The modules' directory, as a program's source names it.
    fn modules_there(&self) -> String {
        self.modules.display().to_string().replace('\\', "/")
    }

    /// What `program` says and how it ends, with `args`, in an empty directory and with nothing in its environment but the system's own.
    fn run(&self, program: &Path, args: &[&str]) -> Result<String, String> {
        let there = self
            .root
            .join("program")
            .with_extension(std::env::consts::EXE_EXTENSION);
        std::fs::copy(program, &there).map_err(|e| format!("{}: {e}", program.display()))?;
        let mut run = Command::new(&there);
        // (a backtrace has addresses in it)
        run.args(args)
            .current_dir(&self.root)
            .env_clear()
            .env("LEAN_BACKTRACE", "0");
        // (Windows' own libraries)
        if let Some(system) = std::env::var_os("SystemRoot") {
            run.env("PATH", Path::new(&system).join("System32"))
                .env("SystemRoot", system);
        }
        let ran = run
            .output()
            .map_err(|e| format!("{}: {e}", there.display()))?;
        let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok(format!("{}\n{said}", ran.status))
    }
}

#[cfg(target_os = "linux")]
impl OneBox {
    /// The modules' directory, as a program's source names it.
    fn modules_there(&self) -> String {
        MODULES.to_string()
    }

    fn new(root: PathBuf) -> Result<OneBox, String> {
        let _ = std::fs::remove_dir_all(&root);
        for dir in ["lib64", "tmp", "proc", "dev", "modules/Init"] {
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
        let modules = crate::util::lean_sysroot()?.join("lib/lean/Init");
        Ok(OneBox { root, modules })
    }

    /// What `program` says and how it ends, with `args`, alone in the box.
    fn run(&self, program: &Path, args: &[&str]) -> Result<String, String> {
        let there = self.root.join("program");
        std::fs::copy(program, &there).map_err(|e| format!("{}: {e}", program.display()))?;
        // (a user may do so in a name space of users: no privilege is needed. Each machine has the two devices.)
        const ALONE: &str = "mount --bind /dev/urandom $0/dev/urandom && mount --bind /dev/null $0/dev/null && \
                             mount --bind \"$1\" $0/modules/Init && shift && exec unshare --root=$0 /program \"$@\"";
        let mut run = Command::new("unshare");
        run.args(["--user", "--map-root-user", "--mount", "--pid", "--fork"]);
        run.args(["sh", "-c", ALONE])
            .args([&self.root, &self.modules])
            .args(args);
        // (a backtrace has addresses in it)
        run.env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("LEAN_BACKTRACE", "0");
        let ran = run.output().map_err(|e| format!("unshare: {e}"))?;
        let said = String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned();
        Ok(format!("{}\n{said}", ran.status))
    }
}

/// Builds the package in `ws` with `lake`, and returns what each program says in the box. `alone`: whether each has to name no library of a toolchain's.
fn said(
    ws: &Path,
    lake: &Path,
    one_box: &OneBox,
    (env, alone): (&[(&str, &str)], bool),
) -> Result<Vec<String>, String> {
    package(ws, &one_box.modules_there())?;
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
        let program = program.with_extension(std::env::consts::EXE_EXTENSION);
        if alone && let Err(e) = crate::release::needs_no_library_of_leans(&program) {
            all.push(e);
            continue;
        }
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
        (&[], false),
    )?;
    if let Some(fails) = stock
        .iter()
        .find(|s| s.contains("the build fails") || s.contains(": 127"))
    {
        return Err(format!("stock Lean: {fails}"));
    }
    let slean = (&[sysroot][..], true);
    let slean = said(&scratch.join("slean"), lake, &one_box, slean)?;
    let mut wrong: Vec<String> = (stock.iter().zip(&slean))
        .filter(|(a, b)| a != b)
        .map(|(a, b)| format!("{b}\nstock Lean:\n{a}"))
        .collect();
    // (positive control: a program that isn't alone doesn't start there. Elsewhere than on Linux that's official Lean's own.)
    let another = match cfg!(target_os = "linux") {
        true => std::env::current_exe().map_err(|e| e.to_string())?,
        false => {
            let bin = crate::util::lean_sysroot()?.join("bin");
            bin.join(format!("lean{}", std::env::consts::EXE_SUFFIX))
        }
    };
    let ran = one_box.run(&another, &["--version"])?;
    if ["exit status: 0", "exit code: 0\n"]
        .iter()
        .any(|right| ran.starts_with(right))
    {
        let another = another.display();
        wrong.push(format!(
            "{another}, which needs libraries that the box hasn't, runs there"
        ));
    }
    Ok(wrong)
}
