//! Step 179 (spec 043 FR34): a module whose own code looks into another one that its source doesn't import, or elaborates another file, isn't left as it was above an edit,
//! whichever of Lean's functions it does that by: what it finds there nobody compares.
//!
//! (Dec 30, 2026: for two days a module stayed that got at another one by `Lean.Elab.processHeader` or `Lean.Language.Lean.process`: of Lean's functions that
//! import, each said so for itself, and these didn't. And one that had `Lean.Elab.runFrontend` write a file stayed whatever it had asked for before that: the run within it took
//! its record away. After one edit such a build ended well, with a proof of `False` that rests on no axiom. And who wrote a module's file by `Lean.writeModule`
//! wasn't heard either: the file wasn't there again.)

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// How a module's code comes to what `P.X` says, which it doesn't import: the name of the way, and a function `look` that goes it.
const WAYS: [(&str, &str); 10] = [
    (
        "processHeader",
        "do
  let ctx := Parser.mkInputContext \"import P.X\\n\" \"<own>\"
  let (header, _, messages) ← Parser.parseHeader ctx
  number (← processHeader header {} messages ctx).1",
    ),
    (
        "processHeaderCore",
        "do
  let ctx := Parser.mkInputContext \"\" \"<own>\"
  number (← processHeaderCore 0 #[{ module := `P.X }] false {} {} ctx).1",
    ),
    (
        "process",
        "do
  let setup (stx : TSyntax ``Parser.Module.header) :
      Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) :=
    return .ok {
      mainModuleName := `Own, isModule := false, imports := HeaderSyntax.imports stx, opts := {}, trustLevel := 0 }
  let snap ← Language.Lean.process setup none { Parser.mkInputContext \"import P.X\\n\" \"<own>\" with }
  let some state := Language.Lean.waitForFinalCmdState? snap | throwError \"no state\"
  number state.env",
    ),
    (
        "runFrontend",
        "do
  let some env ← runFrontend \"import P.X\\n\" {} \"<own>\" `Own | throwError \"no environment\"
  number env",
    ),
    (
        "importModules",
        "do number (← importModules #[{ module := `P.X }] {} (loadExts := true))",
    ),
    (
        "importModulesCore",
        "do
  let (_, state) ← (importModulesCore #[{ module := `P.X }]).run
  number (← finalizeImport state #[{ module := `P.X }] {} 0 false false .private)",
    ),
    (
        "withImportModules",
        "do
  let some n ← withImported | throwError \"no number\"
  return n",
    ),
    (
        "readModuleData",
        "do
  let (data, _) ← readModuleData (← findOLean `P.X)
  let some n := data.constants.findSome? number? | throwError \"no number\"
  return n",
    ),
    (
        "readModuleDataPartsOfMod",
        "do
  let parts ← (parts_of : Name → IO (Array (ModuleData × CompactedRegion))) `P.X
  let some n := parts.findSome? (·.1.constants.findSome? number?) | throwError \"no number\"
  return n",
    ),
    (
        "readFile",
        "return if ((← IO.FS.readFile \"P/X.lean\").splitOn \"2\").length = 2 then 2 else 1",
    ),
];

/// What each of them begins with.
const BEGIN: &str = "\
import P.Mid
import Lean
open Lean Elab Command
unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit
def number? : ConstantInfo → Option Nat
  | .defnInfo d => if d.name == `one then d.value.rawNatLit? <|> d.value.nat? else none
  | _ => none
def number (env : Environment) : CommandElabM Nat := do
  let some n := (env.find? `one).bind number? | throwError \"no number\"
  return n
unsafe def withImportedUnsafe : IO (Option Nat) :=
  withImportModules #[{ module := `P.X }] {} fun env => return (env.find? `one).bind number?
@[implemented_by withImportedUnsafe] opaque withImported : IO (Option Nat)
elab \"parts_of\" : term => return mkConst (mkPrivateNameCore `Lean.Environment `Lean.readModuleDataPartsOfMod)
";

/// The module that goes the way, and leaves the number that it has found as `copy`.
fn looks(look: &str) -> String {
    format!(
        "{BEGIN}def look : CommandElabM Nat := {look}\nrun_cmd\n  enable\n  let n ← look\n  elabCommand (← `(def $(mkIdent `copy) : Nat := $(quote n)))\n"
    )
}

/// One that proves something of what it imports, and then has another file elaborated, which leaves a file of its own.
const WRITES: &str = "\
import Q.A
import Lean
open Lean Elab Command
unsafe def enableUnsafe : IO Unit := enableInitializersExecution
@[implemented_by enableUnsafe] opaque enable : IO Unit
theorem is_one : a = 1 := rfl
run_cmd
  enable
  discard <| runFrontend \"def x := 1\\n\" {} \"<own>\" `Own (oleanFileName? := some \"own.olean\")
";

/// One whose code writes a module's file, which has to be there again after a build.
const LEAVES: &str = "\
import P.Mid
import Lean
open Lean Elab Command
run_cmd do writeModule (← getEnv) \"left.olean\" false
";

/// What was wrong with that: both modules are right each by itself, and not together.
const WRONG: &str = "\
import Q.G
theorem wrong : False := absurd is_one (by decide)
#print axioms wrong
";

/// The workspace `dir` with the edits up to `edit`: what `P.X` says, which `lake build` doesn't know that anybody asks; one more name in `P.Mid`, which nobody asks for; and
/// what `Q.Mid` says, which `Q.G` goes by without naming it.
fn edited(dir: &Path, edit: usize) -> Result<(), String> {
    let n = edit + 1;
    let more = ["", "def nobody : Nat := 5\n"][edit];
    write(&dir.join("P/X.lean"), &format!("def one : Nat := {n}\n"))?;
    write(
        &dir.join("P/Mid.lean"),
        &format!("def mid : Nat := 1\n{more}"),
    )?;
    write(&dir.join("Q/Mid.lean"), &format!("def mid : Nat := {n}\n"))
}

fn workspace(dir: &Path) -> Result<(), String> {
    write(
        &dir.join("lakefile.toml"),
        "name = \"looks\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n[[lean_lib]]\nname = \"Q\"\nglobs = [\"Q.+\"]\n",
    )?;
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    for (n, (_, look)) in WAYS.iter().enumerate() {
        write(&dir.join(format!("P/G{n}.lean")), &looks(look))?;
        let above = format!("import P.G{n}\n#eval copy\n");
        write(&dir.join(format!("P/Y{n}.lean")), &above)?;
    }
    write(&dir.join("P/Stays.lean"), "import P.Mid\ndef stays := 3\n")?;
    write(&dir.join("P/Leaves.lean"), LEAVES)?;
    write(
        &dir.join("Q/A.lean"),
        "import Q.Mid\nnoncomputable def a : Nat := mid\n",
    )?;
    write(&dir.join("Q/G.lean"), WRITES)?;
    write(&dir.join("Q/Z.lean"), WRONG)?;
    edited(dir, 0)
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, makes of these beside stock Lake.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    // (none that stays is drawn to be built all the same)
    let own = ("SLEAN_DEBUG", "none-again");
    for (side, env) in [
        ("stock Lake", [sysroot, REFERENCE]),
        ("slean", [sysroot, own]),
    ] {
        let dir = scratch.join(side.replace(' ', "-"));
        workspace(&dir)?;
        let build = |module: &str| {
            let o = run_in(&dir, lake, &["build", module], &env)?;
            Ok::<_, String>((o.code, format!("{}{}", o.out, o.err)))
        };
        let mut is = |what: &str, module: &str, code: i32| {
            let (ended, said) = build(module)?;
            if ended != code {
                wrong.push(format!(
                    "{side}, {what}: `lake build {module}` ends with {ended}, not with {code}, and says\n{said}"
                ));
            }
            Ok::<_, String>(said)
        };
        is("at first", "P.X", 0)?;
        let first = is("at first", "P", 0)?;
        is("at first", "Q.G", 0)?;
        edited(&dir, 1)?;
        let left = dir.join("left.olean");
        let _ = std::fs::remove_file(&left);
        is("after the edits", "P.X", 0)?;
        let then = is("after the edits", "P", 0)?;
        let is_there = left.is_file();
        let of_false = is("after the edits", "Q.Z", 1)?;
        if of_false.contains("does not depend on any axioms") {
            wrong.push(format!("{side}: a proof of `False`\n{of_false}"));
        }
        for (n, (way, _)) in WAYS.iter().enumerate() {
            for (said, number) in [(&first, 1), (&then, 2)] {
                if !said.contains(&format!("info: P/Y{n}.lean:2:0: {number}")) {
                    wrong.push(format!(
                        "{side}: a module that looks into another by `{way}` doesn't have the number {number} from there\n{said}"
                    ));
                }
            }
        }
        if !is_there {
            wrong.push(format!(
                "{side}: the file that a module's code writes isn't there after the edits\n{then}"
            ));
        }
        // (On this version every module above an edit is built again: slean doesn't know how each of its Lean's tables is read, `every_table_of_lean_s_is_in_a_list`. Once it does, a module
        // that asked for nothing stays, and this line says the opposite, as on `main`.)
        if side == "slean" && !then.contains("Built P.Stays") {
            wrong.push(format!("a module above an edit stayed as it was\n{then}"));
        }
    }
    Ok(wrong)
}
