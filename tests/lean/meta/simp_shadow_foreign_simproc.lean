/-!
spec 027 FR27: the native `simp` (Step 4a) hands a simproc it does not implement to Lean: the term
goes over to the simproc's closure, run in the `SimpM` the call answers for, and its step comes
back (a `Simproc`'s `.done` without a proof and `.visit` with one, a `DSimproc`'s `.done`, a term
under a binder that does not mention it). A file elaborated in a child process with
`SLEAN_DEBUG=simp-native-stats` answers every call natively, none declined, and none the engine declines. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_shadow_foreign_simproc_dir"

def src : String := "
import Lean
open Lean Meta Simp

def foo (n : Nat) : Nat := n + 1

simproc reduceFoo (foo _) := fun e => do
  let_expr foo a ← e | return .continue
  let some n := a.rawNatLit? <|> a.nat? | return .continue
  return .done { expr := mkNatLit (n + 1) }

example : foo 3 = 4 := by simp

def bar (n : Nat) : Nat := n * 2

theorem bar_eq (n : Nat) : bar n = n * 2 := rfl

simproc reduceBar (bar _) := fun e => do
  let_expr bar a ← e | return .continue
  return .visit { expr := mkNatMul a (mkNatLit 2), proof? := some (mkApp (mkConst ``bar_eq) a) }

example (y : Nat) (h : y * 2 = 6) : bar y = 6 := by simp [h]

def baz (n : Nat) : Nat := n

dsimproc reduceBaz (baz _) := fun e => do
  let_expr baz a ← e | return .continue
  return .done a

example (y : Nat) : baz y = y := by simp

example : (fun x : Nat => foo 3 + x) = (fun x => 4 + x) := by simp
"

/-- The native simp's stats on standard error (none from the reference): the calls it
declined. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ForeignSimproc.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
