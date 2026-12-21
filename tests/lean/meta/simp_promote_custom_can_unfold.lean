/-!
spec 027 FR27: a `Simp.main` call under a custom `canUnfold` predicate (`withCanUnfoldPred`)
is answered by the native engine, whose reductions ask the predicate as Meta's do: `decide`
evaluates `myDef = 5` where the predicate lets `myDef` unfold, and leaves it where it does not.
In a child process with `SLEAN_DEBUG=simp-native-stats`, the output is the reference's and both
calls are answered natively. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_custom_can_unfold_dir"

def src : String := "
import Lean
open Lean Meta

def myDef : Nat := 5

def run (blocked : Bool) : MetaM Unit := do
  let e ← mkDecide (← mkEq (mkConst ``myDef) (mkNatLit 5))
  let ctx ← Simp.mkContext { decide := true } (simpTheorems := #[])
    (congrTheorems := ← getSimpCongrTheorems)
  let go : MetaM Simp.Result := do
    return (← Simp.main e ctx (methods := ← Simp.mkDefaultMethods)).1
  let r ← if blocked then withCanUnfoldPred (fun _ info => return info.name != ``myDef) go else go
  logInfo m!\"blocked={blocked}: {r.expr}\"

#eval run false
#eval run true
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CustomCanUnfold.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
