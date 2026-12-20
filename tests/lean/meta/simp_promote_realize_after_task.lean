/-!
spec 027 FR27: a native `simp` run whose custom discharger spawned a task (its journal cannot
put that task's writes back) and that then needs a constant Meta's call realizes where the engine
meets it (`pick`'s `congr_simp` theorem, its first use) has Lean realize it then, inside the run,
rather than declining for it: in a child process with `SLEAN_DEBUG=simp-native-stats`, the file
elaborates without error and no call reports a decline. (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_promote_realize_after_task_dir"

def src : String := "
import Lean
def pick (p : Prop) [Decidable p] (a b : Nat) : Nat := if p then a else b

theorem foo (n : Nat) (h : 0 < n) : n - 1 + 1 = n := Nat.sub_add_cancel h

example (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) (a b : Nat) (hb : 0 < b) :
    b - 1 + 1 + pick p a b = b + pick q a b := by
  simp (discharger := (run_tac do
      let _ ← IO.asTask (pure ())
      Lean.Elab.Tactic.liftMetaTactic fun g => do g.assumption; pure [])) only [h, foo]
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "RealizeAfterTask.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
