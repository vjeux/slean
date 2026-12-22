import Lean
open Lean Meta Elab Tactic

/-!
spec 027 FR27: `Simp.preDefault s e` and `Simp.postDefault s e`, which a tactic's methods call
(as `ring_nf`'s and `norm_num`'s do), are answered by the native engine: the default methods'
step at `e` over the simprocs `s`, the call's discharger used. In a child process with
`SLEAN_DEBUG=simp-native-stats`, the steps are answered natively ("promoted (a default
method's step)") and no call is left to the port of Lean's simp. (The reference prints no
stats.)
-/

/-- A simp whose methods take the default steps themselves. -/
elab "mysimp" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := {
    pre := fun e => Simp.preDefault #[] e
    post := fun e => Simp.postDefault #[] e
    discharge? := fun _ => pure none }
  let (r, _) ← Simp.main (← goal.getType) ctx (methods := methods)
  let g ← applySimpResultToTarget goal (← goal.getType) r
  replaceMainGoal [g]

example (a b : Nat) (h : b = a) : a + 0 = b * 1 := by
  mysimp
  trace_state
  exact h.symm

def dir : System.FilePath := "simp_promote_default_step_dir"

def src : String := "
import Lean
open Lean Meta Elab Tactic

elab \"mysimp\" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let methods : Simp.Methods := {
    pre := fun e => Simp.preDefault #[] e
    post := fun e => Simp.postDefault #[] e
    discharge? := fun _ => pure none }
  let (r, _) ← Simp.main (← goal.getType) ctx (methods := methods)
  let g ← applySimpResultToTarget goal (← goal.getType) r
  replaceMainGoal [g]

example (a b : Nat) (h : b = a) : a + 0 = b * 1 := by
  mysimp
  exact h.symm
"

/-- The native simp's stats on standard error (none from the reference): the lines of the calls
it did not answer, and whether it answered default methods' steps. -/
def stats (err : String) : List String × Bool :=
  let ls := (err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow declined").length > 1
  (ls.filter fun l => (l.splitOn ": promoted").length == 1,
   ls.isEmpty || ls.any fun l => (l.splitOn "promoted (a default method's step)").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DefaultStep.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match stats out.stderr with
  | ([], true) => IO.println "every simp call and default step native"
  | (ls, steps) =>
    IO.println s!"steps native: {steps}; left to Meta:\n{String.intercalate "\n" ls}"
