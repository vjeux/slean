import Lean
open Lean Meta Elab Tactic

/-!
spec 027 FR27: a `Simp.dsimp` call Lean's code makes in a `SimpM` of its own (a tactic's, a
simproc's, from a closure the native simp runs or not) is answered by the native engine, as
`Simp.dsimpMain`'s calls are; the port of Lean's simp keeps only its own loop's `dsimp`s. In a
child process with `SLEAN_DEBUG=simp-native-stats`, the call is answered natively. (The
reference prints no stats.)
-/

/-- A tactic whose own `SimpM` calls `Simp.dsimp` on its goal. -/
elab "mydsimp" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let t ← goal.getType
  let (t', _) ← (Simp.dsimp t).run ctx (methods := Simp.mkDefaultMethodsCore #[])
  replaceMainGoal [← goal.replaceTargetDefEq t']

example (a : Nat) (h : a = 3) : (fun x => x + 0) a = 3 := by
  mydsimp
  trace_state
  exact h

def dir : System.FilePath := "simp_promote_dsimp_from_code_dir"

def src : String := "
import Lean
open Lean Meta Elab Tactic

elab \"mydsimp\" : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let t ← goal.getType
  let (t', _) ← (Simp.dsimp t).run ctx (methods := Simp.mkDefaultMethodsCore #[])
  replaceMainGoal [← goal.replaceTargetDefEq t']

example (a : Nat) (h : a = 3) : (fun x => x + 0) a = 3 := by
  mydsimp
  exact h

example : (fun x => x + 0) 1 = 1 := by simp
"

/-- The number of calls a stats line counts as answered natively. -/
def promotedCount (l : String) : Nat :=
  if (l.splitOn ": promoted").length > 1 then
    match l.splitOn "simp-shadow declined " with
    | [_, rest] => ((rest.splitOn ":").head!).toNat?.getD 0
    | _ => 0
  else 0

/-- The native simp's stats on standard error (none from the reference): the lines of the calls
it did not answer, and whether it answered both calls (the tactic's `dsimp` and the `simp`). -/
def stats (err : String) : List String × Bool :=
  let ls := (err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow declined").length > 1
  let promoted := ls.foldl (fun n l => n + promotedCount l) 0
  (ls.filter fun l => (l.splitOn ": promoted").length == 1, ls.isEmpty || promoted == 2)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "DsimpFromCode.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match stats out.stderr with
  | ([], true) => IO.println "both calls native"
  | (ls, native) =>
    IO.println s!"native: {native}; left to Meta:\n{String.intercalate "\n" ls}"
