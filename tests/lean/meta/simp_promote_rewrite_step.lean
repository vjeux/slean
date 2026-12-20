import Lean
open Lean Meta Elab Tactic

/-!
spec 027 FR27: `Simp.rewrite? e s erased tag rflOnly` over a theorem tree of a tactic's own
(`norm_cast`'s squash step does) is answered by the native engine: its `rewrite` over that tree
and erased set, past the call's theorem sets. In a child process with
`SLEAN_DEBUG=simp-native-stats`, the step is answered natively ("promoted (a step: rewrite?)").
(The reference prints no stats.)
-/

/-- Rewrites the goal's left-hand side once with `Nat.add_zero`, through `Simp.rewrite?` over a
theorem tree of the tactic's own. -/
elab "myrw" : tactic => withMainContext do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError "not an equation"
  let thms ← ({} : SimpTheorems).addConst ``Nat.add_zero
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← (Simp.rewrite? lhs thms.post thms.erased "myrw" false).run ctx
    (methods := Simp.mkDefaultMethodsCore #[])
  match r with
  | some r => logInfo m!"rewrote to {r.expr}"
  | none => logInfo m!"no rewrite"

/-- info: rewrote to a -/
#guard_msgs in
example (a : Nat) : a + 0 = a := by
  myrw
  simp

def dir : System.FilePath := "simp_promote_rewrite_step_dir"

def src : String := "
import Lean
open Lean Meta Elab Tactic

elab \"myrw\" : tactic => withMainContext do
  let some (_, lhs, _) := (← getMainTarget).eq? | throwError \"not an equation\"
  let thms ← ({} : SimpTheorems).addConst ``Nat.add_zero
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← (Simp.rewrite? lhs thms.post thms.erased \"myrw\" false).run ctx
    (methods := Simp.mkDefaultMethodsCore #[])
  if r.isNone then throwError \"no rewrite\"

example (a : Nat) : a + 0 = a := by
  myrw
  simp
"

/-- The native simp's stats on standard error (none from the reference): the lines of the calls
it did not answer, and whether it answered the `rewrite?` step. -/
def stats (err : String) : List String × Bool :=
  let ls := (err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow declined").length > 1
  (ls.filter fun l => (l.splitOn ": promoted").length == 1,
   ls.isEmpty || ls.any fun l => (l.splitOn "promoted (a step: rewrite?)").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "RewriteStep.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match stats out.stderr with
  | ([], true) => IO.println "every simp call and the rewrite? step native"
  | (ls, step) =>
    IO.println s!"step native: {step}; left to Meta:\n{String.intercalate "\n" ls}"
