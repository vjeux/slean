import Lean

/-!
A Meta-level caller recording an extra module use changes the environment through its monad's
`modifyEnv`, which at and above `MetaM` also clears `Meta.Cache` (spec 021 FR19). The linters below
are registered by structure instances whose `by` autoParams run `evalTactic`, which records the
tactic declarations' modules; were Meta's cache left stale there, the hygiene numbers of the names
elaborated after it would come out lower than Lean's. The local hygienic names are printed, sorted,
for the oracle to compare with the reference's (the reproducer of tests/pkg/code_quality_log's
`CQTest/Linters.lean`, whose `.olean` differed by them).
-/

open Lean Elab Command Linter

register_option linter.emuTest : Bool := {
  defValue := true
  descr := "enable the extra-module-use test linters"
}

/-- The identifier of a declaration command, if `stx` is one. -/
def declName? (stx : Syntax) : Option Name := do
  guard <| stx.isOfKind ``Lean.Parser.Command.declaration
  let declId ← stx.find? (·.isOfKind ``Lean.Parser.Command.declId)
  return declId[0].getId

initialize addLinter {
  name := `linter.emuTest
  run := fun stx => do
    if let some n := declName? stx then
      logCodeQualityEntryIf linter.emuTest {
        name := toString n
        source := .declaration (← getMainModule) n
        value := .scalar 1.0
      }
}

initialize
  let _ ← registerStatefulLinter (τ := Unit) (0 : Nat)
    (post := fun stx count _ _ _ => do
      let some n := declName? stx | return count
      let count := count + 1
      logCodeQualityEntryIf linter.emuTest {
        name := s!"stateful:{n}:{count}"
        source := .declaration (← getMainModule) n
        value := .scalar count.toFloat
      }
      return count)

theorem emu_omega (n : Nat) (h : n < 3) : n + 1 ≤ 3 := by omega

#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.constants.map₂.toList.map (·.1)
    |>.filter (fun n => ((toString n).splitOn "_hyg").length > 1)
    |>.map toString
  IO.println (names.toArray.qsort (· < ·))
