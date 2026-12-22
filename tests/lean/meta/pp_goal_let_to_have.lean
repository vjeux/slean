import Lean
open Lean Meta

/-! ppGoal's `pushPending` (hypotheses of one type grouped, a long type nested by the goal's
indentation) and LetToHave's `Context.check` (dependent lets need checking, independent ones
become `have`s), against Lean. -/

set_option linter.unusedVariables false in
example (a b c : Nat) (h : a = b) (x y : Bool)
    (hlong : a + b + c + a + b + c + a + b + c + a + b + c + a + b + c + a + b + c = a + b + c + a + b + c + a + b + c) :
    True := by
  trace_state
  trivial

#eval show MetaM Unit from do
  let e ← Elab.Term.TermElabM.run' (Elab.Term.elabTerm (← `(let x := 1; let y := x + 1; fun (z : Fin y) => z.val + x)) none)
  let e ← instantiateMVars e
  IO.println s!"{← ppExpr (← letToHave e)}"
  let e2 ← Elab.Term.TermElabM.run' (Elab.Term.elabTerm (← `(let x := 1; x + 2)) none)
  IO.println s!"{← ppExpr (← letToHave (← instantiateMVars e2))}"
