import Lean

/-!
spec 027 FR28: `{ .. : T }` elaborates against `T` alone (`expandStructInstExpectedType` makes it
`({ .. } : T)`). The expected type is not unified with `T`: that is left to whoever asked for the
term. Info trees are off, as where a term is elaborated by a program.
-/
open Lean Elab Meta Term

structure Pt where
  x : Nat
  y : Nat

def elabUnder (src : String) : TermElabM Unit := do
  enableInfoTree false
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term src
  let ty ← mkFreshTypeMVar
  let e ← elabTerm stx (some ty)
  let ty ← instantiateMVars ty
  logInfo m!"{e}, expected type {if ty.isMVar then m!"not assigned" else m!"{ty}"}"

run_elab elabUnder "{ x := 1, y := 2 : Pt }"
run_elab elabUnder "{ x := Nat.succ 1, y := 2 : Pt }"
run_elab elabUnder "({ x := 1, y := 2 } : Pt)"
-- An argument's type is unified with the parameter's.
run_elab elabUnder "id { x := 1, y := 2 : Pt }"
