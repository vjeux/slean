import Lean

/-!
From v4.37.0 on, the literals' simprocs cancel two equal offsets by theorems of their own
(src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean). Before, they took those for `≤`, whose proofs have the kernel
compute the offsets' difference.
-/

open Lean Meta Elab Command Term

axiom x : Nat
axiom y : Nat

/-- What the literals' simprocs make of `term`, and the theorems their proof has. -/
def ask (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← term
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  let ctx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp term ctx #[← Simp.getSimprocs]
  let theorems := match r.proof? with
    | some proof => proof.getUsedConstants.filter (`Nat.Simproc).isPrefixOf
    | none => #[]
  IO.println s!"{← ppExpr term}: {← ppExpr r.expr} by {theorems}"

#eval ask (do elabTerm (← `(x + 5 = y + 5)) none)
#eval ask (do elabTerm (← `(x + 5 = y + 7)) none)
#eval ask (do elabTerm (← `(x + 5 ≤ y + 5)) none)
#eval ask (do elabTerm (← `(x + 5 ≤ y + 7)) none)
#eval ask (do elabTerm (← `(x + 5 - 5)) none)
#eval ask (do elabTerm (← `(x + 5 - 7)) none)
#eval ask (do elabTerm (← `(x + 5 - (y + 5))) none)
#eval ask (do elabTerm (← `(x + 5 - (y + 7))) none)
