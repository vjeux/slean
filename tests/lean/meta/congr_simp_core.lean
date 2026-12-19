import Lean
open Lean Meta

/-! mkCongrSimpCore? (through mkCongrSimp?) against Lean: plain equations, casts of dependent
arguments (a proof argument depending on an equation), Decidable instances made equal by
Subsingleton.elim, the retry with casts fixed, and functions with fewer binders than kinds. -/

def showCongr (f : Expr) : MetaM Unit := do
  match ← mkCongrSimp? f with
  | some thm =>
    IO.println s!"{← ppExpr thm.type}"
    IO.println s!"  kinds: {repr thm.argKinds}"
    check thm.proof
    IO.println s!"  proof checks: {← isDefEq (← inferType thm.proof) thm.type}"
  | none => IO.println "none"

def withProof (n : Nat) (_h : n > 0) : Nat := n - 1

#eval show MetaM Unit from do
  showCongr (mkConst ``Nat.add)
  showCongr (← mkConstWithFreshMVarLevels ``ite)
  showCongr (← mkConstWithFreshMVarLevels ``dite)
  showCongr (mkConst ``withProof)
  showCongr (← mkConstWithFreshMVarLevels ``Array.getD)
  showCongr (← mkConstWithFreshMVarLevels ``Fin.mk)
  showCongr (← mkConstWithFreshMVarLevels ``decide)

example (a b : Nat) (h : a = b) (p : a > 0) : withProof a p = withProof b (h ▸ p) := by
  simp [h]
example (c d : Prop) [Decidable c] [Decidable d] (h : c = d) (x y : Nat) : (if c then x else y) = (if d then x else y) := by
  simp [h]
