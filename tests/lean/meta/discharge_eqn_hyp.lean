import Lean
open Lean Meta

/-! Simp.dischargeEqnThmHypothesis? against Lean: an equation-theorem hypothesis closed by
unifying its equations (a constructor clash), one it cannot close, and the equation lemmas of a
definition by overlapping patterns that need it. -/

def showProof (e : Expr) : MetaM Unit := do
  match ← Simp.dischargeEqnThmHypothesis? e with
  | some p => IO.println s!"proved: {← isDefEq (← inferType p) e}"
  | none => IO.println "not proved"

#eval show MetaM Unit from do
  -- ∀ (h : Nat.succ 0 = 0), False: closed by the constructor clash
  showProof (.forallE `h (← mkEq (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero)) (mkConst ``Nat.zero)) (mkConst ``False) .default)
  -- ∀ (n : Nat) (h : n = 0), False: not closed
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    showProof (.forallE `h (← mkEq n (mkConst ``Nat.zero)) (mkConst ``False) .default)

def f : Nat → Nat
  | 0 => 1
  | n => n + 2

example : f 5 = 7 := by simp [f]
example (n : Nat) (h : n ≠ 0) : f n = n + 2 := by simp [f, h]
