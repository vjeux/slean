import Lean
open Lean Meta

/-! The Meta call sites moved off compiled specializations, against Lean: `native_decide`
(Native's mkAuxDeclName, evalConst and declaration ranges), `evalExpr` (evalConst under
evalExprCore), the `diagnostics` report (logInfo) for Meta and simp, and simp's loop protection
(getLinterOptions). -/

example : 10 + 10 = 20 := by native_decide
example : (List.range 10).sum = 45 := by native_decide

#eval show MetaM Unit from do
  let v ← evalExpr Nat (mkConst ``Nat) (mkNatLit 41 |> mkApp (mkConst ``Nat.succ))
  IO.println v

set_option diagnostics true in
set_option diagnostics.threshold 0 in
example : (fun x : Nat => x + 0) 3 = 3 := by simp

theorem foo (n : Nat) : n = n + 0 := by simp
set_option linter.loopingSimpArgs true in
example (n : Nat) : n = n := by simp [foo]
