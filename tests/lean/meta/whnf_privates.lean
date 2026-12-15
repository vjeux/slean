import Lean
open Lean Meta

/-! WHNF's private cleanupNatOffsetMajor (recursor majors written as offsets) and
unfoldNestedDIte (matchers at reducible transparency with a nested `dite`) against Lean. -/

def f : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 2

def g (n : Nat) : Nat := match n with
  | 0 => 1
  | k + 1 => if _h : k < 5 then k else 0

#eval show MetaM Unit from do
  for k in [0, 1, 3] do
    let e ← mkAppM ``Nat.add #[mkNatLit 7, mkNatLit k]
    IO.println s!"{← ppExpr (← whnf (mkApp (mkConst ``f) e))}"
  let r ← withTransparency .reducible <| whnf (mkApp (mkConst ``g) (mkNatLit 3))
  IO.println s!"{← ppExpr r}"
  let r2 ← whnf (mkApp (mkConst ``g) (mkNatLit 3))
  IO.println s!"{← ppExpr r2}"

example : g 3 = 2 := by decide
example : f 4 = 8 := by decide
example (k : Nat) : f (k + 2) = f k + 4 := by simp [f]
