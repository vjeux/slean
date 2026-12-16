import Lean
open Lean

/-!
spec 036 FR5: on Lean v4.33 `Expr.foldConsts` (and `getUsedConstants`) does not visit a
projection's structure name; v4.34 does.
-/

#eval (Expr.proj ``Prod 0 (mkConst ``Nat.zero)).getUsedConstants
#eval (Expr.proj ``Prod 0 (mkConst ``Nat.zero)).foldConsts #[] fun c cs => cs.push c
