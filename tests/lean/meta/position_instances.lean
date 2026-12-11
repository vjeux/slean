import Lean
open Lean

/-!
spec 004 FR3: Lean/Data/Position.lean's private loops (`FileMap.ofString.loop`,
`FileMap.toPosition.loop` and `toColumn`) and `Position`'s instances (closed terms of closures of
their lambdas) are ported. These print slean's results, compared with Lean's.
-/

def fm : FileMap := FileMap.ofString "ab\ncdé\n\nxyz"

#eval fm.positions
#eval (List.range 14).map fun i => fm.toPosition ⟨i⟩
#eval (FileMap.ofString "").positions
#eval (FileMap.ofString "").toPosition ⟨0⟩
#eval (FileMap.ofString "one line").toPosition ⟨4⟩
#eval toString (Position.mk 3 4)
#eval format (Position.mk 3 4)
#eval toExpr (Position.mk 3 4)
#eval toTypeExpr Position
