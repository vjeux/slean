import Lean

/-!
spec 036 FR5: Lean v4.37.0 moved `idbg`'s runtime support out of `Lean.Elab.Idbg` into the public
module `Lean.Idbg` (Lean/Idbg.lean), unchanged: the exact JSON codecs of names, levels and
expressions, and the deterministic port of an `idbg` site, now callable by name.
-/

open Lean Lean.Idbg

/-- Whether decoding gave back `a`. -/
def decodes [BEq α] (r : Except String α) (a : α) : Bool :=
  match r with
  | .ok b => b == a
  | .error _ => false

#eval nameToJson `a.b
#eval nameToJson (.num `x 3)
#eval decodes (nameFromJson? (nameToJson (.num (.str `x "y z") 3))) (.num (.str `x "y z") 3)
#eval levelToJson (.max (.succ .zero) (.param `u))
#eval decodes (levelFromJson? (levelToJson (.imax (.param `u) (.succ .zero))))
  (.imax (.param `u) (.succ .zero))
#eval binderInfoToJson .instImplicit
#eval literalToJson (.strVal "s")
#eval exprToJson (mkApp (mkConst ``Nat.succ [.zero]) (.lit (.natVal 1)))
-- Metadata is stripped.
#eval exprToJson (.mdata {} (.lam `x (mkConst ``Nat) (.bvar 0) .implicit))
#eval
  let e := Expr.letE `y (mkConst ``Nat) (.lit (.natVal 2)) (.proj ``Prod 0 (.bvar 0)) true
  decodes (exprFromJson? (exprToJson e)) e
#eval match exprFromJson? (Json.mkObj [("bogus", Json.null)]) with
  | .ok _ => "decoded"
  | .error msg => msg
#eval idbgPort "site"
#eval idbgPort ""
