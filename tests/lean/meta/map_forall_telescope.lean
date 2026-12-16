import Lean
open Lean Meta

/-! mapForallTelescope / mapForallTelescope' against Lean: the function applied inside the
telescope of a dependent function's type, abstracted back over the binders, and with the body's
type passed. -/

#eval show MetaM Unit from do
  let f ← mkConstWithFreshMVarLevels ``List.length
  let r ← mapForallTelescope (fun e => mkAppM ``Nat.succ #[e]) f
  IO.println s!"{← ppExpr r} : {← ppExpr (← inferType r)}"
  let r ← mapForallTelescope' (fun ty e => do
    IO.println s!"body type: {← ppExpr ty}"
    mkAppM ``Prod.mk #[e, e]) (mkConst ``Nat.add)
  IO.println s!"{← ppExpr r} : {← ppExpr (← inferType r)}"
