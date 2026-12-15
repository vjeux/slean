import Lean
open Lean Meta

/-! throwAppTypeMismatch's messages, against Lean: an explicit and an implicit domain, the "last"
wording when the argument repeats one of `f`'s arguments, and the fallback when `f` is not a
function. -/

def showErr (x : MetaM Unit) : MetaM Unit := do
  try x catch ex => IO.println (← ex.toMessageData.toString)

#eval show MetaM Unit from do
  showErr do let _ ← throwAppTypeMismatch (α := Unit) (mkConst ``Nat.succ) (mkConst ``Bool.true)
  showErr do let _ ← throwAppTypeMismatch (α := Unit) (mkApp (mkConst ``Nat.add) (mkNatLit 1)) (mkNatLit 1)
  showErr do let _ ← throwAppTypeMismatch (α := Unit) (mkConst ``id [1]) (mkConst ``Nat)
  showErr do let _ ← throwAppTypeMismatch (α := Unit) (mkNatLit 3) (mkNatLit 4)
  showErr do check (mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true))
