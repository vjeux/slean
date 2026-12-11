import Lean
open Lean Meta

/-! ToString RecursorInfo, which the module holds as a global (spec 002 FR16), against Lean. -/

#eval show MetaM Unit from do
  IO.println (toString (← mkRecursorInfo ``Nat.rec))
  IO.println (toString (← mkRecursorInfo ``Eq.rec))
  IO.println (toString (← mkRecursorInfo ``List.rec))
