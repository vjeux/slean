import Lean
open Lean Meta

/-! The hand-written instances the Meta modules hold as globals (spec 002 FR16): ToString of
RecursorUnivLevelPos and TransparencyMode, ToFormat/ToExpr of DiscrTree keys, ToFormat of
instance entries and unification hints, against Lean. -/

#eval toString [RecursorUnivLevelPos.motive, .majorType 3]
#eval toString [TransparencyMode.reducible, .instances, .all, .default, .none]
#eval format [DiscrTree.Key.const `Nat.succ 1, .fvar ⟨`x⟩ 0, .lit (.natVal 7), .lit (.strVal "s"), .star, .other, .arrow, .proj `Prod 0 1]

#eval show MetaM Unit from do
  for k in [DiscrTree.Key.const `Nat.succ 1, .fvar ⟨`x⟩ 0, .lit (.natVal 7), .lit (.strVal "s"), .star, .other, .arrow, .proj `Prod 0 1] do
    IO.println s!"{← ppExpr (toExpr k)} : {← ppExpr (toTypeExpr DiscrTree.Key)}"
  let e : InstanceEntry := { keys := #[], val := mkConst ``instAddNat, priority := 100, globalName? := some ``instAddNat, attrKind := .global, synthOrder := #[] }
  IO.println s!"{format e} {format { e with globalName? := none }}"
  let h : UnificationHints := {}
  IO.println s!"[{format h}]"
