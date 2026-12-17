import Lean
open Lean Meta DiscrTree

/-! DiscrTree.Key.format against Lean: every key kind (star, other, natural and string literals
with escapes, constants with escaped names, projections, free variables, arrows). -/

#eval show MetaM Unit from do
  let keys : List Key := [.star, .other, .lit (.natVal 42), .lit (.strVal "a\"b\n"),
    .const ``Nat.add 2, .const `«weird name» 0, .proj ``Prod 1 0, .arrow]
  for k in keys do
    IO.println (Key.format k)
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    IO.println (decide ((Key.format (.fvar x.fvarId! 0)).pretty.length > 0))
