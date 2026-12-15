import Lean
open Lean Meta

/-! `ToString RecursorInfo` (RecursorInfo.lean:53) through its compiled lambda, against Lean:
the info of a plain recursor, an indexed family's, Eq's and a dependent eliminator's. -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

#eval show MetaM Unit from do
  for n in [``Nat.rec, ``Vec.rec, ``Eq.rec, ``List.recOn, ``Nat.casesOn] do
    IO.println (toString (← mkRecursorInfo n))
