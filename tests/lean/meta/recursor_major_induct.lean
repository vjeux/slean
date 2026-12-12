import Lean
open Lean

/-! `RecursorVal.getMajorInduct` and its `go` (Declaration.lean:382), against Lean: the major
premise's inductive type for recursors of plain, parameterized, indexed and mutual/nested
inductive types, and their major indices. -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop where
  | succ : Even n → Odd (n + 1)
end

inductive Tree where
  | node : List Tree → Tree

#eval show CoreM Unit from do
  for n in [``Nat.rec, ``List.rec, ``Eq.rec, ``Vec.rec, ``Even.rec, ``Odd.rec, ``Tree.rec,
      ``Tree.rec_1, ``Acc.rec, ``Prod.rec] do
    let .recInfo v ← getConstInfo n | throwError "not a recursor"
    IO.println s!"{n}: {v.getMajorIdx} {v.getMajorInduct}"
