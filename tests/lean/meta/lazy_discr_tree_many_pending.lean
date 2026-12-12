import Lean
open Lean Elab Command

-- spec 027 FR8: one lazy discrimination tree node collecting many pending entries (600
-- theorems whose conclusions share the head `f`): `exact?` evaluates the node while matching,
-- adding each entry to the node's children in place, and finds the one that applies. Each goal
-- is asked twice, so the second `exact?` matches on the trees the first one built and cached:
-- its suggestions must be the first one's.

def f (n : Nat) : Nat := n

run_cmd do
  for i in [0:600] do
    let n := mkIdent (Name.mkSimple s!"f_eq_{i}")
    let k := Syntax.mkNumLit (toString i)
    elabCommand (← `(theorem $n : f $k = $k := rfl))

example : f 437 = 437 := by exact?

example : f 437 = 437 := by exact?

example (n : Nat) : f n = n := by exact?

example (n : Nat) : f n = n := by exact?

example (a b : Nat) : a + b = b + a := by exact?

example (a b : Nat) : a + b = b + a := by exact?
