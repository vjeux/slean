import Lean
open Lean

/-! spec 001 FR5: comparing two equal terms charges the heartbeats one structural walk counts
(each shared node pair once per comparison), however many times the terms were compared before.
slean's memo of equal pairs charged a recorded pair's whole walk at each meeting and recorded walks
that included such charges: a term built in rounds, each round shared twice by the next (as
unfolded hash rounds are), ran out of heartbeats after a few comparisons. -/

/-- `t (k+1) = k (t k) (t k)` (the literal `k` applied) over the leaf `#0`, from objects of its own
(an `IO` action: each run builds its own copy). -/
def rounds (n : Nat) : IO Expr := do
  let mut t := mkBVar 0
  for k in [0:n] do
    t := mkApp2 (mkNatLit k) t t
  return t

/-- The heartbeats one `a == b` charges. -/
def charged (a b : Expr) : IO Nat := do
  let h0 ← IO.getNumHeartbeats
  unless a == b do throw <| IO.userError "the two terms differ"
  let h1 ← IO.getNumHeartbeats
  return h1 - h0

#eval show IO Unit from do
  let a ← rounds 600
  let b ← rounds 600
  if ptrEq a b then throw <| IO.userError "one object"
  let first ← charged a b
  IO.println s!"the first comparison walks every round: {decide (first ≥ 600)}"
  for i in [0:8] do
    let again ← charged a b
    IO.println s!"comparison {i + 2} charges at most the first one: {decide (again ≤ first)}"
