/-!
spec 023 FR55: grind's commutative ring module builds the messages of its `trace_goal[…]` and
`trace[…]` calls only when the trace class is enabled. Both are `doElem` macros, expanded before the
do-notation lifts nested actions, so a `(← c.denoteExpr)` or `(← mkEq a b)` in a message lands
inside the macro's `if (← isTracingEnabledFor cls)` branch. The ported `EqCnstr` once ran those
actions before the check: denoting a polynomial synthesizes the ring's operator instances, which
changes what later elaboration sees, and this declaration's `.olean` came out different
(Mathlib's `Mathlib.Tactic.Translate.Reorder`, whose `decomposePerm` this is).
-/

abbrev Permutation := List {l : List Nat // 2 ≤ l.length}

def decomposePerm {n} (map : Vector (Option (Fin n)) n) : Permutation := Id.run do
  let mut map := map
  let mut perm := []
  for h : i in *...n do
    let mut some j := map[i] | continue
    if i = j then continue
    let mut cycle := ⟨[i, j], by grind⟩
    repeat do
      let some j' := map[j] | return []
      map := map.set! j none
      if j' = i then break
      j := j'
      cycle := ⟨cycle.1 ++ [j.val], by grind⟩
    perm := cycle :: perm
  return perm
