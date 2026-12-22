/-!
spec 027 FR21: a native `rw` or `kabstract` whose `isDefEq` meets Meta's `maxRecDepth` (here a
reducible structural recursion 200000 levels deep, unfolded at `instances` transparency by `rw`
and at `default` by `generalize`'s `kabstract`) throws Lean's exception, as Meta's does: the
question's effects are thrown before its decline is. The output is reference Lean's. Positive
control: without the effects thrown, both report the engine's decline (`the native rewrite
declined: isDefEq: too deep`, `the native kabstract declined: …`).
-/

@[reducible] def h : Nat → Nat
  | 0 => 0
  | n + 1 => h n

def g (n : Nat) : Nat := n + 1

theorem g0 : g 0 = 1 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100 in
example : g (h 200000) = 1 := by
  rw [g0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100 in
example : g (h 200000) = 1 := by
  generalize hx : g 0 = x
  sorry
