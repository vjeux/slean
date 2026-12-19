/-!
spec 036 FR5 (Layer 2): `grind` solvers on Lean v4.35 — `CommRing` (field 11 queue),
`Order` solver (`Order.getStructId?`), `Cutsat` (`vars'`/`varMap'` reordering), and
interactive `grind => ring`.
-/

example (a b : Int) (h : a + b > 5) : (if a + b ≤ 0 then b else a) = a := by
  grind -linarith -lia (splits := 0)

theorem sum_of_n (n : Nat) : (List.range (n + 1)).sum = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ k ih => grind [List.range_succ]

example (x : Int) : (x + 1) * (x - 1) = x ^ 2 - 1 := by
  grind
