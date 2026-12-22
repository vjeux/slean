/-!
`grind`'s ring normalization at a type in universe `max u v`: the simprocs' `getDecLevel?`
decrements a maximum whose sides both decrement (`decLevel?`), where the native `simp` declined
(spec 027 FR27).
-/
universe u v

example (α : Type (max u v)) [Lean.Grind.CommRing α] (a : α) : a ^ 0 = 1 := by grind

example (α : Type (max u v)) [Lean.Grind.CommRing α] (a b : α) : a ^ 1 * b = b * a := by grind
