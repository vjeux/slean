/-!
spec 027 FR41: inferType of a theorem constant takes Meta's `getConstVal` (`findConstVal?`): an
asynchronous theorem's header signature, which the declaration the environment ends up with need
not have. `t`'s and `succ_eq`'s headers parse only up to a stray `)`, so the environment's
declarations are `sorry`'s while their signatures are the headers'. `t _ as` is then a
function expected error on that signature, not an incorrect number of universe levels, and the
`rw` reports `succ_eq n` as no equality, as stock does. The output is reference Lean's.
-/

axiom f {α : Type} : List α → List α

theorem t (a : α)  : List α) : f (a :: as) = as :=
  sorry

theorem tt {a : α} {as : List α} : f (a :: as) = as :=

  by simp [t _ as]

theorem succ_eq (n : Nat)  : Nat) : Nat.succ n = n + 1 :=
  rfl

example (n : Nat) : Nat.succ n = n + 1 := by
  rw [← succ_eq n]
