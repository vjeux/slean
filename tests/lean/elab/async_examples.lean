/-!
spec 039 FR1: a Prop-typed `example`'s proof is elaborated asynchronously, as a theorem's is. Its
messages, their order, `#guard_msgs` and the examples that stay synchronous (data-typed, a type
with holes) read as Lean's do.
-/

example : 2 + 2 = 4 := rfl

example (n : Nat) : n + 0 = n := by simp

theorem t1 : 3 = 3 := rfl

example : 1 = 2 := rfl

theorem t2 (a b : Nat) : a + b = b + a := Nat.add_comm a b

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

example : 5 = 6 := by decide

/--
error: Type mismatch
  rfl
has type
  ?m.8 = ?m.8
but is expected to have type
  1 = 3
-/
#guard_msgs in
example : 1 = 3 := rfl

#guard_msgs in
example : True := trivial

example : Nat := 5

example : _ = 2 := rfl

example (xs : List Nat) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp

example : ∀ n : Nat, n = n := fun n => by exact Eq.refl n
