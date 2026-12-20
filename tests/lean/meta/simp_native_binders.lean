/-!
spec 027 FR27: the native `simp` answers `Simp.main` (Step 4a) for calls that try theorems under
binders (`∀`, `fun`, `simp +contextual`'s hypotheses), here answered by the engine (no shadow):
the metavariables it made under those binders, which nothing it writes reaches, are left out of
what it writes into Meta's state. Each call elaborates as stock Lean elaborates it, its proof
checked by the kernel, and the file prints what stock prints.
-/

example (xs : List Nat) : ∀ n : Nat, (xs ++ []).length + n = xs.length + n := by simp

example : (fun n : Nat => (List.replicate n 0 ++ []).length) = fun n => n := by simp

example (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ a b : Nat, f (a + b) = b + a := by
  simp [h, Nat.add_comm]

example (p q : Prop) : p → (p → q) → q := by simp +contextual

example (a b : Nat) : a = b → b + 1 = a + 1 := by simp +contextual

example (s : List Nat) : ∀ a ∈ s, a ∈ s ++ [] := by simp +contextual

theorem native_binders_thm (xs ys : List Nat) : ∀ n, (xs ++ ys ++ []).length + n = n + (xs.length + ys.length) := by
  simp [Nat.add_comm]

#check @native_binders_thm
