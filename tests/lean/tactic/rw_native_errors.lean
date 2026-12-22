/-!
spec 027 FR21: rewrites Meta fails, answered by the native question with Meta's errors: a rule
that is not an equality (a proof, and a value), a dependent motive (in `conv` mode, whose `rw`
calls `MVarId.rewrite` on a subterm), and a rule whose right-hand side has binder name hints,
which the new goal resolves.
-/

example (h : 1 < 2) : True := by
  rw [h]

example (n : Nat) : n = n := by
  rw [n]

example (n m : Nat) (h : n = m) (T : Nat → Type) (f : (k : Nat) → T k)
    (g : (k : Nat) → T k → Nat) : g n (f n) = 0 := by
  conv => lhs; arg 2; rw [h]

theorem all_eq_not_any_not' (l : List α) (p : α → Bool) :
    l.all p = !l.any fun x => binderNameHint x p (!p x) := by
  simp [binderNameHint, List.all_eq_not_any_not]

example (names : List String) : names.all (fun name => "Waldo".isPrefixOf name) = false := by
  rw [all_eq_not_any_not']
  trace_state
  sorry
