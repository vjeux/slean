/-!
spec 023 FR46: the tactic behind `with` of `induction` and `cases` is run on each case before its alternative. Where it fails, what it had
said by then stays, and so does the error that it ends by: `done` says itself which goals are left, and ends by an error without words, so
that a file passed with "declaration uses `sorry`" alone. (The goals are closed with `sorry` then.)
-/
example : True := by induction 1 with done
theorem by_done (n : Nat) : n = n := by induction n with done
#print axioms by_done
example (n : Nat) : n = n := by cases n with done
example (n : Nat) : n = n := by induction n with (skip; done)
example (n : Nat) : n = n := by induction n with (constructor; done)
example (p q : Prop) (h : p ∨ q) : q ∨ p := by cases h with done
example (p q : Prop) (h : p ∨ q) : q ∨ p := by cases h with (constructor; done)
-- with alternatives behind it: each case has failed already
example (n : Nat) : n = n := by induction n with done
  | zero => rfl
  | succ n ih => rfl
example (n : Nat) : n = n := by induction n with done
  | zero => rfl
  | _ => rfl
example (n : Nat) : n = n := by cases n with
  | zero => done
  | succ n => done
-- one that says something and goes on, that says something and then fails, and that fails in its last step
example (n : Nat) : n = n := by induction n with trace "here"
example (n : Nat) : n = n := by induction n with (trace "here"; done)
example (n : Nat) : n = n := by induction n with (trace "here"; fail "there")
example (n : Nat) : n = n := by induction n with (have : 1 = 2 := by done)
example (n : Nat) : n = n := by induction n with (exact (by done))
example (n : Nat) : n = n := by induction n with (exact 5)
example (n : Nat) : n = n := by induction n with (all_goals done)
example (n : Nat) : n ≤ n + 1 := by induction n with (refine Nat.le_of_lt ?_; done)
-- no error is told where the rest is another way, nor where it's done in the end
example (n : Nat) : n = n := by first | (induction n with done) | rfl
example (n : Nat) : n = n := by induction n with (first | done | rfl)
example (n : Nat) : n = n := by induction n with (try done)
  | zero => rfl
  | succ n ih => rfl
-- with generalized variables, a principle of one's own, and more than one case at once
theorem Nat.recDiagAux {motive : Nat → Nat → Prop} (left : ∀ m, motive m 0) (right : ∀ n, motive 0 n)
    (both : ∀ m n, motive m n → motive (m + 1) (n + 1)) : (m n : Nat) → motive m n
  | m, 0 => left m
  | 0, n => right n
  | m + 1, n + 1 => both m n (recDiagAux left right both m n)
example (n m : Nat) : n + m = m + n := by
  induction n generalizing m with done
example (n m : Nat) : n + m = m + n := by
  induction n, m using Nat.recDiagAux with done
example (n m : Nat) (h : n = m) : m = n := by
  cases h with done
example (n : Nat) : n = n := by
  cases h : n with done
/-- The same where recovery is off: the error goes on to `first`. -/
macro "without_recovery " t:tacticSeq : tactic => `(tactic| first | ($t) | fail "neither")
example (n : Nat) : n = n := by without_recovery induction n with done
