/-!
spec 027 FR58: a tactic's `by omega` is an open metavariable until the end, and what a later step sees of it depends on which
values `instantiateMVars` has saved. slean saved more than Lean, so both proofs, from the collection Left to Solve
(`perf-kernel`), failed at a line that stock Lean accepts.
-/
/-- `match e : x with` replaces `x` in the hypotheses about it only where the types that come out are right. The type of
`h0` holds an open proof, so `hx` stays `f x = y`. `have q := h0` had filled the proof in, `hx` became `f ⟨0, _⟩ = y`, and
`rw` found no `x`. -/
theorem match_after_a_use (f : Fin 5 → Fin 5) (x y : Fin 5) (hx : f x = y) : True := by
  by_cases h0 : f ⟨0, by omega⟩ = y
  · trivial
  · have q := h0
    match e : x with
    | ⟨0, _⟩ => rw [e] at hx; trivial
    | ⟨n + 1, _⟩ => trivial

/-- `simp only [Nat.mul_comm]` orders `a u` and `a v` by the values of `u` and `v`, with their open proofs. `have k` had
filled in the one of `u`, and the order turned around. -/
theorem order_of_let_variables (n : Nat) (hn : 2 ≤ n) (a : Fin n → Nat) (h : ∀ u v, a v * a u = 5) : True := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have k : u = ⟨0, by omega⟩ := rfl
  have h := h u v
  simp only [Nat.mul_comm] at h
  have : a u * a v = 5 := h
  trivial

#print axioms match_after_a_use
#print axioms order_of_let_variables
