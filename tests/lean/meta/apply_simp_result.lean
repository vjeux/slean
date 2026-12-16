/-! Simp's result application against Lean: a target simplified by a proof and definitionally,
a target closed by `True`, a hypothesis rewritten (asserted, cleared, reintroduced), a
hypothesis simplified definitionally in place, and goals closed by a hypothesis that simplifies
to `False`, by proof and definitionally. -/

example (a b : Nat) (h : a = b) : b + 0 = a := by
  simp
  trace_state
  exact h.symm

example (a b : Nat) (h : a = b) : (fun x => x) a = b := by
  dsimp only
  trace_state
  exact h

example (a : Nat) : a + 0 = a := by simp

example (a b : Nat) (h : a + 0 = b) : a = b := by
  simp at h
  trace_state
  exact h

example (a b : Nat) (h : (fun x => x) a = b) : a = b := by
  dsimp only at h
  trace_state
  exact h

example (a : Nat) (h : a + 1 = 0) : False := by
  simp at h

example (p : Prop) (h : (fun _ => False) p) : p := by
  simp only at h

example (a : Nat) (h : a ≠ a) : 1 = 2 := by
  simp at h
