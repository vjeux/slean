/-! `a_lemma_that_rewrites_every_term.lean` at the limits that every file has: stock Lean ends at the 200,000 thousand heartbeats. -/

axiom F {α : Sort u} : Nat → α
axiom l {α : Sort u} {x : α} : x = F 3

example (n : Nat) : n = 7 := by simp only [l]
