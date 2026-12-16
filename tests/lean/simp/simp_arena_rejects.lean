/-! spec 022 FR16: simp's exact rejection of candidate theorems, under `SLEAN_TUNE=simp-arena=on`
(the oracle sets it for this file). A candidate the shapes rule out skips the unifier, and every
output must stay what the unifier's failures leave: rewrites, errors, and the names of
metavariables minted afterwards. -/

axiom V : Type
axiom L : Type
axiom f : V → L → L
axiom a : V
axiom b : V
axiom c1 : V
axiom c2 : V
axiom c3 : V
axiom nil : L

-- Local hypotheses with closed left-hand sides, tried on every `f _ _` (rigidly different
-- constants), then a rewrite.
theorem local_hyps (h1 : f c1 = f c2) (h2 : f c2 = f c3) (h3 : f c3 = f a) :
    f c1 (f b nil) = f a (f b nil) := by
  simp only [*]

-- Non-linear patterns over distinct variables and over terms with different rigid heads.
example (a b c : Bool) : (a && b || b && c) = true ∨ (a || b) = (a || b) := by
  simp only [eq_self, or_true]

example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  simp only [or_self] at h

example (p q : Prop) (h : (p ∨ q) ∧ (q ∨ q)) : q := by
  simp only [or_self, and_self] at h
  exact h.2

-- The names of metavariables minted after rejected candidates.
example (p q : Prop) (h : (p ∨ q) ∧ (p ∨ p)) : True := by
  simp only [or_self] at h
  have := @id _
  trivial

-- What the shapes cannot rule out, which the unifier accepts: proofs (proof irrelevance), a
-- unit-like type (unit eta), a literal against a constructor, a reducible definition.
example (p : Prop) (h1 h2 : p) (P : p → Prop) (hP : P h1 = True) : P h2 := by
  simp only [hP]

example (u : PUnit) (P : PUnit → Prop) (h : P PUnit.unit = True) : P u := by
  simp only [h]

example (h : ∀ m : Nat, (Nat.succ m = 0) = False) : ¬ (3 = 0) := by
  simp only [h, not_false_eq_true]

@[reducible] def myId (n : Nat) : Nat := n

example (n : Nat) : myId n = n := by
  simp only [eq_self]

example (x : Nat × Nat) (P : Nat × Nat → Prop) (h : ∀ a b, P (a, b) = True) : P x := by
  simp only [h]
