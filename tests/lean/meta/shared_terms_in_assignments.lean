/-! Goals with a term of 2^40 nodes that shares its parts, 40 deep (spec 023 FR53): `d (d (… x))` unfolded by `simp`,
which goes over each part once. Assigning a metavariable, `intro`, `revert` and `cases` must too. The assignment of
`?f` in `?f x y = g (d (d (… x))) y` asks whether `y` occurs in `g (d (d (… x)))`, to drop it: that walk went over the
term as a tree, and never ended. -/
set_option linter.unusedVariables false

def d (n : Nat) : Nat := n + n
@[reducible] def dd (n : Nat) : Nat := d (d (d (d (d (d (d (d n)))))))
macro "D" x:term:max : term => `(dd (dd (dd (dd (dd $x)))))

example (g : Nat → Nat → Nat) : ∃ f : Nat → Nat → Nat, ∀ x y, f x y = g (D x) y := by
  simp only [dd, d]
  exact ⟨_, fun x y => rfl⟩
example (g : Nat → Nat → Nat → Nat) : ∃ f : Nat → Nat → Nat → Nat, ∀ x y z, f x y z = g (D x) y z := by
  simp only [dd, d]
  exact ⟨_, fun x y z => rfl⟩
example (g : Nat → Nat → Nat) : ∃ f : Nat → Nat → Nat, ∀ x, f x = fun y => g (D x) y := by
  simp only [dd, d]
  exact ⟨_, fun x => rfl⟩
example : ∃ f : Nat → Nat → Nat, ∀ x y, f x y = D x := by
  simp only [dd, d]
  exact ⟨_, fun x y => rfl⟩
example : ∀ x : Nat, ∀ y z : Nat, y = z → D x = z ∨ True := by
  simp only [dd, d]
  intro x y z h
  rw [← h]
  exact .inr trivial
example (x y : Nat) (h : D x = y) : True := by
  simp only [dd, d] at h
  revert h
  revert y
  intro y h
  trivial
example (x y : Nat) (h : D x = y ∨ y = y) : True := by
  simp only [dd, d] at h
  cases h with
  | inl h => subst h; trivial
  | inr h => trivial
example (x y : Nat) (h : D x = y) : True := by
  simp only [dd, d] at h
  induction y generalizing x with
  | zero => trivial
  | succ n ih => trivial
