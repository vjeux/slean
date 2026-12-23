/-! Three options of `simp` and `dsimp` that are off unless somebody sets them. -/
set_option linter.unusedVariables false
set_option pp.proofs true
theorem pos (n : Nat) : 0 < n + 1 := Nat.succ_pos n

/-! `backward.dsimp.proofs`: `dsimp` goes into proofs. -/
example (n : Nat) (g : ∀ m, 0 < m + 1 → Nat) (h : ∀ p, g n p = 0) : g n (pos (id n)) = 0 := by
  dsimp only [id]
section
set_option backward.dsimp.proofs true
example (n : Nat) (g : ∀ m, 0 < m + 1 → Nat) (h : ∀ p, g n p = 0) : g n (pos (id n)) = 0 := by
  dsimp only [id]
  trace_state
  exact h _
example (n : Nat) (g : ∀ m, 0 < m + 1 → Nat) (h : ∀ p, g n p = 0) : g n (pos (id n)) = 0 := by
  dsimp
  trace_state
  exact h _
example (n : Nat) (g : ∀ m, 0 < m + 1 → Nat) (h : g n (pos (id n)) = 0) : g n (pos n) = 0 := by
  dsimp at h
  trace_state
  exact h
example (n : Nat) (s : { m : Nat // 0 < m + 1 }) (h : s = ⟨n, pos n⟩) : s = ⟨id n, pos (id n)⟩ := by
  dsimp
  trace_state
  exact h
example (n : Nat) (g : ∀ m, 0 < m + 1 → Nat) (h : ∀ p, g n p = 0) : g n (pos (id n)) + 0 = 0 := by
  simp only [Nat.add_zero]
  trace_state
  exact h _
end

/-! `debug.tactic.simp.checkDefEqAttr`: a warning for a theorem that `dsimp` used before there was `[defeq]`. -/
def two : Nat := 2
theorem two_rfl : two = 2 := rfl
theorem two_by : two = 2 := by rfl
@[irreducible] def four : Nat := 4
theorem four_rfl : four = 4 := by with_unfolding_all rfl
theorem four_succ (n : Nat) : four + n.succ = Nat.succ (four + n) := by with_unfolding_all rfl
section
set_option debug.tactic.simp.checkDefEqAttr true
example (h : ∀ n, n = 2 → n = 3) : two = 3 := by
  dsimp only [two_rfl]
  exact h _ rfl
example : two = 3 := by dsimp only [two_by]
example : four = 3 := by dsimp only [four_rfl]
example : four = 3 := by dsimp [four_rfl]
example (x : Nat) : four + x.succ + four = 3 := by dsimp only [four_rfl, four_succ x, four_succ]
example (P : Nat → Prop) (n : Nat) (g : ∀ m, m = four → Nat) : g four rfl = n := by simp only [four_rfl]
example : four = 3 := by simp only [four_rfl]
example : four + four = 3 := by dsimp (config := { index := false }) only [four_rfl]
example (hf : four = 4) : four + four = 3 := by dsimp only [hf]
set_option backward.dsimp.useDefEqAttr false in
example : four = 3 := by dsimp only [four_rfl]
set_option backward.defeqAttrib.useBackward true in
example : four = 3 := by dsimp only [four_rfl]
end
example : four = 3 := by dsimp only [four_rfl]

/-! `debug.simp.check.have`: what `simp` makes of a chain of `have`s is type checked, here without an error. -/
set_option debug.simp.check.have true in
set_option trace.Meta.check true in
theorem checked (f : Nat → Nat) (h : ∀ n, f n = n) :
    (have x := f 1; have y := x + 0; f y) = (have z := f 1; z) := by
  simp (config := { zeta := false, zetaHave := false }) only [Nat.add_zero, h]
  rfl
#print axioms checked
