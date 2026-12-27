/-!
# Numbers as limbs

A big number is a list of limbs, the lowest one first, each below `β = 2^w` (`w` is 64 in the code). What such a list is as a number, and what
that is of a list that's cut or put together.
-/

namespace BigNumbers

/-- Lean's own since 4.34, with other words than `if_pos` and `if_neg`. -/
theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (ite c t e) = t := if_pos hc

theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} : (ite c t e) = e := if_neg hnc

/-- The number that limbs are, the lowest one first. -/
def value (β : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + β * value β xs

/-- Each is a limb. -/
def Limbs (β : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x < β

theorem Limbs.nil {β : Nat} : Limbs β [] := by simp [Limbs]

theorem Limbs.cons {β x : Nat} {xs : List Nat} : Limbs β (x :: xs) ↔ x < β ∧ Limbs β xs := by simp [Limbs]

theorem Limbs.append {β : Nat} {xs ys : List Nat} : Limbs β (xs ++ ys) ↔ Limbs β xs ∧ Limbs β ys := by
  simp only [Limbs, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem Limbs.take {β : Nat} {xs : List Nat} (h : Limbs β xs) (n : Nat) : Limbs β (xs.take n) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem Limbs.drop {β : Nat} {xs : List Nat} (h : Limbs β xs) (n : Nat) : Limbs β (xs.drop n) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem Limbs.zeros {β : Nat} (hβ : 0 < β) (n : Nat) : Limbs β (List.replicate n 0) := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact hβ

theorem value_append {β : Nat} (xs ys : List Nat) : value β (xs ++ ys) = value β xs + β ^ xs.length * value β ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ]; grind

theorem value_zeros {β : Nat} (n : Nat) : value β (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

theorem value_lt {β : Nat} {xs : List Nat} (h : Limbs β xs) : value β xs < β ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := Limbs.cons.1 h
    have hs := ih hs
    simp only [value, List.length_cons, Nat.pow_succ]
    have : β * (value β xs + 1) ≤ β * β ^ xs.length := Nat.mul_le_mul_left _ hs
    grind

theorem value_take_drop {β : Nat} (xs : List Nat) (n : Nat) :
    value β xs = value β (xs.take n) + β ^ (xs.take n).length * value β (xs.drop n) := by
  rw [← value_append, List.take_append_drop]

/-- `norm`, `trim`: the limbs without the zeros above the others. -/
def norm : List Nat → List Nat
  | [] => []
  | x :: xs => match norm xs with
    | [] => if x = 0 then [] else [x]
    | ys => x :: ys

theorem value_norm {β : Nat} (xs : List Nat) : value β (norm xs) = value β xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [norm]
    split
    · rename_i h
      rw [h] at ih
      simp only [value] at ih ⊢
      rw [← ih, Nat.mul_zero, Nat.add_zero]
      split
      · simp_all [value]
      · simp [value]
    · simp only [value, ih]

theorem Limbs.norm {β : Nat} {xs : List Nat} (h : Limbs β xs) : Limbs β (norm xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := Limbs.cons.1 h
    simp only [BigNumbers.norm]
    split
    · split
      · exact .nil
      · exact Limbs.cons.2 ⟨hx, .nil⟩
    · exact Limbs.cons.2 ⟨hx, ih hs⟩

/-- No zeros above the others: how a number is held (`Natural`, a big number's object). -/
def Normal (xs : List Nat) : Prop := xs.getLast? ≠ some 0

theorem norm_normal (xs : List Nat) : Normal (norm xs) := by
  induction xs with
  | nil => simp [Normal, norm]
  | cons x xs ih =>
    simp only [norm]
    split
    · split
      · simp [Normal]
      · simpa [Normal]
    · rename_i h
      simp only [Normal] at ih ⊢
      cases hy : norm xs with
      | nil => exact absurd hy h
      | cons y ys => rw [hy] at ih; simpa [List.getLast?_cons_cons] using ih

/-- A number of `n` limbs without zeros above is at least `β^(n - 1)`. -/
theorem Normal.le_value {β : Nat} {xs : List Nat} (h : Normal xs) (hx : xs ≠ []) : β ^ (xs.length - 1) ≤ value β xs := by
  obtain ⟨ys, y, rfl⟩ : ∃ ys y, xs = ys ++ [y] := ⟨_, _, (List.dropLast_concat_getLast hx).symm⟩
  have hy : y ≠ 0 := by simpa [Normal] using h
  rw [value_append]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel, value, Nat.mul_zero, Nat.add_zero]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left _ _)

/-- And the other way round: a number that isn't smaller has none. -/
theorem Normal.of_le_value {β : Nat} {xs : List Nat} (h : Limbs β xs) (le : β ^ (xs.length - 1) ≤ value β xs) : Normal xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, e⟩
  · simp [Normal]
  · rw [List.concat_eq_append] at e
    subst e
    intro e
    have : y = 0 := by simpa using e
    subst this
    have := value_lt (Limbs.append.1 h).1
    simp only [value_append, value, Nat.mul_zero, Nat.add_zero, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel] at le
    omega

end BigNumbers
