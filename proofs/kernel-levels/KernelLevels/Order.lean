import KernelLevels.Value

/-!
`is_norm_lt` is a total order, so `normalize`'s arguments can be put in order in one way alone: whatever `sort_by` does, it gives the list
that `sorted` gives. (With an order that isn't total, Rust's `sort_by` may end the process.)

A level's `code` is a list of numbers that tells it apart, and one level is before another exactly if its code is.
-/

namespace KernelLevels

/-- `l` with `k` successors above it as a list of numbers: its kind, its parts, and last `k`. -/
def code : Level → (k : Nat := 0) → List Nat
  | .succ p, k => code p (k + 1)
  | .zero, k => [1, k]
  | .param n, k => [5, n, k]
  | .mvar n, k => [6, n, k]
  | .max a b, k => 3 :: (code a ++ (code b ++ [k]))
  | .imax a b, k => 4 :: (code a ++ (code b ++ [k]))

/-- `code` of a level that is no successor, without the last number. -/
def baseCode : Level → List Nat
  | .succ _ => [2]
  | .zero => [1]
  | .param n => [5, n]
  | .mvar n => [6, n]
  | .max a b => 3 :: (code a ++ code b)
  | .imax a b => 4 :: (code a ++ code b)

theorem code_eq (l : Level) (k : Nat) : code l k = baseCode (toOffset l k).1 ++ [(toOffset l k).2] := by
  induction l generalizing k with
  | succ p ih => simp only [code, toOffset, ih]
  | _ => simp [code, toOffset, baseCode]

theorem toOffset_not_succ (l : Level) (k : Nat) (p : Level) : (toOffset l k).1 ≠ .succ p := by
  induction l generalizing k with
  | succ q ih => simpa only [toOffset] using ih (k + 1)
  | _ => simp [toOffset]

theorem succN_succ (l : Level) (k : Nat) : succN (.succ l) k = .succ (succN l k) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [succN, ih]; rfl

theorem succN_toOffset (l : Level) (k : Nat) : succN (toOffset l k).1 (toOffset l k).2 = succN l k := by
  induction l generalizing k with
  | succ p ih => rw [toOffset, ih]; rfl
  | _ => rfl

/-- A level is what `to_offset` says of it. -/
theorem eq_of_toOffset {a b : Level} (h : toOffset a = toOffset b) : a = b := by
  have ha := succN_toOffset a 0
  have hb := succN_toOffset b 0
  rw [h] at ha
  exact ha.symm.trans hb

theorem append_lt (p s t : List Nat) : p ++ s < p ++ t ↔ s < t := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [ih]

/-- `is_norm_lt` for two levels that aren't one, by what they are below their successors. -/
theorem isNormLt_same {a b : Level} (h : (toOffset a).1 = (toOffset b).1) :
    isNormLt a b = true ↔ (toOffset a).2 < (toOffset b).2 := by
  rw [isNormLt]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, h]

theorem isNormLt_irrefl (a : Level) : isNormLt a a = false := by rw [isNormLt]; simp

/-- `is_norm_lt` for two levels with other ends below their successors. -/
theorem isNormLt_other {a b : Level} (h : (toOffset a).1 ≠ (toOffset b).1) :
    isNormLt a b =
      if kind (toOffset a).1 != kind (toOffset b).1 then decide (kind (toOffset a).1 < kind (toOffset b).1)
      else match (toOffset a).1, (toOffset b).1 with
        | .param x, .param y | .mvar x, .mvar y => decide (x < y)
        | .max a1 b1, .max a2 b2 | .imax a1 b1, .imax a2 b2 => if a1 != a2 then isNormLt a1 a2 else isNormLt b1 b2
        | _, _ => false := by
  have hab : a ≠ b := fun e => h (by rw [e])
  rw [isNormLt]
  simp only [beq_eq_false_iff_ne.2 hab, bne_iff_ne.2 h, ite_true, Bool.false_eq_true, ite_false]
  split
  · rfl
  · split <;> simp_all

/-- One level is before another exactly if its code is, whatever comes after the codes. -/
theorem code_lt (a b : Level) (s t : List Nat) : code a ++ s < code b ++ t ↔ isNormLt a b = true ∨ a = b ∧ s < t := by
  by_cases h : (toOffset a).1 = (toOffset b).1
  · have hab : a = b ↔ (toOffset a).2 = (toOffset b).2 :=
      ⟨fun e => by rw [e], fun e => eq_of_toOffset (Prod.ext h e)⟩
    rw [isNormLt_same h, hab, code_eq a, code_eq b, h, List.append_assoc, List.append_assoc, append_lt]
    simp [List.cons_lt_cons_iff]
  · have hab : a ≠ b := fun e => h (by rw [e])
    have ha := sizeOf_toOffset a 0
    have na := toOffset_not_succ a 0
    have nb := toOffset_not_succ b 0
    rw [isNormLt_other h, code_eq a, code_eq b, or_iff_left fun e => hab e.1, List.append_assoc, List.append_assoc]
    generalize (toOffset a).2 = m at *
    generalize (toOffset b).2 = n at *
    generalize (toOffset a).1 = x at *
    generalize (toOffset b).1 = y at *
    match x, y with
    | .succ p, _ => exact absurd rfl (na p)
    | _, .succ p => exact absurd rfl (nb p)
    | .max a1 b1, .max a2 b2 | .imax a1 b1, .imax a2 b2 =>
      have iha := code_lt a1 a2 (code b1 ++ (m :: s)) (code b2 ++ (n :: t))
      have ihb := code_lt b1 b2 (m :: s) (n :: t)
      simp only [baseCode, List.cons_append, List.append_assoc, List.nil_append, List.cons_lt_cons_self, iha, ihb, kind]
      by_cases e : a1 = a2
      · subst e
        have hb : b1 ≠ b2 := fun e => h (by rw [e])
        simp [isNormLt_irrefl, hb]
      · simp [e]
    | .param n1, .param n2 | .mvar n1, .mvar n2 =>
      have : n1 ≠ n2 := fun e => h (by rw [e])
      simp [baseCode, kind, List.cons_lt_cons_iff, this]
    | .zero, .zero => exact absurd rfl h
    | .zero, .max .. | .zero, .imax .. | .zero, .param _ | .zero, .mvar _
    | .max .., .zero | .max .., .imax .. | .max .., .param _ | .max .., .mvar _
    | .imax .., .zero | .imax .., .max .. | .imax .., .param _ | .imax .., .mvar _
    | .param _, .zero | .param _, .max .. | .param _, .imax .. | .param _, .mvar _
    | .mvar _, .zero | .mvar _, .max .. | .mvar _, .imax .. | .mvar _, .param _ =>
      simp [baseCode, kind, List.cons_lt_cons_iff]
termination_by sizeOf a
decreasing_by all_goals simp only [Level.max.sizeOf_spec, Level.imax.sizeOf_spec] at ha; omega

theorem isNormLt_iff (a b : Level) : isNormLt a b = true ↔ code a < code b := by
  have := code_lt a b [] []
  simpa using this.symm

theorem code_inj {a b : Level} (h : code a = code b) : a = b := by
  have hl : ¬ code a ++ [0] < code b ++ [0] := by rw [h]; exact List.lt_irrefl _
  have h1 := code_lt a b [0] [1]
  rw [h, append_lt] at h1
  have h2 : isNormLt a b ≠ true := fun e => by
    have := (isNormLt_iff a b).1 e
    rw [h] at this
    exact List.lt_irrefl _ this
  exact ((h1.1 (by simp [List.cons_lt_cons_iff])).resolve_left h2).1

/-- `is_norm_lt` never says that each of two is before the other one. -/
theorem isNormLt_asymm {a b : Level} (h : isNormLt a b = true) : isNormLt b a = false := by
  rw [isNormLt_iff] at h
  rw [← Bool.not_eq_true, isNormLt_iff]
  exact fun h' => List.lt_irrefl _ (List.lt_trans h h')

theorem isNormLt_trans {a b c : Level} (h : isNormLt a b = true) (h' : isNormLt b c = true) : isNormLt a c = true := by
  rw [isNormLt_iff] at *
  exact List.lt_trans h h'

/-- Of two levels that aren't one, one is before the other. -/
theorem isNormLt_total {a b : Level} (h : a ≠ b) : isNormLt a b = true ∨ isNormLt b a = true := by
  rw [isNormLt_iff, isNormLt_iff]
  have hc : code a ≠ code b := fun e => h (code_inj e)
  rcases List.le_total (code a) (code b) with h | h
  · rcases List.le_iff_lt_or_eq.1 h with h | h
    · exact .inl h
    · exact absurd h hc
  · rcases List.le_iff_lt_or_eq.1 h with h | h
    · exact .inr h
    · exact absurd h.symm hc

/-- The order that `sort_by` goes by: `x` isn't after `y`. -/
def notAfter (x y : Level) : Bool := !isNormLt y x

theorem notAfter_total (a b : Level) : (notAfter a b || notAfter b a) = true := by
  simp only [notAfter, Bool.or_eq_true, Bool.not_eq_true']
  by_cases h : isNormLt b a = true
  · exact .inr (isNormLt_asymm h)
  · exact .inl (by simpa using h)

theorem notAfter_antisymm {a b : Level} (h : notAfter a b = true) (h' : notAfter b a = true) : a = b := by
  simp only [notAfter, Bool.not_eq_true'] at h h'
  by_cases e : a = b
  · exact e
  · rcases isNormLt_total e with h1 | h1 <;> simp_all

theorem notAfter_trans {a b c : Level} (h : notAfter a b = true) (h' : notAfter b c = true) : notAfter a c = true := by
  simp only [notAfter, Bool.not_eq_true'] at *
  by_cases ab : a = b
  · exact ab ▸ h'
  by_cases bc : b = c
  · exact bc ▸ h
  have h1 := (isNormLt_total ab).resolve_right (by simp [h])
  have h2 := (isNormLt_total bc).resolve_right (by simp [h'])
  exact isNormLt_asymm (isNormLt_trans h1 h2)

theorem sorted_perm (xs : List Level) : (sorted xs).Perm xs := List.mergeSort_perm xs _

theorem sorted_pairwise (xs : List Level) : (sorted xs).Pairwise fun a b => notAfter a b = true :=
  List.pairwise_mergeSort (le := notAfter) (fun _ _ _ => notAfter_trans) notAfter_total xs

/-- Whatever a sort does, if it gives the same arguments in order it gives `sorted`'s list. -/
theorem sorted_unique {xs ys : List Level} (h : ys.Perm xs) (h' : ys.Pairwise fun a b => notAfter a b = true) : ys = sorted xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => notAfter_antisymm) h' (sorted_pairwise xs) (h.trans (sorted_perm xs).symm)

end KernelLevels
