import KernelLevels.Model

/-! What the small steps do to a level's value: each keeps it, whatever the parameters and metavariables stand for. -/

namespace KernelLevels

variable (ρ : Values)

theorem eval_toOffset (l : Level) (k : Nat) : (toOffset l k).1.eval ρ + (toOffset l k).2 = l.eval ρ + k := by
  induction l generalizing k with
  | succ p ih => simp only [toOffset, Level.eval, ih]; omega
  | _ => rfl

theorem eval_eq (l : Level) : l.eval ρ = (toOffset l).1.eval ρ + (toOffset l).2 := by
  have := eval_toOffset ρ l 0; omega

theorem eval_succN (l : Level) (k : Nat) : (succN l k).eval ρ = l.eval ρ + k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp only [succN, ih, Level.eval]; omega

theorem eval_explicit {l : Level} (h : isExplicit l) : l.eval ρ = explicitDepth l := by
  have e : (toOffset l).1 = .zero := by simpa [isExplicit] using h
  rw [eval_eq, e]; simp [Level.eval, explicitDepth]

theorem offset_le (l : Level) : (toOffset l).2 ≤ l.eval ρ := by rw [eval_eq]; omega

theorem eval_hasSide {l x : Level} (h : hasSide l x) : x.eval ρ ≤ l.eval ρ := by
  match l with
  | .max a b =>
    simp only [hasSide, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Level.eval]
    rcases h with rfl | rfl <;> omega
  | .zero | .succ _ | .imax .. | .param _ | .mvar _ => simp [hasSide] at h

/-- `mk_max_simp` makes the maximum. -/
theorem eval_mkMaxSimp (a b : Level) : (mkMaxSimp a b).eval ρ = max (a.eval ρ) (b.eval ρ) := by
  unfold mkMaxSimp
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [eval_explicit ρ h.1, eval_explicit ρ h.2]
    split
    · rw [eval_explicit ρ h.1]; omega
    · rw [eval_explicit ρ h.2]; omega
  split
  · rename_i h; rw [beq_iff_eq.1 h]; omega
  split
  · rename_i h; rw [beq_iff_eq.1 h]; simp [Level.eval]
  split
  · rename_i h; rw [beq_iff_eq.1 h]; simp [Level.eval]
  split
  · rename_i h; have := eval_hasSide ρ h; omega
  split
  · rename_i h; have := eval_hasSide ρ h; omega
  simp only
  split
  · rename_i h
    rw [eval_eq ρ a, eval_eq ρ b, beq_iff_eq.1 h]
    split
    · rw [eval_eq ρ a, beq_iff_eq.1 h]; omega
    · rw [eval_eq ρ b]; omega
  · rfl

/-- `is_not_zero` says so of no level that can be 0. -/
theorem isNotZero_right {l : Level} (h : isNotZero l) : 0 < l.eval ρ := by
  induction l with
  | zero | param | mvar => simp [isNotZero] at h
  | succ => simp [Level.eval]
  | max a b iha ihb =>
    simp only [isNotZero, Bool.or_eq_true] at h
    simp only [Level.eval]
    rcases h with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | imax a b _ ihb =>
    have := ihb h
    simp only [Level.eval]
    split <;> omega

/-- `normalizes_to_zero` says so of 0 alone. -/
theorem normalizesToZero_right {l : Level} (h : normalizesToZero l) : l.eval ρ = 0 := by
  induction l with
  | zero => rfl
  | param | mvar | succ => simp [normalizesToZero] at h
  | max a b iha ihb =>
    simp only [normalizesToZero, Bool.and_eq_true] at h
    simp [Level.eval, iha h.1, ihb h.2]
  | imax a b _ ihb => simp [Level.eval, ihb h]

theorem eval_imax_of_pos {a b : Level} (h : 0 < b.eval ρ) : (Level.imax a b).eval ρ = max (a.eval ρ) (b.eval ρ) := by
  simp only [Level.eval]; split <;> omega

/-- `mk_imax_simp` makes the universe of the functions from `a` to `b`. -/
theorem eval_mkIMaxSimp (a b : Level) : (mkIMaxSimp a b).eval ρ = (Level.imax a b).eval ρ := by
  unfold mkIMaxSimp
  split
  · rename_i h
    rw [eval_mkMaxSimp, eval_imax_of_pos ρ (isNotZero_right ρ h)]
  split
  · rename_i h; rw [beq_iff_eq.1 h]; simp [Level.eval]
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp only [Level.eval] <;> split <;> omega
  split
  · rename_i h; rw [beq_iff_eq.1 h]; simp only [Level.eval]; split <;> omega
  · rfl

/-- `subsumes`: the first is at least the second. -/
theorem subsumes_right {a b : Level} (h : subsumes a b) : b.eval ρ ≤ a.eval ρ := by
  simp only [subsumes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨he, hk⟩ | h
  · rw [eval_explicit ρ he]
    have := offset_le ρ a
    simp only [explicitDepth]; omega
  · exact eval_hasSide ρ h

/-- `mk_level_max_prime` makes the maximum. -/
theorem eval_mkLevelMax' (a b : Level) : (mkLevelMax' a b).eval ρ = max (a.eval ρ) (b.eval ρ) := by
  unfold mkLevelMax'
  split
  · rename_i h; rw [beq_iff_eq.1 h]; omega
  split
  · rename_i h; rw [beq_iff_eq.1 h]; simp [Level.eval]
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · simp [Level.eval]
    · have := subsumes_right ρ h; omega
  split
  · rename_i h; have := subsumes_right ρ h; omega
  split
  · rename_i h
    rw [eval_eq ρ a, eval_eq ρ b, beq_iff_eq.1 h]
    split
    · rw [eval_eq ρ a, beq_iff_eq.1 h]; omega
    · rw [eval_eq ρ b]; omega
  · rfl

/-- `mk_level_imax_prime` makes the universe of the functions from `a` to `b`. -/
theorem eval_mkLevelIMax' (a b : Level) : (mkLevelIMax' a b).eval ρ = (Level.imax a b).eval ρ := by
  unfold mkLevelIMax'
  split
  · rename_i h
    rw [eval_mkLevelMax', eval_imax_of_pos ρ (isNotZero_right ρ h)]
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> simp only [Level.eval]
    · simp
    · split <;> omega
  split
  · rename_i h; rw [beq_iff_eq.1 h]; simp only [Level.eval]; split <;> omega
  · rfl

/-- The greatest value of a list. -/
def top (xs : List Level) : Nat := xs.foldr (fun x m => max (x.eval ρ) m) 0

@[simp] theorem top_nil : top ρ [] = 0 := rfl
@[simp] theorem top_cons (x : Level) (xs : List Level) : top ρ (x :: xs) = max (x.eval ρ) (top ρ xs) := rfl

@[simp] theorem top_append (xs ys : List Level) : top ρ (xs ++ ys) = max (top ρ xs) (top ρ ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, top_cons, ih]; omega

theorem top_perm {xs ys : List Level} (h : xs.Perm ys) : top ρ xs = top ρ ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [top_cons, ih]
  | swap x y l => simp only [top_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem le_top {xs : List Level} {x : Level} (h : x ∈ xs) : x.eval ρ ≤ top ρ xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [top_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem top_le {xs : List Level} {m : Nat} (h : ∀ x ∈ xs, x.eval ρ ≤ m) : top ρ xs ≤ m := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have := h y (by simp); have := ih fun x hx => h x (by simp [hx])
    simp only [top_cons]; omega

theorem top_maxArgs (l : Level) : top ρ (maxArgs l) = l.eval ρ := by
  induction l with
  | max a b iha ihb => simp only [maxArgs, top_append, iha, ihb, Level.eval]
  | _ => simp [maxArgs]

theorem maxArgs_ne_nil (l : Level) : maxArgs l ≠ [] := by
  induction l with
  | max a b iha ihb => simp [maxArgs, iha]
  | _ => simp [maxArgs]

theorem top_flatMap {α} (xs : List α) (f : α → List Level) (g : α → Level) (h : ∀ x ∈ xs, top ρ (f x) = (g x).eval ρ) :
    top ρ (xs.flatMap f) = top ρ (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, top_append, top_cons]
    rw [h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem mkMaxList_cons (x y : Level) (ys : List Level) : mkMaxList (x :: y :: ys) = mkMaxSimp x (mkMaxList (y :: ys)) := by
  rw [mkMaxList]; simp

theorem eval_mkMaxList {xs : List Level} (h : xs ≠ []) : (mkMaxList xs).eval ρ = top ρ xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    match xs with
    | [] => simp [mkMaxList]
    | y :: ys => rw [mkMaxList_cons, eval_mkMaxSimp, ih (by simp)]; rfl

theorem top_succN {xs : List Level} (k : Nat) (h : xs ≠ []) : top ρ (xs.map (succN · k)) = top ρ xs + k := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    match xs with
    | [] => simp [eval_succN]
    | y :: ys =>
      have := ih (by simp)
      simp only [List.map_cons, top_cons, eval_succN] at *
      omega

theorem mergedFrom_ne_nil (x : Level) (xs : List Level) : mergedFrom x xs ≠ [] := by
  induction xs generalizing x with
  | nil => simp [mergedFrom]
  | cons y ys ih =>
    simp only [mergedFrom]
    split
    · split <;> exact ih _
    · simp

/-- The last loop leaves out what is below another argument with the same end. -/
theorem top_mergedFrom (x : Level) (xs : List Level) : top ρ (mergedFrom x xs) = top ρ (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [mergedFrom]
    split
    · rename_i h
      have hx := eval_eq ρ x
      have hy := eval_eq ρ y
      rw [beq_iff_eq.1 h] at hx
      split <;> rw [ih] <;> simp only [top_cons] <;> omega
    · simp only [top_cons, ih]

theorem top_merged (xs : List Level) : top ρ (merged xs) = top ρ xs := by
  match xs with
  | [] => rfl
  | x :: xs => exact top_mergedFrom ρ x xs

theorem merged_ne_nil {xs : List Level} (h : xs ≠ []) : merged xs ≠ [] := by
  match xs with
  | [] => exact absurd rfl h
  | x :: xs => exact mergedFrom_ne_nil x xs

end KernelLevels
