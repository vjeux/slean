import KernelLevels.Geq

/-!
What the kernel says of universe levels is right for every one of them:

- `normalize_right`: `normalize` keeps the universe that a level is, whatever its parameters and metavariables stand for;
- `form_right` (`Canonical.lean`): a level's canonical form is the universe that the level is;
- `levelEquiv_right`: where `level_equiv` says yes, the two are the same universe;
- `levelGeq_right`: where `level_geq` says yes, the first is at least the second;
- `isNotZero_right`, `normalizesToZero_right` (`Value.lean`): where these say yes, the level is never 0, or always;
- `instantiateLevel_right`: a level with values in the place of its parameters is the universe that these make of it;
- `undefParam_none`, `undefParam_some`: a level names a parameter that a list lacks exactly if `undef_param` finds one.

A "no" says nothing (as in Lean's kernel, whose steps these are): the kernel then refuses more than it had to. That `level_geq` ends for
every two levels is what Lean asks of its definition here.
-/

namespace KernelLevels

variable (ρ : Values)

theorem isExplicit_base {l : Level} (h : isExplicit l = true) : (toOffset l).1 = .zero := by simpa [isExplicit] using h

/-- The first loops leave out only what is below another argument: they're in order. -/
theorem top_fromExplicit (x : Level) (xs : List Level) (hx : isExplicit x = true)
    (h : (x :: xs).Pairwise fun a b => notAfter a b = true) : top ρ (fromExplicit x xs) = top ρ (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hxy := (List.pairwise_cons.1 h).1 y (by simp)
    have hv := eval_explicit ρ hx
    simp only [fromExplicit]
    split
    · rename_i hy
      rw [ih y hy (List.pairwise_cons.1 h).2]
      have : ¬ (toOffset y).2 < (toOffset x).2 := by
        intro hl
        have := (isNormLt_same (a := y) (b := x) (by rw [isExplicit_base hx, isExplicit_base hy])).2 hl
        simp [notAfter, this] at hxy
      have hw := eval_explicit ρ hy
      simp only [top_cons, hv, hw, explicitDepth]
      omega
    · split
      · rename_i ha
        obtain ⟨a, ha, hk⟩ := List.any_eq_true.1 ha
        have h1 := le_top ρ ha
        have h2 := offset_le ρ a
        have h3 := of_decide_eq_true hk
        rw [top_cons ρ x]
        simp only [explicitDepth] at hv
        omega
      · rfl

theorem top_fromFirst {xs : List Level} (h : xs.Pairwise fun a b => notAfter a b = true) : top ρ (fromFirst xs) = top ρ xs := by
  match xs with
  | [] => rfl
  | x :: xs =>
    simp only [fromFirst]
    split
    · rename_i hx; exact top_fromExplicit ρ x xs hx h
    · rfl

theorem argsOf_ne_nil (a b : Level) : argsOf a b ≠ [] := by
  intro e; have := length_argsOf a b; simp [e] at this

theorem sorted_ne_nil {xs : List Level} (h : xs ≠ []) : sorted xs ≠ [] := by
  intro e; have := sorted_perm xs; rw [e] at this; exact h this.symm.eq_nil

/-- `normalize` keeps the universe that a level is. -/
theorem normalize_right (l : Level) : (normalize l).eval ρ = l.eval ρ := by
  have hs := sizeOf_toOffset l 0
  have hv := eval_eq ρ l
  rw [normalize_eq]
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i a b h
    rw [h] at hs hv
    rw [eval_succN, eval_mkIMaxSimp, hv]
    simp only [Level.eval, normalize_right a, normalize_right b]
  · rename_i a b h
    rw [h] at hs hv
    have hne := fromFirst_ne_nil (sorted_ne_nil (argsOf_ne_nil a b))
    rw [eval_mkMaxList ρ (by simp [merged_ne_nil hne]), top_succN ρ _ (merged_ne_nil hne), top_merged,
      top_fromFirst ρ (sorted_pairwise _), top_perm ρ (sorted_perm _), hv]
    have h1 := top_flatMap ρ (maxArgs (.max a b)).attach (fun x => maxArgs (normalize x.1)) (·.1) fun x _ => by
      rw [top_maxArgs, normalize_right x.1]
    rw [List.attach_map_subtype_val, top_maxArgs] at h1
    simp only [argsOf, h1]
termination_by sizeOf l
decreasing_by
  all_goals have _hs := sizeOf_toOffset l 0; simp_all only [Level.imax.sizeOf_spec]
  · omega
  · omega
  · have := sizeOf_maxArgs_max x.2; omega

/-- Where `level_equiv` says yes, the two are the same universe. -/
theorem levelEquiv_right {a b : Level} (h : levelEquiv a b = true) : a.eval ρ = b.eval ρ := by
  simp only [levelEquiv, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h | h
  · rfl
  · rw [← normalize_right ρ a, h, normalize_right]
  · have := same_right ρ h; simpa only [form_right, normalize_right] using this

/-- It says the same of the two the other way round. -/
theorem levelEquiv_symm (a b : Level) : levelEquiv a b = levelEquiv b a := by
  simp only [levelEquiv, Bool.beq_comm (a := a), Bool.beq_comm (a := normalize a), same_symm (form (normalize a))]

theorem imax_le_max (a b : Level) : (Level.imax a b).eval ρ ≤ max (a.eval ρ) (b.eval ρ) := by simp only [Level.eval]; split <;> omega

/-- `level_geq_core` says yes only of a level that's at least the other one. -/
theorem levelGeqCore_right (a b : Level) (h : levelGeqCore a b = true) : b.eval ρ ≤ a.eval ρ := by
  fun_induction levelGeqCore a b with
  | case1 a b e =>
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  | case2 l1 l2 _ a b e iha ihb =>
    simp only [Bool.and_eq_true] at h
    have := iha h.1; have := ihb h.2
    simp only [normalize_right] at *
    rw [eq_of_maxOf e]; simp only [Level.eval]; omega
  | case3 l1 l2 _ _ e iha ihb =>
    split at e
    · rename_i a b e'
      have ha := iha a b e'; have hb := ihb a b e'
      simp only [normalize_right] at ha hb
      rw [eq_of_maxOf e']; simp only [Level.eval]
      simp only [Bool.or_eq_true] at e
      rcases e with e | e
      · have := ha e; omega
      · have := hb e; omega
    · simp at e
  | case4 l1 l2 _ _ _ a b e _ _ iha ihb =>
    simp only [Bool.and_eq_true] at h
    have := iha h.1; have := ihb h.2
    simp only [normalize_right] at *
    rw [eq_of_imaxOf e]; have := imax_le_max ρ a b; omega
  | case5 l1 l2 _ _ _ _ a b e _ _ ih =>
    have := ih h
    simp only [normalize_right] at this
    rw [eq_of_imaxOf e]; simp only [Level.eval]; split <;> omega
  | case6 l1 l2 _ _ _ _ _ e =>
    have h := of_decide_eq_true h
    have h1 := eval_eq ρ l1; have h2 := eval_eq ρ l2
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with e | e
    · rw [e] at h1; omega
    · rw [e] at h2; simp only [Level.eval] at h2; omega
  | case7 l1 l2 _ _ _ _ _ _ e _ _ ih =>
    have := ih h
    simp only [normalize_right] at this
    have h1 := eval_eq ρ l1; have h2 := eval_eq ρ l2
    omega
  | case8 => simp at h

/-- Where `level_geq` says yes, the first is at least the second. -/
theorem levelGeq_right {a b : Level} (h : levelGeq a b = true) : b.eval ρ ≤ a.eval ρ := by
  simp only [levelGeq, Bool.or_eq_true] at h
  rcases h with h | h
  · have := levelGeqCore_right ρ _ _ h; simpa only [normalize_right] using this
  · have := atMost_right ρ (good_form _) h; simpa only [form_right, normalize_right] using this

/-- What the parameters `ps` stand for once `ls` are in their place. -/
def Values.withParams (ρ : Values) (ps : List Nat) (ls : List Level) : Values where
  param n := match ps.findIdx? (· == n) with
    | some i => match ls[i]? with
      | some l => l.eval ρ
      | none => ρ.param n
    | none => ρ.param n
  mvar := ρ.mvar

theorem eval_noParam {l : Level} (ps : List Nat) (ls : List Level) (h : hasParam l = false) :
    l.eval (ρ.withParams ps ls) = l.eval ρ := by
  induction l with
  | zero | mvar => rfl
  | param => simp [hasParam] at h
  | succ a ih => simp only [hasParam] at h; simp only [Level.eval, ih h]
  | max a b iha ihb | imax a b iha ihb =>
    simp only [hasParam, Bool.or_eq_false_iff] at h
    simp only [Level.eval, iha h.1, ihb h.2]

/-- A level with values in the place of its parameters is the universe that these make of it. -/
theorem instantiateLevel_right (ps : List Nat) (ls : List Level) (ofMeta : Bool) (l : Level) :
    (instantiateLevel ps ls ofMeta l).eval ρ = l.eval (ρ.withParams ps ls) := by
  induction l with
  | zero | mvar => simp [instantiateLevel, hasParam, Level.eval, Values.withParams]
  | param n =>
    simp only [instantiateLevel, hasParam, Level.eval, Values.withParams]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases ps.findIdx? (· == n) with
    | none => rfl
    | some i => cases h : ls[i]? <;> simp [h, Level.eval]
  | succ a ih =>
    unfold instantiateLevel
    split
    · rename_i e; exact (eval_noParam ρ ps ls (by simpa using e)).symm
    · simp only
      split
      · rename_i e; rw [beq_iff_eq] at e; rw [e] at ih; simp only [Level.eval, ih]
      · simp only [Level.eval, ih]
  | max a b iha ihb =>
    unfold instantiateLevel
    split
    · rename_i e; exact (eval_noParam ρ ps ls (by simpa using e)).symm
    · simp only
      split
      · rw [eval_mkLevelMax', iha, ihb]; rfl
      · split
        · rename_i e
          simp only [Bool.and_eq_true, beq_iff_eq] at e
          rw [e.1.1] at iha; rw [e.1.2] at ihb
          simp only [Level.eval, iha, ihb]
        · rw [eval_mkMaxSimp, iha, ihb]; rfl
  | imax a b iha ihb =>
    unfold instantiateLevel
    split
    · rename_i e; exact (eval_noParam ρ ps ls (by simpa using e)).symm
    · simp only
      split
      · rw [eval_mkLevelIMax']; simp only [Level.eval, iha, ihb]
      · split
        · rename_i e
          simp only [Bool.and_eq_true, beq_iff_eq] at e
          rw [e.1.1] at iha; rw [e.1.2] at ihb
          simp only [Level.eval, iha, ihb]
        · rw [eval_mkIMaxSimp]; simp only [Level.eval, iha, ihb]

/-- The parameters that a level names. -/
def params : Level → List Nat
  | .zero | .mvar _ => []
  | .param n => [n]
  | .succ a => params a
  | .max a b | .imax a b => params a ++ params b

theorem params_of_hasParam {l : Level} (h : hasParam l = false) : params l = [] := by
  induction l with
  | param => simp [hasParam] at h
  | _ => simp_all [hasParam, params]

/-- `undef_param` says nothing only where every parameter of the level is one of `ps`. -/
theorem undefParam_none (ps : List Nat) (l : Level) : undefParam ps l = none ↔ ∀ n ∈ params l, n ∈ ps := by
  induction l with
  | zero | mvar => simp [undefParam, params, hasParam]
  | param n => simp [undefParam, params, hasParam]
  | succ a ih =>
    unfold undefParam
    split
    · rename_i e; simp [params_of_hasParam (by simpa using e)]
    · simpa only [params] using ih
  | max a b iha ihb | imax a b iha ihb =>
    unfold undefParam
    split
    · rename_i e; simp [params_of_hasParam (by simpa using e)]
    · have : ∀ (x y : Option Nat), (x.orElse fun _ => y) = none ↔ x = none ∧ y = none := by intro x y; cases x <;> simp
      simp only [this, iha, ihb, params, List.mem_append, or_imp, forall_and]

/-- What it says is a parameter of the level, and none of `ps`. -/
theorem undefParam_some {ps : List Nat} {l : Level} {n : Nat} (h : undefParam ps l = some n) : n ∈ params l ∧ n ∉ ps := by
  induction l with
  | zero | mvar => simp [undefParam, hasParam] at h
  | param m => simp [undefParam, hasParam] at h; simp [params, ← h.2, h.1]
  | succ a ih =>
    unfold undefParam at h
    split at h
    · simp at h
    · exact ih h
  | max a b iha ihb | imax a b iha ihb =>
    unfold undefParam at h
    split at h
    · simp at h
    · simp only [params, List.mem_append]
      cases e : undefParam ps a with
      | none => simp only [e, Option.orElse_none] at h; have := ihb h; exact ⟨.inr this.1, this.2⟩
      | some m => simp only [e, Option.orElse_some, Option.some.injEq] at h; subst h; have := iha e; exact ⟨.inl this.1, this.2⟩

end KernelLevels

#print axioms KernelLevels.normalize_right
#print axioms KernelLevels.isNotZero_right
#print axioms KernelLevels.normalizesToZero_right
#print axioms KernelLevels.form_right
#print axioms KernelLevels.levelEquiv_right
#print axioms KernelLevels.levelGeq_right
#print axioms KernelLevels.instantiateLevel_right
#print axioms KernelLevels.undefParam_none
#print axioms KernelLevels.undefParam_some
#print axioms KernelLevels.sorted_unique
