import KernelLevels.Order

/-! `normalize` makes no level larger, by a size of which each part of a level has less than the whole. So `level_geq` ends (`Geq.lean`). -/

namespace KernelLevels

/-- The number of `max` and `imax`. -/
def nodes : Level → Nat
  | .zero | .param _ | .mvar _ => 0
  | .succ l => nodes l
  | .max a b | .imax a b => nodes a + nodes b + 1

def isSucc : Level → Bool
  | .succ _ => true
  | _ => false

def size (l : Level) : Nat := 2 * nodes l + if isSucc l then 1 else 0

theorem size_le (l : Level) : size l ≤ 2 * nodes l + 1 := by unfold size; split <;> omega
theorem le_size (l : Level) : 2 * nodes l ≤ size l := by unfold size; omega

theorem nodes_toOffset (l : Level) (k : Nat) : nodes (toOffset l k).1 = nodes l := by
  induction l generalizing k with
  | succ p ih => simp only [toOffset, ih, nodes]
  | _ => rfl

theorem isSucc_toOffset (l : Level) (k : Nat) : isSucc (toOffset l k).1 = false := by
  have := toOffset_not_succ l k
  generalize (toOffset l k).1 = x at *
  cases x <;> simp_all [isSucc]

theorem isSucc_of_offset {l : Level} (h : 0 < (toOffset l).2) : isSucc l = true := by
  cases l <;> simp_all [isSucc, toOffset]

theorem offset_of_isSucc {l : Level} (h : isSucc l = false) : toOffset l = (l, 0) := by
  cases l <;> simp_all [isSucc, toOffset]

theorem nodes_succN (l : Level) (k : Nat) : nodes (succN l k) = nodes l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [succN, ih]; rfl

/-- The size of a list as the arguments of a `max`: that many nodes, and one. -/
def count (xs : List Level) : Nat := (xs.map fun x => nodes x + 1).sum

@[simp] theorem count_nil : count [] = 0 := rfl
@[simp] theorem count_cons (x : Level) (xs : List Level) : count (x :: xs) = nodes x + 1 + count xs := rfl
@[simp] theorem count_append (xs ys : List Level) : count (xs ++ ys) = count xs + count ys := by simp [count]

theorem count_perm {xs ys : List Level} (h : xs.Perm ys) : count xs = count ys := (h.map _).sum_nat

theorem count_mem {xs : List Level} {x : Level} (h : x ∈ xs) : nodes x + xs.length ≤ count xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    have hl : ys.length ≤ count ys := by
      clear ih h
      induction ys with
      | nil => simp
      | cons z zs ih => simp only [List.length_cons, count_cons]; omega
    simp only [List.length_cons, count_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem count_maxArgs (l : Level) : count (maxArgs l) = nodes l + 1 := by
  induction l with
  | max a b iha ihb => simp only [maxArgs, count_append, iha, ihb, nodes]; omega
  | _ => simp [maxArgs, nodes]

theorem length_maxArgs (l : Level) : 1 ≤ (maxArgs l).length := by
  have := maxArgs_ne_nil l
  cases h : maxArgs l with
  | nil => exact absurd h this
  | cons => simp

theorem mkMaxSimp_cases (a b : Level) : mkMaxSimp a b = a ∨ mkMaxSimp a b = b ∨ mkMaxSimp a b = .max a b := by
  unfold mkMaxSimp
  dsimp only
  repeat' split
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem mkIMaxSimp_cases (a b : Level) :
    mkIMaxSimp a b = a ∨ mkIMaxSimp a b = b ∨ mkIMaxSimp a b = .max a b ∨ mkIMaxSimp a b = .imax a b := by
  unfold mkIMaxSimp
  split
  · rcases mkMaxSimp_cases a b with h | h | h <;> simp [h]
  · repeat' split
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inr rfl))

/-- `mk_max_list` gives one of the arguments, or a `max` with no more nodes than theirs. -/
theorem mkMaxList_cases {xs : List Level} (h : xs ≠ []) :
    mkMaxList xs ∈ xs ∨ isSucc (mkMaxList xs) = false ∧ nodes (mkMaxList xs) + 1 ≤ count xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    match xs with
    | [] => simp [mkMaxList]
    | y :: ys =>
      have ih := ih (by simp)
      rw [mkMaxList_cons]
      generalize mkMaxList (y :: ys) = r at *
      have hr : nodes r + 1 ≤ count (y :: ys) := by
        rcases ih with h | h
        · have := count_mem h; simp only [List.length_cons] at this; omega
        · exact h.2
      rcases mkMaxSimp_cases x r with e | e | e
      · rw [e]; simp
      · rw [e, count_cons]
        rcases ih with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨h.1, by omega⟩
      · rw [e, count_cons]
        exact .inr ⟨rfl, by simp only [nodes]; omega⟩

theorem mem_fromExplicit {x a : Level} {xs : List Level} (h : a ∈ fromExplicit x xs) : a ∈ x :: xs := by
  induction xs generalizing x with
  | nil => exact h
  | cons y ys ih =>
    simp only [fromExplicit] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · split at h
      · exact List.mem_cons_of_mem _ h
      · exact h

theorem mem_fromFirst {a : Level} {xs : List Level} (h : a ∈ fromFirst xs) : a ∈ xs := by
  match xs with
  | [] => exact h
  | x :: xs =>
    simp only [fromFirst] at h
    split at h
    · exact mem_fromExplicit h
    · exact h

theorem count_fromExplicit (x : Level) (xs : List Level) : count (fromExplicit x xs) ≤ count (x :: xs) := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [fromExplicit]
    split
    · have := ih y; simp only [count_cons] at *; omega
    · split <;> simp only [count_cons] <;> omega

theorem count_fromFirst (xs : List Level) : count (fromFirst xs) ≤ count xs := by
  match xs with
  | [] => exact Nat.le_refl _
  | x :: xs =>
    simp only [fromFirst]
    split
    · exact count_fromExplicit x xs
    · exact Nat.le_refl _

theorem fromFirst_ne_nil {xs : List Level} (h : xs ≠ []) : fromFirst xs ≠ [] := by
  have he : ∀ x xs, fromExplicit x xs ≠ [] := by
    intro x xs
    induction xs generalizing x with
    | nil => simp [fromExplicit]
    | cons y ys ih => simp only [fromExplicit]; split; exact ih y; split <;> simp
  match xs with
  | [] => exact absurd rfl h
  | x :: xs => simp only [fromFirst]; split; exact he x xs; simp

theorem mem_mergedFrom {x a : Level} {xs : List Level} (h : a ∈ mergedFrom x xs) : a ∈ x :: xs := by
  induction xs generalizing x with
  | nil => exact h
  | cons y ys ih =>
    simp only [mergedFrom] at h
    split at h
    · split at h
      · exact List.mem_cons_of_mem _ (ih h)
      · rcases List.mem_cons.1 (ih h) with rfl | h
        · simp
        · simp [h]
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem mem_merged {a : Level} {xs : List Level} (h : a ∈ merged xs) : a ∈ xs := by
  match xs with
  | [] => exact h
  | x :: xs => exact mem_mergedFrom h

theorem count_mergedFrom (x : Level) (xs : List Level) : count (mergedFrom x xs) ≤ count (x :: xs) := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [mergedFrom]
    split
    · split
      · have := ih y; simp only [count_cons] at *; omega
      · have := ih x; simp only [count_cons] at *; omega
    · have := ih y; simp only [count_cons] at *; omega

theorem count_merged (xs : List Level) : count (merged xs) ≤ count xs := by
  match xs with
  | [] => exact Nat.le_refl _
  | x :: xs => exact count_mergedFrom x xs

theorem count_succN (xs : List Level) (k : Nat) : count (xs.map (succN · k)) = count xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, count_cons, nodes_succN, ih]

theorem count_flatMap {α} (xs : List α) (f : α → List Level) (g : α → Level) (h : ∀ x ∈ xs, count (f x) ≤ nodes (g x) + 1) :
    count (xs.flatMap f) ≤ count (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [List.flatMap_cons, List.map_cons, count_append, count_cons]; omega

theorem length_flatMap_ge {α} (xs : List α) (f : α → List Level) (h : ∀ x ∈ xs, 1 ≤ (f x).length) :
    xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- The arguments that `normalize` puts in order, of the level `max a b`. -/
def argsOf (a b : Level) : List Level := (maxArgs (.max a b)).attach.flatMap fun x => maxArgs (normalize x.1)

/-- `normalize`, by what is below the successors. -/
theorem normalize_eq (l : Level) : normalize l = match (toOffset l).1 with
    | .succ _ | .zero | .param _ | .mvar _ => l
    | .imax a b => succN (mkIMaxSimp (normalize a) (normalize b)) (toOffset l).2
    | .max a b => mkMaxList ((merged (fromFirst (sorted (argsOf a b)))).map (succN · (toOffset l).2)) := by
  rw [normalize]
  split <;> rename_i h <;> rw [h]
  rfl

theorem length_argsOf (a b : Level) : 2 ≤ (argsOf a b).length := by
  have h1 := length_flatMap_ge (maxArgs (.max a b)).attach (fun x => maxArgs (normalize x.1)) fun x _ => length_maxArgs _
  have h2 := length_maxArgs a
  have h3 := length_maxArgs b
  simp only [List.length_attach, maxArgs, List.length_append] at h1
  simp only [argsOf, maxArgs]
  omega

/-- `normalize` makes no level larger. -/
theorem normalize_le (l : Level) : nodes (normalize l) ≤ nodes l ∧ size (normalize l) ≤ size l := by
  have hs := sizeOf_toOffset l 0
  have hn := nodes_toOffset l 0
  have hz := le_size l
  rw [normalize_eq]
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rename_i a b h
    rw [h] at hs hn
    have ha := (normalize_le a).1
    have hb := (normalize_le b).1
    generalize normalize a = a' at *
    generalize normalize b = b' at *
    simp only [nodes] at hn
    have hc := mkIMaxSimp_cases a' b'
    have hm : nodes (mkIMaxSimp a' b') ≤ nodes l := by
      rcases hc with e | e | e | e <;> rw [e] <;> (try simp only [nodes]) <;> omega
    refine ⟨by rw [nodes_succN]; exact hm, ?_⟩
    rcases Nat.eq_zero_or_pos (toOffset l).2 with hk | hk
    · rw [hk, succN]
      rcases hc with e | e | e | e <;> rw [e]
      · have := size_le a'; omega
      · have := size_le b'; omega
      · simp only [size, nodes, isSucc]; simp; omega
      · simp only [size, nodes, isSucc]; simp; omega
    · have h1 := size_le (succN (mkIMaxSimp a' b') (toOffset l).2)
      have h2 : size l = 2 * nodes l + 1 := by rw [size, isSucc_of_offset hk]; rfl
      rw [nodes_succN] at h1
      omega
  · rename_i a b h
    rw [h] at hs hn
    have hc : count (argsOf a b) ≤ nodes a + nodes b + 2 := by
      have h1 := count_flatMap (maxArgs (.max a b)).attach (fun x => maxArgs (normalize x.1)) (·.1) fun x _ => by
        rw [count_maxArgs]
        have := (normalize_le x.1).1
        omega
      have h2 := count_maxArgs (.max a b)
      rw [List.attach_map_subtype_val] at h1
      simp only [nodes] at h2
      simp only [argsOf]
      omega
    have hl := length_argsOf a b
    have hp := sorted_perm (argsOf a b)
    simp only [nodes] at hn
    generalize argsOf a b = args at *
    have hne : args ≠ [] := by intro e; simp [e] at hl
    have hne' : sorted args ≠ [] := by
      intro e; rw [e] at hp; exact hne hp.symm.eq_nil
    have h1 := count_perm hp
    have h2 := count_fromFirst (sorted args)
    have h3 := count_merged (fromFirst (sorted args))
    have hr := mkMaxList_cases (xs := (merged (fromFirst (sorted args))).map (succN · (toOffset l).2))
      (by simp [merged_ne_nil (fromFirst_ne_nil hne')])
    rw [count_succN] at hr
    rcases hr with hr | ⟨hr, hr'⟩
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 hr
      have hx := hp.subset (mem_fromFirst (mem_merged hx))
      have := count_mem hx
      rw [← e]
      have := size_le (succN x (toOffset l).2)
      rw [nodes_succN] at *
      omega
    · generalize mkMaxList _ = r at *
      have : size r = 2 * nodes r := by simp [size, hr]
      omega
termination_by sizeOf l
decreasing_by
  all_goals have _hs := sizeOf_toOffset l 0; simp_all only [Level.imax.sizeOf_spec]
  · omega
  · omega
  · have := sizeOf_maxArgs_max x.2; omega

end KernelLevels
