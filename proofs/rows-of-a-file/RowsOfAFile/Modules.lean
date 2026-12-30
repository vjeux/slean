import RowsOfAFile.OpenWritten

/-!
# Modules: whose a constant is, and what a module's official files say

`module_of`, `function`, `parts` and `is_said_once` of `read.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## `partition` -/

/-- `partition`: the first of the numbers from `from_` to `to` for which `is` doesn't hold; it holds for all before that one. -/
def partition (is : Nat → Out Bool) (from_ to : Nat) : Out Nat :=
  if from_ < to then do
    let holds ← is (from_ + (to - from_) / 2)
    if holds = true then partition is (from_ + (to - from_) / 2 + 1) to else partition is from_ (from_ + (to - from_) / 2)
  else ok from_
termination_by to - from_
decreasing_by all_goals omega

theorem partition_is {is : Nat → Out Bool} {from_ to k : Nat} (h : ∀ i, from_ ≤ i → i < to → is i = ok (decide (i < k))) (h1 : from_ ≤ k) (h2 : k ≤ to) : partition is from_ to = ok k := by
  induction hn : to - from_ using Nat.strongRecOn generalizing from_ to with
  | _ n ih =>
    rw [partition]
    split
    · next lt =>
      rw [h _ (by omega) (by omega)]
      simp only [ok_then, decide_eq_true_eq]
      split
      · exact ih _ (by omega) (fun i a b => h i (by omega) b) (by omega) h2 rfl
      · exact ih _ (by omega) (fun i a b => h i a (by omega)) h1 (by omega) rfl
    · congr 1; omega

/-- Whatever `is` says, it says so of the one before the number that's given back: that one was asked. -/
theorem partition_ok {is : Nat → Out Bool} {from_ to : Nat} (h : ∀ i, i < to → Calm (is i)) : Calm (partition is from_ to) ∧ ∀ k, partition is from_ to = ok k → from_ ≤ k ∧ k ≤ max from_ to ∧ (k = from_ ∨ is (k - 1) = ok true) := by
  induction hn : to - from_ using Nat.strongRecOn generalizing from_ to with
  | _ n ih =>
    rw [partition]
    split
    · next lt =>
      cases e : is (from_ + (to - from_) / 2) with
      | no => exact ⟨nofun, nofun⟩
      | panics => exact absurd e (h _ (by omega))
      | ok b =>
        simp only [ok_then]
        split
        · next b1 =>
          obtain ⟨c, k⟩ := ih _ (by omega) (from_ := from_ + (to - from_) / 2 + 1) (to := to) h rfl
          refine ⟨c, fun x hx => ?_⟩
          obtain ⟨k1, k2, k3⟩ := k x hx
          refine ⟨by omega, by omega, .inr ?_⟩
          rcases k3 with g | g
          · rw [g, Nat.add_sub_cancel, e, b1]
          · exact g
        · obtain ⟨c, k⟩ := ih _ (by omega) (from_ := from_) (to := from_ + (to - from_) / 2) (fun i hi => h i (by omega)) rfl
          refine ⟨c, fun x hx => ?_⟩
          obtain ⟨k1, k2, k3⟩ := k x hx
          exact ⟨k1, by omega, k3⟩
    · exact ⟨nofun, fun k hk => by cases hk; exact ⟨Nat.le_refl _, by omega, .inl rfl⟩⟩

/-! ## `partition_near` -/

/-- The loop upwards in `partition_near`: `is` holds of `last`, which is one below `from`, and the step is `2 ^ k`. Given back are `from` and `to`. -/
def upFrom (is : Nat → Out Bool) (n last k : Nat) : Out (Nat × Nat) :=
  if last + 1 < n then do
    let holds ← is (min (last + 2 ^ k) (n - 1))
    if holds = true then upFrom is n (min (last + 2 ^ k) (n - 1)) (k + 1) else ok (last + 1, min (last + 2 ^ k) (n - 1))
  else ok (last + 1, n)
termination_by n - last
decreasing_by have := Nat.two_pow_pos k; omega

/-- The loop downwards: `is` doesn't hold of `to`, if there's such a number. -/
def downFrom (is : Nat → Out Bool) (to k : Nat) : Out (Nat × Nat) :=
  if 0 < to then do
    let holds ← is (to - 2 ^ k)
    if holds = true then ok (to - 2 ^ k + 1, to) else downFrom is (to - 2 ^ k) (k + 1)
  else ok (0, 0)
termination_by to
decreasing_by have := Nat.two_pow_pos k; omega

/-- `partition_near`: the first of the numbers below `n` for which `is` doesn't hold, looked for from `near` on. -/
def partitionNear (is : Nat → Out Bool) (n near : Nat) : Out Nat := do
  let ends ← (if min near n < n then do
      let holds ← is (min near n)
      if holds = true then upFrom is n (min near n) 0 else downFrom is (min near n) 0
    else downFrom is (min near n) 0)
  let k ← partition (fun i => is (ends.1 + i)) 0 (ends.2 - ends.1)
  ok (ends.1 + k)

theorem upFrom_is {is : Nat → Out Bool} {n k last r : Nat} (h : ∀ i, i < n → is i = ok (decide (i < k))) (h1 : last < k) (h2 : k ≤ n) : ∃ a b, upFrom is n last r = ok (a, b) ∧ a ≤ k ∧ k ≤ b ∧ b ≤ n := by
  induction hn : n - last using Nat.strongRecOn generalizing last r with
  | _ m ih =>
    have := Nat.two_pow_pos r
    rw [upFrom]
    split
    · rw [h _ (by omega)]
      simp only [ok_then, decide_eq_true_eq]
      split
      · next lt => exact ih _ (by omega) lt rfl
      · exact ⟨_, _, rfl, by omega, by omega, by omega⟩
    · exact ⟨_, _, rfl, by omega, by omega, by omega⟩
theorem downFrom_is {is : Nat → Out Bool} {n k to r : Nat} (h : ∀ i, i < n → is i = ok (decide (i < k))) (h1 : k ≤ to) (h2 : to ≤ n) : ∃ a b, downFrom is to r = ok (a, b) ∧ a ≤ k ∧ k ≤ b ∧ b ≤ n := by
  induction to using Nat.strongRecOn generalizing r with
  | _ to ih =>
    have := Nat.two_pow_pos r
    rw [downFrom]
    split
    · rw [h _ (by omega)]
      simp only [ok_then, decide_eq_true_eq]
      split
      · exact ⟨_, _, rfl, by omega, by omega, by omega⟩
      · exact ih _ (by omega) (by omega) (by omega)
    · exact ⟨_, _, rfl, by omega, by omega, by omega⟩

/-- **Wherever it begins, it finds the same.** -/
theorem partitionNear_is {is : Nat → Out Bool} {n k : Nat} (near : Nat) (h : ∀ i, i < n → is i = ok (decide (i < k))) (hk : k ≤ n) : partitionNear is n near = ok k := by
  have ends : ∃ a b, (if min near n < n then do
      let holds ← is (min near n)
      if holds = true then upFrom is n (min near n) 0 else downFrom is (min near n) 0
    else downFrom is (min near n) 0) = ok (a, b) ∧ a ≤ k ∧ k ≤ b ∧ b ≤ n := by
    split
    · next lt =>
      rw [h _ lt]
      simp only [ok_then, decide_eq_true_eq]
      split
      · next lt' => exact upFrom_is h lt' hk
      · exact downFrom_is h (by omega) (by omega)
    · exact downFrom_is h (by omega) (by omega)
  obtain ⟨a, b, e, h1, h2, h3⟩ := ends
  unfold partitionNear
  rw [e]
  simp only [ok_then]
  rw [partition_is (k := k - a) (fun i _ hi => by rw [h _ (by omega)]; congr 1; simp; omega) (Nat.zero_le _) (by omega)]
  simp only [ok_then]
  congr 1; omega

theorem upFrom_ok {is : Nat → Out Bool} {n last r : Nat} (h : ∀ i, i < n → Calm (is i)) (lt : last < n) : Calm (upFrom is n last r) ∧ ∀ a b, upFrom is n last r = ok (a, b) → a ≤ b ∧ b ≤ n := by
  induction hn : n - last using Nat.strongRecOn generalizing last r with
  | _ m ih =>
    have := Nat.two_pow_pos r
    rw [upFrom]
    split
    · cases e : is (min (last + 2 ^ r) (n - 1)) with
      | no => exact ⟨nofun, nofun⟩
      | panics => exact absurd e (h _ (by omega))
      | ok holds =>
        simp only [ok_then]
        split
        · exact ih _ (by omega) (by omega) rfl
        · exact ⟨nofun, fun a b h => by cases h; omega⟩
    · exact ⟨nofun, fun a b h => by cases h; omega⟩
theorem downFrom_ok {is : Nat → Out Bool} {n to r : Nat} (h : ∀ i, i < n → Calm (is i)) (le : to ≤ n) : Calm (downFrom is to r) ∧ ∀ a b, downFrom is to r = ok (a, b) → a ≤ b ∧ b ≤ n := by
  induction to using Nat.strongRecOn generalizing r with
  | _ to ih =>
    have := Nat.two_pow_pos r
    rw [downFrom]
    split
    · cases e : is (to - 2 ^ r) with
      | no => exact ⟨nofun, nofun⟩
      | panics => exact absurd e (h _ (by omega))
      | ok holds =>
        simp only [ok_then]
        split
        · exact ⟨nofun, fun a b h => by cases h; omega⟩
        · exact ih _ (by omega) (by omega)
    · exact ⟨nofun, fun a b h => by cases h; omega⟩
theorem partitionNear_ok {is : Nat → Out Bool} {n : Nat} (near : Nat) (h : ∀ i, i < n → Calm (is i)) : Calm (partitionNear is n near) ∧ ∀ k, partitionNear is n near = ok k → k ≤ n := by
  have ends : Calm (if min near n < n then do
      let holds ← is (min near n)
      if holds = true then upFrom is n (min near n) 0 else downFrom is (min near n) 0
    else downFrom is (min near n) 0) ∧ ∀ a b, (if min near n < n then do
      let holds ← is (min near n)
      if holds = true then upFrom is n (min near n) 0 else downFrom is (min near n) 0
    else downFrom is (min near n) 0) = ok (a, b) → a ≤ b ∧ b ≤ n := by
    split
    · next lt =>
      cases e : is (min near n) with
      | no => exact ⟨nofun, nofun⟩
      | panics => exact absurd e (h _ lt)
      | ok holds =>
        simp only [ok_then]
        split
        · exact upFrom_ok h lt
        · exact downFrom_ok h (by omega)
    · exact downFrom_ok h (by omega)
  obtain ⟨c, k⟩ := ends
  unfold partitionNear
  constructor
  · refine calm_then c fun e he => ?_
    have := k e.1 e.2 he
    exact calm_then (partition_ok fun i hi => h _ (by omega)).1 fun _ _ => calm_ok _
  · intro x hx
    obtain ⟨e, he, hx⟩ := then_ok.mp hx
    obtain ⟨y, hy, hx⟩ := then_ok.mp hx
    cases hx
    have := k e.1 e.2 he
    have := ((partition_ok fun i hi => h _ (by omega)).2 y hy).2.1
    omega

/-! ## Whose a constant is -/

/-- `Form::module_word`. -/
def moduleWord (mods : List (List Nat)) (m i : Nat) : Out Nat := do idx (← idx mods m) i

/-- `Form::module_of`: the module that has the constant `id`, and its level. -/
def moduleOf (mods : List (List Nat)) (id : Nat) : Out (Nat × Nat) := do
  let k ← partition (fun i => do ok (decide ((← moduleWord mods i 3) ≤ id))) 0 mods.length
  let m ← sub k 1
  let a ← moduleWord mods m 4
  let b ← moduleWord mods m 5
  let of ← sub id (← moduleWord mods m 3)
  ok (m, (if of ≥ a then 1 else 0) + (if of ≥ a + b then 1 else 0))

/-- The constants of each module follow those of the one before: where they begin, and where the last one's end. -/
theorem ModulesFollow.at_ {last end_ : Nat} {l : List (List Nat)} (h : ModulesFollow last l end_) : last ≤ end_ ∧ ∀ (i : Nat) (m : List Nat), l[i]? = some m → ∃ x a b c, m[3]? = some x ∧ m[4]? = some a ∧ m[5]? = some b ∧ m[6]? = some c ∧ last ≤ x ∧ x + a + b + c ≤ end_ ∧
    (∀ m', l[i + 1]? = some m' → m'[3]? = some (x + a + b + c)) ∧ (l[i + 1]? = none → x + a + b + c = end_) ∧ (i = 0 → x = last) := by
  induction l generalizing last with
  | nil => simp only [ModulesFollow] at h; subst h; exact ⟨Nat.le_refl _, by simp⟩
  | cons m l ih =>
    obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨le, k⟩ := ih h5
    refine ⟨by omega, fun i q hq => ?_⟩
    cases i with
    | zero =>
      simp at hq; subst hq
      refine ⟨last, a, b, c, h1, h2, h3, h4, Nat.le_refl _, le, fun m' hm => ?_, fun hn => ?_, fun _ => rfl⟩
      · simp only [Nat.zero_add, List.getElem?_cons_succ] at hm
        obtain ⟨x, _, _, _, x1, _, _, _, _, _, _, _, x2⟩ := k 0 m' hm
        rw [x1, x2 rfl]
      · simp only [Nat.zero_add, List.getElem?_cons_succ] at hn
        have : l = [] := by cases l with | nil => rfl | cons => simp at hn
        subst this
        exact h5
    | succ i =>
      obtain ⟨x, a', b', c', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k i q (by simpa using hq)
      exact ⟨x, a', b', c', k1, k2, k3, k4, by omega, k6, fun m' hm => k7 m' (by simpa using hm), fun hn => k8 (by simpa using hn), fun e => by omega⟩

/-- Where modules follow each other, one has the constant. -/
theorem ModulesFollow.has {end_ id : Nat} {l : List (List Nat)} (h : ModulesFollow 0 l end_) (hi : id < end_) :
    ∃ (i : Nat) (m : List Nat) (x a b c : Nat), l[i]? = some m ∧ m[3]? = some x ∧ m[4]? = some a ∧ m[5]? = some b ∧ m[6]? = some c ∧ x ≤ id ∧ id < x + a + b + c := by
  obtain ⟨-, k⟩ := h.at_
  have key : ∀ j, j ≤ l.length → (∃ (i : Nat) (m : List Nat) (x a b c : Nat), l[i]? = some m ∧ m[3]? = some x ∧ m[4]? = some a ∧ m[5]? = some b ∧ m[6]? = some c ∧ x ≤ id ∧ id < x + a + b + c) ∨ ∀ (i : Nat), i < j → ∀ (m : List Nat) (x a b c : Nat), l[i]? = some m → m[3]? = some x → m[4]? = some a → m[5]? = some b → m[6]? = some c → x + a + b + c ≤ id := by
    intro j
    induction j with
    | zero => intro _; exact .inr fun i hi => by omega
    | succ j ih =>
      intro hj
      rcases ih (by omega) with g | g
      · exact .inl g
      · have hm : l[j]? = some l[j] := List.getElem?_eq_getElem (by omega)
        obtain ⟨x, a, b, c, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k j _ hm
        have low : x ≤ id := by
          cases j with
          | zero => rw [k9 rfl]; exact Nat.zero_le _
          | succ j =>
            have hp : l[j]? = some l[j] := List.getElem?_eq_getElem (by omega)
            obtain ⟨y, a', b', c', q1, q2, q3, q4, _, _, q7, _, _⟩ := k j _ hp
            have := g j (by omega) _ y a' b' c' hp q1 q2 q3 q4
            have := q7 _ hm
            rw [k1] at this
            have := Option.some.inj this
            omega
        by_cases c' : id < x + a + b + c
        · exact .inl ⟨j, _, x, a, b, c, hm, k1, k2, k3, k4, low, c'⟩
        · refine .inr fun i hi m x' a' b' c'' h1 h2 h3 h4 h5 => ?_
          by_cases e : i = j
          · subst e
            rw [hm] at h1; cases h1
            rw [k1] at h2; cases h2
            rw [k2] at h3; cases h3
            rw [k3] at h4; cases h4
            rw [k4] at h5; cases h5
            omega
          · exact g i (by omega) m x' a' b' c'' h1 h2 h3 h4 h5
  rcases key l.length (Nat.le_refl _) with g | g
  · exact g
  · cases hl : l.length with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp only [ModulesFollow] at h; omega
    | succ n =>
      have hm : l[n]? = some l[n] := List.getElem?_eq_getElem (by omega)
      obtain ⟨x, a, b, c, k1, k2, k3, k4, _, _, _, k8, _⟩ := k n _ hm
      have := g n (by omega) _ x a b c hm k1 k2 k3 k4
      have := k8 (List.getElem?_eq_none (by omega))
      omega

/-- Modules' first constants only go up. -/
theorem ModulesFollow.up {end_ : Nat} {l : List (List Nat)} (h : ModulesFollow 0 l end_) {i j : Nat} {m n : List Nat} {x y a b c : Nat} (hij : i < j) (hm : l[i]? = some m) (hn : l[j]? = some n) (hx : m[3]? = some x) (ha : m[4]? = some a) (hb : m[5]? = some b) (hc : m[6]? = some c) (hy : n[3]? = some y) :
    x + a + b + c ≤ y := by
  obtain ⟨-, k⟩ := h.at_
  induction j generalizing n y with
  | zero => omega
  | succ j ih =>
    have lt : j < l.length := by have := (List.getElem?_eq_some_iff.mp hn).1; omega
    have hp : l[j]? = some l[j] := List.getElem?_eq_getElem lt
    obtain ⟨z, a', b', c', q1, q2, q3, q4, _, _, q7, _, _⟩ := k j _ hp
    have e := q7 n hn
    rw [hy] at e; have e := Option.some.inj e
    by_cases d : i = j
    · subst d
      rw [hm] at hp; have hp := Option.some.inj hp
      rw [← hp] at q1 q2 q3 q4
      rw [hx] at q1; rw [ha] at q2; rw [hb] at q3; rw [hc] at q4
      cases q1; cases q2; cases q3; cases q4
      omega
    · have := ih (by omega) hp q1
      omega

/-- **A constant is of the module that has it, and on the level that has it,** of whatever file is open: the modules' constants follow each other (`has_its_arrays`). -/
theorem moduleOf_is {end_ id : Nat} {mods : List (List Nat)} (h : ModulesFollow 0 mods end_) (hi : id < end_) :
    ∃ m level row x a b c, moduleOf mods id = ok (m, level) ∧ mods[m]? = some row ∧ row[3]? = some x ∧ row[4]? = some a ∧ row[5]? = some b ∧ row[6]? = some c ∧
      (level = 0 ∧ x ≤ id ∧ id < x + a ∨ level = 1 ∧ x + a ≤ id ∧ id < x + a + b ∨ level = 2 ∧ x + a + b ≤ id ∧ id < x + a + b + c) := by
  obtain ⟨i, m, x, a, b, c, h1, h2, h3, h4, h5, h6, h7⟩ := h.has hi
  obtain ⟨-, k⟩ := h.at_
  have il := (List.getElem?_eq_some_iff.mp h1).1
  have word : ∀ j v, m[j]? = some v → moduleWord mods i j = ok v := fun j v hv => by unfold moduleWord; rw [idx_is h1]; exact idx_is hv
  have part : partition (fun i => do ok (decide ((← moduleWord mods i 3) ≤ id))) 0 mods.length = ok (i + 1) := by
    refine partition_is (fun j _ hj => ?_) (Nat.zero_le _) il
    have hm : mods[j]? = some mods[j] := List.getElem?_eq_getElem hj
    obtain ⟨y, a', b', c', q1, q2, q3, q4, _⟩ := k j _ hm
    have : moduleWord mods j 3 = ok y := by unfold moduleWord; rw [idx_is hm]; exact idx_is q1
    rw [this]
    simp only [ok_then]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro le
      rcases Nat.lt_or_ge i j with g | g
      · have := h.up g h1 hm h2 h3 h4 h5 q1; omega
      · omega
    · intro lt
      by_cases e : j = i
      · subst e
        rw [h1] at hm; have hm := Option.some.inj hm
        rw [← hm, h2] at q1; cases q1; exact h6
      · have := h.up (by omega) hm h1 q1 q2 q3 q4 h2; omega
  refine ⟨i, (if id - x ≥ a then 1 else 0) + (if id - x ≥ a + b then 1 else 0), m, x, a, b, c, ?_, h1, h2, h3, h4, h5, ?_⟩
  · unfold moduleOf
    rw [part]
    simp only [ok_then]
    rw [sub_is (by omega), Nat.add_sub_cancel]
    simp only [ok_then]
    rw [word 4 a h3, word 5 b h4, word 3 x h2]
    simp only [ok_then]
    rw [sub_is h6]; rfl
  · split <;> split <;> omega

/-! ## The heads of the official files -/

/-- `NONE` of a module's entries. -/
def noEntries : Nat := 2 ^ 32 - 1

/-- What `is_said_once` asks of the module whose row this is: `first` is its first official file's head, `has` whether it has one of a level. (`module::FLAGS` is 1, `IMPORTS` 2, `EXTRA` 7, `ENTRIES` 8, `CODE` 11.) -/
def saidOnce (row : List Nat) (first : Option Part) (has : Nat → Bool) : Out Unit := do
  let consts ← levelsOf row
  let first ← of first
  let flags ← idx row 1
  let imports ← idx row 2
  let extra ← idx row 7
  let _ ← when (imports = first.imports ∧ extra = first.extra ∧ decide (flags &&& 1 ≠ 0) = first.isModule)
  let c0 ← idx consts 0
  let c1 ← idx consts 1
  let c2 ← idx consts 2
  let e0 ← idx row 8
  let e1 ← idx row 9
  let e2 ← idx row 10
  let i0 ← idx row 11
  let i1 ← idx row 12
  when ((!decide (c0.1 < c0.2 ∨ e0 ≠ noEntries) || has 0) && (!decide (c1.1 < c1.2 ∨ e1 ≠ noEntries) || has 1) && (!decide (c2.1 < c2.2 ∨ e2 ≠ noEntries) || has 2) && (!decide (i0 ≠ noEntries) || has 3) && (!decide (i1 ≠ noEntries) || has 4))

/-- The loop over the modules in `is_said_once`, from the `m`-th on. -/
def saidOnceAll (parts : List Part) : (m : Nat) → List (List Nat) → Out Unit
  | _, [] => ok ()
  | m, row :: l => do
    let _ ← saidOnce row (parts.find? fun p => p.module = m) fun level => parts.any fun p => p.module = m ∧ p.level = level
    saidOnceAll parts (m + 1) l

theorem row_at {m : List Nat} (h : ModuleRight m) {i : Nat} (hi : i < 16) : ∃ v, m[i]? = some v := ⟨_, List.getElem?_eq_getElem (by have := h.1; omega)⟩

/-- **What a module's row says, an official file of it says:** the first one its imports, its extra names and whether it's of the module system; and of each level on which the row has constants or entries there's one. -/
theorem saidOnce_ok {row : List Nat} (h : ModuleRight row) (first : Option Part) (has : Nat → Bool) : Calm (saidOnce row first has) ∧ (saidOnce row first has = ok () → ∃ p flags, first = some p ∧ row[2]? = some p.imports ∧ row[7]? = some p.extra ∧ row[1]? = some flags ∧
    (decide (flags &&& 1 ≠ 0) = p.isModule) ∧ ∀ level x y e, saysOf row level = ok ((x, y), e) → x < y ∨ e ≠ noEntries → has level = true) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, el⟩ := levelsOf_is h
  obtain ⟨flags, h1⟩ := row_at h (i := 1) (by decide)
  obtain ⟨imports, h2⟩ := row_at h (i := 2) (by decide)
  obtain ⟨extra, h7⟩ := row_at h (i := 7) (by decide)
  obtain ⟨e0, h8⟩ := row_at h (i := 8) (by decide)
  obtain ⟨e1, h9⟩ := row_at h (i := 9) (by decide)
  obtain ⟨e2, h10⟩ := row_at h (i := 10) (by decide)
  obtain ⟨i0, h11⟩ := row_at h (i := 11) (by decide)
  obtain ⟨i1, h12⟩ := row_at h (i := 12) (by decide)
  unfold saidOnce
  rw [el]
  simp only [ok_then]
  cases first with
  | none => exact ⟨nofun, nofun⟩
  | some p =>
    simp only [of_some, ok_then]
    rw [idx_is h1, idx_is h2, idx_is h7]
    simp only [ok_then]
    by_cases s : imports = p.imports ∧ extra = p.extra ∧ decide (flags &&& 1 ≠ 0) = p.isModule
    · rw [show decide (imports = p.imports ∧ extra = p.extra ∧ decide (flags &&& 1 ≠ 0) = p.isModule) = true from decide_eq_true s]
      simp only [when_true, ok_then]
      rw [idx_is (a := (a, a + b)) rfl, idx_is (a := (a + b, a + b + c)) rfl, idx_is (a := (a + b + c, a + b + c + d)) rfl, idx_is h8, idx_is h9, idx_is h10, idx_is h11, idx_is h12]
      simp only [ok_then]
      refine ⟨calm_when _, fun e => ?_⟩
      have e := when_ok.mp e
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at e
      obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩ := e
      obtain ⟨s1, s2, s3⟩ := s
      subst s1; subst s2
      refine ⟨p, flags, rfl, h2, h7, h1, s3, fun level x y v hv hs => ?_⟩
      unfold saysOf at hv
      rw [el] at hv
      simp only [ok_then] at hv
      match level with
      | 0 =>
        rw [ite_eq_left (by decide), idx_is (a := (a, a + b)) rfl, idx_is h8] at hv
        have hv := Out.ok.inj hv
        simp only [Prod.mk.injEq] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        exact g0.resolve_left fun n => n hs
      | 1 =>
        rw [ite_eq_left (by decide), idx_is (a := (a + b, a + b + c)) rfl, idx_is h9] at hv
        have hv := Out.ok.inj hv
        simp only [Prod.mk.injEq] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        exact g1.resolve_left fun n => n hs
      | 2 =>
        rw [ite_eq_left (by decide), idx_is (a := (a + b + c, a + b + c + d)) rfl, idx_is h10] at hv
        have hv := Out.ok.inj hv
        simp only [Prod.mk.injEq] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        exact g2.resolve_left fun n => n hs
      | 3 =>
        rw [ite_eq_right (by decide), ite_eq_left (by decide), idx_is (a := (a + b + c, a + b + c + d)) rfl, idx_is h11] at hv
        have hv := Out.ok.inj hv
        simp only [Prod.mk.injEq] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        exact g3.resolve_left fun n => n (hs.resolve_left (Nat.lt_irrefl _))
      | 4 =>
        rw [ite_eq_right (by decide), ite_eq_left (by decide), idx_is (a := (a + b + c, a + b + c + d)) rfl, idx_is h12] at hv
        have hv := Out.ok.inj hv
        simp only [Prod.mk.injEq] at hv
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
        exact g4.resolve_left fun n => n (hs.resolve_left (Nat.lt_irrefl _))
      | n + 5 =>
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hv
        cases hv
    · rw [show decide (imports = p.imports ∧ extra = p.extra ∧ decide (flags &&& 1 ≠ 0) = p.isModule) = false from decide_eq_false s]
      exact ⟨nofun, nofun⟩

/-- **Whatever a file is: where its official files' heads are taken, nothing is said by a module's row alone.** `parts` are the heads, as `partAt` gives them. Of each module there's a first one that says of its imports, its extra names and the module system what the row does; and each
constant and each entry that the row has on some level an official file of that level has. So whoever checks a module by its official files checks all that an import of it goes by. -/
theorem parts_say_all {mods : List (List Nat)} {parts : List Part} (right : ∀ m ∈ mods, ModuleRight m) (heads : ∀ p ∈ parts, ∃ row, mods[p.module]? = some row ∧ saysOf row p.level = ok ((p.first, p.last), p.entries)) :
    Calm (saidOnceAll parts 0 mods) ∧ (saidOnceAll parts 0 mods = ok () → ∀ (m : Nat) (row : List Nat), mods[m]? = some row → (∃ p flags, p ∈ parts ∧ p.module = m ∧ row[2]? = some p.imports ∧ row[7]? = some p.extra ∧ row[1]? = some flags ∧ (decide (flags &&& 1 ≠ 0) = p.isModule)) ∧
      ∀ level x y e, saysOf row level = ok ((x, y), e) → x < y ∨ e ≠ noEntries → ∃ p ∈ parts, p.module = m ∧ p.level = level ∧ p.first = x ∧ p.last = y ∧ p.entries = e) := by
  have key : ∀ (l : List (List Nat)) (k : Nat), (∀ m ∈ l, ModuleRight m) → (∀ i row, l[i]? = some row → mods[k + i]? = some row) → Calm (saidOnceAll parts k l) ∧ (saidOnceAll parts k l = ok () → ∀ (i : Nat) (row : List Nat), l[i]? = some row →
      (∃ p flags, p ∈ parts ∧ p.module = k + i ∧ row[2]? = some p.imports ∧ row[7]? = some p.extra ∧ row[1]? = some flags ∧ (decide (flags &&& 1 ≠ 0) = p.isModule)) ∧
      ∀ level x y e, saysOf row level = ok ((x, y), e) → x < y ∨ e ≠ noEntries → ∃ p ∈ parts, p.module = k + i ∧ p.level = level ∧ p.first = x ∧ p.last = y ∧ p.entries = e) := by
    intro l
    induction l with
    | nil => intro k _ _; exact ⟨nofun, fun _ i row hr => by simp at hr⟩
    | cons row l ih =>
      intro k hr hat
      obtain ⟨r1, r2⟩ := List.forall_mem_cons.mp hr
      obtain ⟨c1, k1⟩ := saidOnce_ok r1 (parts.find? fun p => p.module = k) fun level => parts.any fun p => p.module = k ∧ p.level = level
      obtain ⟨c2, k2⟩ := ih (k + 1) r2 fun i row' h => by have := hat (i + 1) row' (by simpa using h); rwa [show k + (i + 1) = k + 1 + i by omega] at this
      rw [saidOnceAll]
      refine ⟨calm_then c1 fun _ _ => c2, fun e i row' hi => ?_⟩
      obtain ⟨u, e1, e2⟩ := then_ok.mp e
      cases i with
      | zero =>
        simp at hi; subst hi
        obtain ⟨p, flags, f1, f2, f3, f4, f5, f6⟩ := k1 (by cases u; exact e1)
        refine ⟨⟨p, flags, List.mem_of_find?_eq_some f1, by simpa using List.find?_some f1, f2, f3, f4, f5⟩, fun level x y v hv hs => ?_⟩
        have := f6 level x y v hv hs
        simp only [List.any_eq_true, decide_eq_true_eq] at this
        obtain ⟨q, q1, q2, q3⟩ := this
        obtain ⟨row', w1, w2⟩ := heads q q1
        have w3 := hat 0 row rfl
        rw [Nat.add_zero] at w3
        rw [q2, w3] at w1; have w1 := Option.some.inj w1
        rw [← w1, q3, hv] at w2
        have w2 := Out.ok.inj w2
        simp only [Prod.mk.injEq] at w2
        exact ⟨q, q1, by omega, q3, w2.1.1.symm, w2.1.2.symm, w2.2.symm⟩
      | succ i =>
        have := k2 e2 i row' (by simpa using hi)
        rwa [show k + 1 + i = k + (i + 1) by omega] at this
  obtain ⟨c, k⟩ := key mods 0 right fun i row h => by rwa [Nat.zero_add]
  refine ⟨c, fun e m row h => ?_⟩
  have := k e m row h
  rwa [Nat.zero_add] at this

end RowsOfAFile
