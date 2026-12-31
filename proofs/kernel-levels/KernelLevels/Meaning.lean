import KernelLevels.Model

/-!
What a level is, whatever its parameters are, as `engines/slean-kernel/src/own.rs` writes it down to find out whether a definition is a Lean release's own (spec 014 FR63): `max u v` and
`max v u` have one text there. Each function has the name of the code's. A level is a tree here and an id of the store there. A constant's parameters are a list of names in both, of
which the first one counts where two are the same, as in `instantiate_level`.

`meaning_iff`: two levels, each with its own constant's list of parameters, have one text if and only if they are the same universe for all values of the parameters, place by place. So the text says
all that a level says, and nothing of how it's put or what the parameters are called.

Not in here: the code gives no text to a level that's nested deeper than `DEEPEST`, or where its steps have run out. Such a definition is no release's own.
-/

namespace KernelLevels

variable {n : Nat}

/-- `Parts`: the largest of `number` and of each parameter that has something here, by its place, with that added. -/
structure Parts (n : Nat) where
  number : Nat
  plus : Fin n → Option Nat

/-- The larger one, as Rust compares two options. -/
def larger : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some a, none => some a
  | some a, some b => some (max a b)

/-- `Parts::or` -/
def Parts.or (a b : Parts n) : Parts n := ⟨max a.number b.number, fun i => larger (a.plus i) (b.plus i)⟩

/-- `Parts::is_zero` -/
def Parts.isZero (a : Parts n) : Bool := a.number == 0 && (List.finRange n).all fun i => (a.plus i).isNone

/-- `Text::parts`: the level where the parameters at the places `zeros` are 0 and no others. -/
def parts (ps : List Nat) (zeros : Fin n → Bool) : Level → Option (Parts n)
  | .zero => some ⟨0, fun _ => none⟩
  | .param x => if ps.idxOf x < n then some ⟨0, fun i => if i.val = ps.idxOf x ∧ zeros i = false then some 0 else none⟩ else none
  | .succ a => (parts ps zeros a).map fun p => ⟨p.number + 1, fun i => (p.plus i).map (· + 1)⟩
  | .max a b => (parts ps zeros a).bind fun p => (parts ps zeros b).map p.or
  | .imax a b => (parts ps zeros b).bind fun q => if q.isZero then some q else (parts ps zeros a).map q.or
  | .mvar _ => none

/-- The number only where it can be the largest: a parameter that isn't 0 is 1 at least. -/
def least (p : Parts n) : Parts n :=
  if (List.finRange n).any fun i => (p.plus i).any (p.number ≤ · + 1) then { p with number := 0 } else p

/-- Each choice of the parameters that are 0, in the order of the numbers whose bits say it, the lowest bit first. -/
def choices : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (choices n).map (· ++ [false]) ++ (choices n).map (· ++ [true])

/-- `Text::meaning`, of a constant with the `n` parameters `ps`. -/
def meaning (n : Nat) (ps : List Nat) (l : Level) : Option (List (Parts n)) :=
  (choices n).mapM fun zeros => (parts ps (fun i : Fin n => zeros.getD i false) l).map least

/-- What the parameters stand for, by their places. -/
def given (ps : List Nat) (σ : Fin n → Nat) : Values := ⟨fun x => if h : ps.idxOf x < n then σ ⟨ps.idxOf x, h⟩ else 0, fun _ => 0⟩

/-! ## What the parts are -/

/-- `v` is the largest of what `p` has, where the parameters are `σ`. -/
def Parts.Is (p : Parts n) (σ : Fin n → Nat) (v : Nat) : Prop :=
  p.number ≤ v ∧ (∀ i k, p.plus i = some k → σ i + k ≤ v) ∧ (v = p.number ∨ ∃ i k, p.plus i = some k ∧ v = σ i + k)

theorem Parts.Is.unique {p : Parts n} {σ v w} (h : p.Is σ v) (h' : p.Is σ w) : v = w := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  have a : v ≤ w := by
    rcases h3 with h3 | ⟨i, k, hi, h3⟩
    · omega
    · have := g2 i k hi; omega
  have b : w ≤ v := by
    rcases g3 with g3 | ⟨i, k, hi, g3⟩
    · omega
    · have := h2 i k hi; omega
  omega

/-- The parameters at the places `zeros` are 0 and no others. -/
def Fits (zeros : Fin n → Bool) (σ : Fin n → Nat) : Prop := ∀ i, σ i = 0 ↔ zeros i = true

/-- Only a parameter that isn't 0 has something. -/
def Only (zeros : Fin n → Bool) (p : Parts n) : Prop := ∀ i k, p.plus i = some k → zeros i = false

theorem larger_some {a b : Option Nat} {k : Nat} (h : larger a b = some k) : a = some k ∨ b = some k := by
  match a, b with
  | none, _ => exact .inr h
  | some _, none => exact .inl h
  | some x, some y =>
    simp only [larger, Option.some.injEq] at h ⊢
    omega

theorem larger_left {a b : Option Nat} {k : Nat} (h : a = some k) : ∃ k', larger a b = some k' ∧ k ≤ k' := by
  subst h
  cases b with
  | none => exact ⟨k, rfl, Nat.le_refl _⟩
  | some y => exact ⟨max k y, rfl, Nat.le_max_left ..⟩

theorem larger_right {a b : Option Nat} {k : Nat} (h : b = some k) : ∃ k', larger a b = some k' ∧ k ≤ k' := by
  subst h
  cases a with
  | none => exact ⟨k, rfl, Nat.le_refl _⟩
  | some x => exact ⟨max x k, rfl, Nat.le_max_right ..⟩

theorem Only.or {zeros : Fin n → Bool} {p q : Parts n} (h : Only zeros p) (h' : Only zeros q) : Only zeros (p.or q) := by
  intro i k hk
  rcases larger_some hk with e | e
  · exact h i k e
  · exact h' i k e

theorem Parts.Is.or {p q : Parts n} {σ v w} (h : p.Is σ v) (h' : q.Is σ w) : (p.or q).Is σ (max v w) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  have upper : ∀ i k, (p.or q).plus i = some k → σ i + k ≤ max v w := by
    intro i k hk
    rcases larger_some hk with e | e
    · have := h2 i k e; omega
    · have := g2 i k e; omega
  refine ⟨by simp only [Parts.or]; omega, upper, ?_⟩
  -- the larger of the two is one of the parts'
  have one : ∀ (r : Parts n) (u : Nat), (∀ i k, r.plus i = some k → ∃ k', (p.or q).plus i = some k' ∧ k ≤ k') → r.number ≤ (p.or q).number → max v w = u →
      (u = r.number ∨ ∃ i k, r.plus i = some k ∧ u = σ i + k) → max v w = (p.or q).number ∨ ∃ i k, (p.or q).plus i = some k ∧ max v w = σ i + k := by
    intro r u inside num e hu
    rcases hu with hu | ⟨i, k, hi, hu⟩
    · have : (p.or q).number ≤ max v w := by simp only [Parts.or]; omega
      exact .inl (by omega)
    · obtain ⟨k', hk', hle⟩ := inside i k hi
      have := upper i k' hk'
      exact .inr ⟨i, k', hk', by omega⟩
  by_cases le : w ≤ v
  · exact one p v (fun i k e => larger_left e) (Nat.le_max_left ..) (Nat.max_eq_left le) h3
  · exact one q w (fun i k e => larger_right e) (Nat.le_max_right ..) (Nat.max_eq_right (by omega)) g3

theorem isZero_iff (p : Parts n) : p.isZero = true ↔ p.number = 0 ∧ ∀ i, p.plus i = none := by
  simp [Parts.isZero, List.all_eq_true]

/-- **The parts are what the level is,** where those parameters are 0 and no others. -/
theorem parts_right {ps : List Nat} {zeros : Fin n → Bool} {σ : Fin n → Nat} (hσ : Fits zeros σ) (l : Level) :
    ∀ {p : Parts n}, parts ps zeros l = some p → Only zeros p ∧ p.Is σ (l.eval (given ps σ)) := by
  induction l with
  | zero =>
    intro p h
    cases h
    exact ⟨fun i k h => (nomatch h), Nat.le_refl _, fun i k h => (nomatch h), .inl rfl⟩
  | mvar x => intro p h; cases h
  | param x =>
    intro p h
    simp only [parts] at h
    split at h
    next hx =>
      cases h
      simp only [Level.eval, given, hx, ↓reduceDIte]
      constructor
      · intro i k h
        simp only [Option.ite_none_right_eq_some] at h
        exact h.1.2
      · refine ⟨Nat.zero_le _, ?_, ?_⟩
        · intro i k h
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
          obtain ⟨⟨e, _⟩, rfl⟩ := h
          have : i = ⟨ps.idxOf x, hx⟩ := Fin.ext e
          subst this
          simp
        · cases hz : zeros ⟨ps.idxOf x, hx⟩ with
          | true => exact .inl ((hσ _).2 hz)
          | false => exact .inr ⟨⟨ps.idxOf x, hx⟩, 0, by simp [hz], by simp⟩
    next => cases h
  | succ a ih =>
    intro p h
    simp only [parts, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    obtain ⟨only, h1, h2, h3⟩ := ih hq
    constructor
    · intro i k h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k', hk', _⟩ := h
      exact only i k' hk'
    · refine ⟨by simp only [Level.eval]; omega, ?_, ?_⟩
      · intro i k h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨k', hk', rfl⟩ := h
        have := h2 i k' hk'
        simp only [Level.eval]; omega
      · rcases h3 with h3 | ⟨i, k, hi, h3⟩
        · exact .inl (by simp only [Level.eval]; omega)
        · exact .inr ⟨i, k + 1, by simp [hi], by simp only [Level.eval]; omega⟩
  | max a b iha ihb =>
    intro p h
    simp only [parts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p1, h1, p2, h2, rfl⟩ := h
    obtain ⟨o1, i1⟩ := iha h1
    obtain ⟨o2, i2⟩ := ihb h2
    exact ⟨o1.or o2, i1.or i2⟩
  | imax a b iha ihb =>
    intro p h
    simp only [parts, Option.bind_eq_some_iff] at h
    obtain ⟨q, h2, h⟩ := h
    obtain ⟨o2, i2⟩ := ihb h2
    split at h
    next hz =>
      cases h
      rw [isZero_iff] at hz
      have : b.eval (given ps σ) = 0 := by
        rcases i2.2.2 with e | ⟨i, k, hi, _⟩
        · rw [e, hz.1]
        · rw [hz.2 i] at hi; cases hi
      refine ⟨o2, ?_⟩
      simp only [Level.eval, this, ↓reduceIte]
      rwa [this] at i2
    next hz =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p1, h1, rfl⟩ := h
      obtain ⟨o1, i1⟩ := iha h1
      have : b.eval (given ps σ) ≠ 0 := by
        intro e
        rw [e] at i2
        refine hz ((isZero_iff q).2 ⟨by have := i2.1; omega, fun i => ?_⟩)
        cases hi : q.plus i with
        | none => rfl
        | some k =>
          have := i2.2.1 i k hi
          have := (hσ i).1 (by omega)
          rw [o2 i k hi] at this
          cases this
      refine ⟨o2.or o1, ?_⟩
      simp only [Level.eval, this, ↓reduceIte]
      rw [Nat.max_comm]
      exact i2.or i1

/-! ## The number only where it counts -/

theorem least_plus (p : Parts n) : (least p).plus = p.plus := by unfold least; split <;> rfl

theorem least_number (p : Parts n) : (least p).number = 0 ∨ ∀ i k, (least p).plus i = some k → k + 1 < (least p).number := by
  unfold least
  split
  · exact .inl rfl
  next h =>
    refine .inr fun i k hk => ?_
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h
    have := h i (List.mem_finRange i)
    simp only [hk, Option.any_some, decide_eq_false_iff_not] at this
    omega

theorem least_right {zeros : Fin n → Bool} {σ : Fin n → Nat} (hσ : Fits zeros σ) {p : Parts n} {v : Nat} (o : Only zeros p) (h : p.Is σ v) : (least p).Is σ v := by
  unfold least
  split
  next any =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Nat.zero_le _, h2, ?_⟩
    rcases h3 with h3 | h3
    · simp only [List.any_eq_true] at any
      obtain ⟨i, _, hi⟩ := any
      cases hk : p.plus i with
      | none => rw [hk] at hi; cases hi
      | some k =>
        simp only [hk, Option.any_some, decide_eq_true_eq] at hi
        have := h2 i k hk
        have : σ i ≠ 0 := fun e => by have := (hσ i).1 e; rw [o i k hk] at this; cases this
        exact .inr ⟨i, k, hk, by omega⟩
    · exact .inr h3
  next => exact h

/-! ## Two that are always the same have the same parts -/

theorem bounded : ∀ {n : Nat} (f : Fin n → Option Nat), ∃ m, ∀ i k, f i = some k → k ≤ m
  | 0, _ => ⟨0, fun i => i.elim0⟩
  | n + 1, f => by
    obtain ⟨m, hm⟩ := bounded fun i : Fin n => f i.succ
    refine ⟨max m ((f 0).getD 0), fun i k h => ?_⟩
    cases i using Fin.cases with
    | zero => simp [h]; omega
    | succ i => have := hm i k h; omega

/-- With one parameter much larger than all else, each has something for that one, and the other no less. -/
theorem no_less {zeros : Fin n → Bool} {p q : Parts n} (op : Only zeros p) (same : ∀ σ, Fits zeros σ → ∃ v, p.Is σ v ∧ q.Is σ v) {i : Fin n} {k : Nat}
    (h : p.plus i = some k) : ∃ k', q.plus i = some k' ∧ k ≤ k' := by
  obtain ⟨m, hm⟩ := bounded q.plus
  let σ : Fin n → Nat := fun j => if j = i then m + q.number + 2 else if zeros j then 0 else 1
  have fits : Fits zeros σ := by
    intro j
    by_cases e : j = i
    · subst e
      simp [σ, op j k h]
    · by_cases z : zeros j <;> simp [σ, e, z]
  obtain ⟨v, hp, hq⟩ := same σ fits
  have large : m + q.number + 2 + k ≤ v := by simpa [σ] using hp.2.1 i k h
  rcases hq.2.2 with e | ⟨j, k', hj, e⟩
  · omega
  · have := hm j k' hj
    by_cases eq : j = i
    · subst eq
      refine ⟨k', hj, ?_⟩
      simp only [σ, ↓reduceIte] at e
      omega
    · have : σ j ≤ 1 := by simp only [σ, eq, ↓reduceIte]; split <;> omega
      omega

theorem least_unique {zeros : Fin n → Bool} {p q : Parts n} (op : Only zeros p) (oq : Only zeros q)
    (lp : p.number = 0 ∨ ∀ i k, p.plus i = some k → k + 1 < p.number) (lq : q.number = 0 ∨ ∀ i k, q.plus i = some k → k + 1 < q.number)
    (same : ∀ σ, Fits zeros σ → ∃ v, p.Is σ v ∧ q.Is σ v) : p = q := by
  have same' : ∀ σ, Fits zeros σ → ∃ v, q.Is σ v ∧ p.Is σ v := fun σ h => (same σ h).imp fun _ h => h.symm
  have plus : p.plus = q.plus := by
    funext i
    cases hp : p.plus i with
    | none =>
      cases hq : q.plus i with
      | none => rfl
      | some k => obtain ⟨_, h, _⟩ := no_less oq same' hq; rw [hp] at h; cases h
    | some k =>
      obtain ⟨k', hq, le⟩ := no_less op same hp
      obtain ⟨k'', hp', le'⟩ := no_less oq same' hq
      rw [hp] at hp'
      cases hp'
      rw [hq]
      congr 1
      omega
  have number : p.number = q.number := by
    let σ : Fin n → Nat := fun j => if zeros j then 0 else 1
    have fits : Fits zeros σ := by intro j; by_cases z : zeros j <;> simp [σ, z]
    have small : ∀ j, σ j ≤ 1 := by intro j; simp only [σ]; split <;> omega
    obtain ⟨v, hp, hq⟩ := same σ fits
    -- a number that isn't 0 is larger than all else, so it's the value
    have is : ∀ r : Parts n, r.Is σ v → (∀ i k, r.plus i = some k → k + 1 < r.number) → v = r.number := by
      intro r hr lr
      rcases hr.2.2 with e | ⟨j, k, hj, e⟩
      · exact e
      · have := lr j k hj; have := small j; have := hr.1; omega
    -- and it's not the value of one with the same rest and 0
    have not : ∀ r s : Parts n, r.plus = s.plus → r.Is σ v → s.Is σ v → r.number = 0 → s.number ≠ 0 → (∀ i k, s.plus i = some k → k + 1 < s.number) → False := by
      intro r s e hr hs r0 s0 ls
      have := is s hs ls
      rcases hr.2.2 with e' | ⟨j, k, hj, e'⟩
      · omega
      · rw [e] at hj; have := ls j k hj; have := small j; omega
    by_cases p0 : p.number = 0 <;> by_cases q0 : q.number = 0
    · omega
    · exact (not p q plus hp hq p0 q0 (lq.resolve_left q0)).elim
    · exact (not q p plus.symm hq hp q0 p0 (lp.resolve_left p0)).elim
    · rw [← is p hp (lp.resolve_left p0), ← is q hq (lq.resolve_left q0)]
  cases p; cases q
  simp only at plus number
  rw [plus, number]

/-! ## The text of a level -/

theorem mem_choices : ∀ {n : Nat} {zs : List Bool}, zs.length = n → zs ∈ choices n
  | 0, zs, h => by simp [choices, List.eq_nil_of_length_eq_zero h]
  | n + 1, zs, h => by
    have ne : zs ≠ [] := by intro e; simp [e] at h
    have ih : zs.dropLast ∈ choices n := mem_choices (by simp [h])
    have e := List.dropLast_concat_getLast ne
    simp only [choices, List.mem_append, List.mem_map]
    cases hl : zs.getLast ne with
    | false => exact .inl ⟨_, ih, by rw [← hl, e]⟩
    | true => exact .inr ⟨_, ih, by rw [← hl, e]⟩

theorem mapM_same {α β} {f g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → (xs.mapM g = some ys ↔ ∀ x ∈ xs, f x = g x)
  | [], ys, h => by simp only [List.mapM_nil] at h ⊢; simp [h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    have ih := mapM_same (g := g) hzs
    constructor
    · rintro ⟨y', hy', zs', hzs', e⟩
      cases e
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · rw [hy, hy']
      · exact ih.1 hzs' z hz
    · intro all
      exact ⟨y, by rw [← all x (List.mem_cons_self ..)]; exact hy, zs, ih.2 fun z hz => all z (List.mem_cons_of_mem _ hz), rfl⟩

theorem some_of_mapM {α β} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, _, _, hx => (nomatch hx)
  | x :: xs, ys, h, z, hz => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, zs, hzs, _⟩ := h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, hy⟩
    · exact some_of_mapM hzs z hz

/-- **Two levels have one text if and only if they are the same universe for all values of the parameters, place by place.** -/
theorem meaning_iff {ps ps' : List Nat} {l l' : Level} {m m' : List (Parts n)} (hm : meaning n ps l = some m) (hm' : meaning n ps' l' = some m') :
    m = m' ↔ ∀ σ : Fin n → Nat, l.eval (given ps σ) = l'.eval (given ps' σ) := by
  constructor
  · rintro rfl σ
    let zs := (List.finRange n).map fun i => σ i == 0
    have at_ : ∀ i : Fin n, zs.getD i false = (σ i == 0) := by intro i; simp [zs, List.getD]
    have fits : Fits (fun i : Fin n => zs.getD i false) σ := by intro i; simp only [at_, beq_iff_eq]
    have mem : zs ∈ choices n := mem_choices (by simp [zs])
    have e := (mapM_same hm).1 hm' zs mem
    obtain ⟨r, hr⟩ := some_of_mapM hm zs mem
    have hr' := hr
    rw [e] at hr'
    simp only [Option.map_eq_some_iff] at hr hr'
    obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨q, hq, e⟩ := hr'
    obtain ⟨op, ip⟩ := parts_right fits l hp
    obtain ⟨oq, iq⟩ := parts_right fits l' hq
    have ip := least_right fits op ip
    have iq := least_right fits oq iq
    rw [e] at iq
    exact ip.unique iq
  · intro all
    suffices h : meaning n ps' l' = some m by rw [h] at hm'; exact Option.some.inj hm'
    refine (mapM_same hm).2 fun zs mem => ?_
    obtain ⟨r, hr⟩ := some_of_mapM hm zs mem
    obtain ⟨r', hr'⟩ := some_of_mapM hm' zs mem
    simp only [Option.map_eq_some_iff] at hr hr'
    obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨q, hq, rfl⟩ := hr'
    simp only [hp, hq, Option.map_some, Option.some.injEq]
    have fits0 : Fits (fun i : Fin n => zs.getD i false) fun i => if zs.getD i false then 0 else 1 := by intro i; cases h : zs.getD i false <;> simp
    have op := (parts_right fits0 l hp).1
    have oq := (parts_right fits0 l' hq).1
    have o : ∀ {p : Parts n}, Only (fun i : Fin n => zs.getD i false) p → Only (fun i : Fin n => zs.getD i false) (least p) := by
      intro p h i k hk; rw [least_plus] at hk; exact h i k hk
    refine least_unique (o op) (o oq) (least_number p) (least_number q) fun σ hσ => ?_
    refine ⟨_, least_right hσ op (parts_right hσ l hp).2, ?_⟩
    rw [all σ]
    exact least_right hσ oq (parts_right hσ l' hq).2

end KernelLevels

#print axioms KernelLevels.meaning_iff
