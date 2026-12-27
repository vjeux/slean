import TasksAsLeans.Frame3

/-!
# A run made of pieces

`Seg P a l b`: from `a` to `b` by the steps `l`, each with who moves. `pieces`: an endless sequence of such pieces is a run. That's `Run`'s form, with
nothing said yet about who's fair.
-/

namespace Tasks

section general
variable {S W : Type} {moves : S → W → Option S}

/-- Some steps, one after the other. -/
inductive Path (moves : S → W → Option S) : S → List (S × W) → S → Prop where
  | nil {a} : Path moves a [] a
  | cons {a b c w l} (h : moves a w = some b) (t : Path moves b l c) : Path moves a ((a, w) :: l) c

theorem Path.append {a b c : S} {l l' : List (S × W)} (h : Path moves a l b) (k : Path moves b l' c) : Path moves a (l ++ l') c := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h (ih k)

/-- The state before the `i`-th step, and after the last one. -/
def at' (b : S) : List (S × W) → Nat → S
  | [], _ => b
  | (a, _) :: _, 0 => a
  | _ :: l, i + 1 => at' b l i

theorem Path.first {a b : S} {l : List (S × W)} (h : Path moves a l b) : at' b l 0 = a := by cases h <;> rfl
theorem Path.last {a b : S} {l : List (S × W)} (h : Path moves a l b) : at' b l l.length = b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih
theorem Path.step {a b : S} {l : List (S × W)} (h : Path moves a l b) : ∀ i (hi : i < l.length), at' b l i = l[i].1 ∧ moves l[i].1 l[i].2 = some (at' b l (i + 1)) := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons h t ih =>
    intro i hi
    cases i with
    | zero => exact ⟨rfl, by show moves _ _ = some (at' _ _ 0); rw [t.first]; exact h⟩
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- Endless pieces: `st k` to `st (k + 1)` by `l k`. A piece may be empty: then the run stays for one step. -/
structure Chain (moves : S → W → Option S) where
  st : Nat → S
  l : Nat → List (S × W)
  path : ∀ k, Path moves (st k) (l k) (st (k + 1))

variable (c : Chain moves)

/-- How long the piece `k` is in the run. -/
def Chain.len (k : Nat) : Nat := max 1 (c.l k).length
/-- Where it begins. -/
def Chain.pos (c : Chain moves) : Nat → Nat
  | 0 => 0
  | k + 1 => Chain.pos c k + c.len k

theorem Chain.len_pos (k : Nat) : 0 < c.len k := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
theorem Chain.pos_lt (k : Nat) : c.pos k < c.pos (k + 1) := Nat.lt_add_of_pos_right (c.len_pos k)
theorem Chain.pos_mono {i j : Nat} (h : i ≤ j) : c.pos i ≤ c.pos j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (c.pos_lt _))
theorem Chain.le_pos (k : Nat) : k ≤ c.pos k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (c.pos_lt k)

/-- Which piece the step `n` is in, and where in it. -/
theorem Chain.find (n : Nat) : ∃ k i, i < c.len k ∧ n = c.pos k + i := by
  induction n with
  | zero => exact ⟨0, 0, c.len_pos 0, rfl⟩
  | succ n ih =>
    obtain ⟨k, i, h, e⟩ := ih
    by_cases h' : i + 1 < c.len k
    · exact ⟨k, i + 1, h', by rw [e]; rfl⟩
    · refine ⟨k + 1, 0, c.len_pos _, ?_⟩
      have : i + 1 = c.len k := Nat.le_antisymm h (Nat.le_of_not_lt h')
      rw [e]; show c.pos k + i + 1 = c.pos k + c.len k + 0
      rw [← this]; rfl

theorem Chain.find_uniq {k i k' i' : Nat} (h : i < c.len k) (h' : i' < c.len k') (e : c.pos k + i = c.pos k' + i') : k = k' ∧ i = i' := by
  have lt : ∀ {a b x y : Nat}, x < c.len a → c.pos a + x = c.pos b + y → ¬ a < b := fun {a b x y} hx e q => by
    have h1 : c.pos (a + 1) ≤ c.pos b := c.pos_mono q
    have h2 : c.pos (a + 1) = c.pos a + c.len a := rfl
    omega
  have : k = k' := Nat.le_antisymm (Nat.le_of_not_lt (lt h' e.symm)) (Nat.le_of_not_lt (lt h e))
  subst this
  exact ⟨rfl, Nat.add_left_cancel e⟩

noncomputable def Chain.piece (n : Nat) : Nat := (c.find n).choose
noncomputable def Chain.off (n : Nat) : Nat := (c.find n).choose_spec.choose
theorem Chain.off_lt (n : Nat) : c.off n < c.len (c.piece n) := (c.find n).choose_spec.choose_spec.1
theorem Chain.is (n : Nat) : n = c.pos (c.piece n) + c.off n := (c.find n).choose_spec.choose_spec.2
theorem Chain.piece_is {k i : Nat} (h : i < c.len k) : c.piece (c.pos k + i) = k ∧ c.off (c.pos k + i) = i := by
  have ⟨a, b⟩ := c.find_uniq h (c.off_lt _) (c.is (c.pos k + i))
  exact ⟨a.symm, b.symm⟩

noncomputable def Chain.at_ (n : Nat) : S := at' (c.st (c.piece n + 1)) (c.l (c.piece n)) (c.off n)
noncomputable def Chain.who (n : Nat) : Option W := (c.l (c.piece n))[c.off n]?.map (·.2)

theorem Chain.at_is {k i : Nat} (h : i < c.len k) : c.at_ (c.pos k + i) = at' (c.st (k + 1)) (c.l k) i := by
  unfold Chain.at_; obtain ⟨a, b⟩ := c.piece_is h; rw [a, b]
theorem Chain.who_is {k i : Nat} (h : i < c.len k) : c.who (c.pos k + i) = (c.l k)[i]?.map (·.2) := by
  unfold Chain.who; obtain ⟨a, b⟩ := c.piece_is h; rw [a, b]

/-- At the beginning of the piece `k` the run is in `st k`. -/
theorem Chain.at_pos (k : Nat) : c.at_ (c.pos k) = c.st k := by
  have := c.at_is (c.len_pos k); rw [Nat.add_zero] at this
  rw [this]; exact (c.path k).first

/-- **The run.** -/
noncomputable def Chain.run : Run S W (c.st 0) moves where
  at_ := c.at_
  who := c.who
  begins := c.at_pos 0
  goes := fun n => by
    obtain ⟨k, i, h, e⟩ := c.find n
    subst e
    rw [c.who_is h, c.at_is h]
    -- the state after it
    have next : i + 1 ≤ (c.l k).length → c.at_ (c.pos k + i + 1) = at' (c.st (k + 1)) (c.l k) (i + 1) := fun hi => by
      by_cases h' : i + 1 < c.len k
      · exact c.at_is h'
      · have e1 : i + 1 = c.len k := Nat.le_antisymm h (Nat.le_of_not_lt h')
        have e2 : (c.l k).length = i + 1 := Nat.le_antisymm (by rw [e1]; exact Nat.le_max_right _ _) hi
        have e3 : c.pos k + i + 1 = c.pos (k + 1) := by show c.pos k + i + 1 = c.pos k + c.len k; rw [← e1]; rfl
        rw [e3, c.at_pos, ← e2, (c.path k).last]
    by_cases hl : i < (c.l k).length
    · obtain ⟨h1, h2⟩ := (c.path k).step i hl
      rw [List.getElem?_eq_getElem hl]
      simp only [Option.map_some]
      rw [next hl, h1]; exact h2
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)]
      -- an empty piece
      have l0 : (c.l k).length = 0 := by
        have : c.len k = max 1 (c.l k).length := rfl
        omega
      have ln : c.l k = [] := List.eq_nil_of_length_eq_zero l0
      have i0 : i = 0 := by have : c.len k = max 1 (c.l k).length := rfl; omega
      subst i0
      have hp := c.path k
      rw [ln] at hp
      have e1 : ∀ {a b : S}, Path moves a [] b → a = b := fun h => by cases h; rfl
      have e1 := e1 hp
      have e3 : c.pos k + 0 + 1 = c.pos (k + 1) := by show _ = c.pos k + c.len k; have : c.len k = 1 := by show max 1 _ = 1; rw [l0]; rfl
                                                      rw [this]
      show c.at_ (c.pos k + 0 + 1) = _
      rw [e3, c.at_pos, ln]; rfl

/-- A step that's in the run is in a piece, and the other way round. -/
theorem Chain.who_mem {k : Nat} {x : S × W} (h : x ∈ c.l k) : ∃ m, c.pos k ≤ m ∧ c.run.who m = some x.2 ∧ c.run.at_ m = x.1 := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have lt : i < c.len k := Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)
  refine ⟨c.pos k + i, Nat.le_add_right _ _, ?_, ?_⟩
  · show c.who _ = _; rw [c.who_is lt, List.getElem?_eq_getElem hi, e]; rfl
  · show c.at_ _ = _; rw [c.at_is lt, ((c.path k).step i hi).1, e]

/-- **Where a state of the run is:** before a step of a piece, or at the end of one that's empty. -/
theorem Chain.at_cases (n : Nat) : ∃ k, k ≤ n ∧ c.pos k ≤ n ∧ n < c.pos (k + 1) ∧
    ((c.l k = [] ∧ c.run.at_ n = c.st k ∧ c.run.who n = none) ∨
      ∃ l1 a w l2, c.l k = l1 ++ (a, w) :: l2 ∧ c.run.at_ n = a ∧ c.run.who n = some w ∧ Path moves a ((a, w) :: l2) (c.st (k + 1)) ∧ Path moves (c.st k) l1 a) := by
  obtain ⟨k, i, h, e⟩ := c.find n
  have h2 : c.pos (k + 1) = c.pos k + c.len k := rfl
  refine ⟨k, by have := c.le_pos k; omega, by omega, by omega, ?_⟩
  subst e
  by_cases hl : i < (c.l k).length
  · right
    have split : ∀ {a b : S} {l : List (S × W)}, Path moves a l b → ∀ i (hi : i < l.length), Path moves a (l.take i) l[i].1 ∧ Path moves l[i].1 (l.drop i) b := fun h => by
      induction h with
      | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | cons h t ih =>
        intro i hi
        cases i with
        | zero => exact ⟨.nil, .cons h t⟩
        | succ i => have ⟨x, y⟩ := ih i (Nat.lt_of_succ_lt_succ hi); exact ⟨.cons h x, y⟩
    have ⟨p1, p2⟩ := split (c.path k) i hl
    have ed : (c.l k).drop i = (c.l k)[i] :: (c.l k).drop (i + 1) := List.drop_eq_getElem_cons hl
    refine ⟨(c.l k).take i, (c.l k)[i].1, (c.l k)[i].2, (c.l k).drop (i + 1), ?_, ?_, ?_, ?_, p1⟩
    · show _ = _ ++ (c.l k)[i] :: _; rw [← ed, List.take_append_drop]
    · show c.at_ _ = _; rw [c.at_is h, ((c.path k).step i hl).1]
    · show c.who _ = _; rw [c.who_is h, List.getElem?_eq_getElem hl]; rfl
    · rw [ed] at p2; exact p2
  · left
    have l0 : (c.l k).length = 0 := by have : c.len k = max 1 (c.l k).length := rfl; omega
    have ln : c.l k = [] := List.eq_nil_of_length_eq_zero l0
    have i0 : i = 0 := by have : c.len k = max 1 (c.l k).length := rfl; omega
    subst i0
    refine ⟨ln, c.at_pos k, ?_⟩
    show c.who _ = _; rw [c.who_is h, ln]; rfl

/-- Something that changes at most once in a piece, from what it was before to what it is after, does so in the run, too. -/
theorem Chain.between {α : Type} (μ : S → α) (k : Nat) (h : ∃ l1 l2, c.l k = l1 ++ l2 ∧ (∀ x ∈ l1, μ x.1 = μ (c.st k)) ∧ ∀ x ∈ l2, μ x.1 = μ (c.st (k + 1))) :
    ∃ m, c.pos k ≤ m ∧ m ≤ c.pos (k + 1) ∧ (∀ n, c.pos k ≤ n → n < m → μ (c.run.at_ n) = μ (c.st k)) ∧ ∀ n, m ≤ n → n ≤ c.pos (k + 1) → μ (c.run.at_ n) = μ (c.st (k + 1)) := by
  obtain ⟨l1, l2, e, h1, h2⟩ := h
  have ep : c.pos (k + 1) = c.pos k + c.len k := rfl
  have el : c.len k = max 1 (c.l k).length := rfl
  have len : (c.l k).length = l1.length + l2.length := by rw [e, List.length_append]
  have inl : ∀ i (hi : i < (c.l k).length), μ (c.run.at_ (c.pos k + i)) = μ (c.l k)[i].1 := fun i hi => by
    have lt : i < c.len k := by omega
    show μ (c.at_ _) = _
    rw [c.at_is lt, ((c.path k).step i hi).1]
  refine ⟨c.pos k + l1.length, by omega, by omega, fun n l l' => ?_, fun n l l' => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, n = c.pos k + i := ⟨n - c.pos k, by omega⟩
    have hi : i < l1.length := by omega
    rw [inl i (by omega)]
    refine h1 _ ?_
    simp only [e, List.getElem_append_left hi]; exact List.getElem_mem hi
  · by_cases q : n = c.pos (k + 1)
    · rw [q]; show μ (c.at_ _) = _; rw [c.at_pos]
    · obtain ⟨i, rfl⟩ : ∃ i, n = c.pos k + i := ⟨n - c.pos k, by omega⟩
      by_cases hi : i < (c.l k).length
      · rw [inl i hi]
        refine h2 _ ?_
        have hi1 : l1.length ≤ i := by omega
        simp only [e, List.getElem_append_right hi1]; exact List.getElem_mem _
      · -- the piece is empty
        have l0 : (c.l k).length = 0 := by omega
        have ln : c.l k = [] := List.eq_nil_of_length_eq_zero l0
        have i0 : i = 0 := by omega
        subst i0
        show μ (c.at_ _) = _
        rw [c.at_is (c.len_pos k), ln]; rfl

end general

/-! ## Official Lean's steps, as pieces -/

variable {M L V : Type} {P : Prog M L V}

/-- A piece of official Lean's: where a worker could come he comes, nobody's thread is taken for another one's, and the memory is the one before, and from some step on the one after. -/
structure Piece (P : Prog M L V) (a : State M L V) (l : List (State M L V × Official.Who)) (b : State M L V) : Prop where
  path : Path (Official.moves P) a l b
  quiet : ∀ x ∈ l, x.2 = .idle ∨ Official.comes x.1 = none
  calm : ∀ x ∈ l, Calm P x.1 x.2
  mem : ∃ l1 l2, l = l1 ++ l2 ∧ (∀ x ∈ l1, x.1.mem = a.mem) ∧ ∀ x ∈ l2, x.1.mem = b.mem

theorem Piece.mem_or {a b : State M L V} {l : List (State M L V × Official.Who)} (p : Piece P a l b) : ∀ x ∈ l, x.1.mem = a.mem ∨ x.1.mem = b.mem := fun x hx => by
  obtain ⟨l1, l2, e, h1, h2⟩ := p.mem
  rw [e] at hx
  exact (List.mem_append.mp hx).imp (h1 x) (h2 x)

theorem Follows.piece {a b : State M L V} (h : Follows P a b) : ∃ l, Piece P a l b ∧ b.mem = a.mem ∧ ∀ x ∈ l, x.1.mem = a.mem := by
  induction h with
  | refl => exact ⟨[], ⟨.nil, by simp, by simp, [], [], rfl, by simp, by simp⟩, rfl, by simp⟩
  | @step a b c w h q t m n ih =>
    obtain ⟨l, p, e, al⟩ := ih
    have al' : ∀ x ∈ (a, w) :: l, x.1.mem = a.mem := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (al x hx).trans m
    refine ⟨(a, w) :: l, ⟨.cons h p.path, fun x hx => ?_, fun x hx => ?_, _, [], (List.append_nil _).symm, al', by simp⟩, e.trans m, al'⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact q
      · exact p.quiet x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact n
      · exact p.calm x hx

theorem By.piece {a b : State M L V} {w : Official.Who} (h : By P w a b) : ∃ l, Piece P a l b ∧ ∃ c, (c, w) ∈ l := by
  obtain ⟨c, d, f, m, q, n, g⟩ := h
  obtain ⟨l1, p1, e1, a1⟩ := f.piece
  obtain ⟨l2, p2, e2, a2⟩ := g.piece
  refine ⟨l1 ++ (c, w) :: l2, ⟨p1.path.append (.cons m p2.path), fun x hx => ?_, fun x hx => ?_, l1 ++ [(c, w)], l2, by simp, fun x hx => ?_, fun x hx => (a2 x hx).trans e2.symm⟩, c, by simp⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact p1.quiet x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact q
      · exact p2.quiet x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact p1.calm x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact n
      · exact p2.calm x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    · rw [List.mem_singleton.mp hx]; exact e1

end Tasks

#print axioms Tasks.Chain.run
#print axioms Tasks.Chain.at_cases
#print axioms Tasks.By.piece
