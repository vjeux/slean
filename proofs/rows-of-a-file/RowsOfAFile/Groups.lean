import RowsOfAFile.Found

/-!
# Which rows are cut into pieces: the groups

The loops over groups and tables in `of_rows` of `write.rs`, and what `order.rs` gives them.
-/

namespace RowsOfAFile

open Out

/-! ## As it's written -/

/-- `IN_A_GROUP`, by the tables' numbers. -/
def IN_A_GROUP : List Nat := [12, 10, 0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 13, 11, 14, 15, 16, 17]

/-- `shift`. -/
def shiftOf (t : Nat) (fromEndToEnd : Bool) : Nat :=
  if t = 4 ∨ t = 8 then 11 + 2 * fromEndToEnd.toNat else if t = 0 then 11 else if t = 14 then 2 else 10

/-- `module::SHOWN`. -/
def SHOWN : List Nat := [0, 3, 4, 1, 2]

/-- An entry of `Order::ends`: a group, and of each table how many rows are numbered at its end. -/
structure Ending where
  group : Nat
  ends : Nat → Nat

/-- Which rows of the table `t` the group `g` has: `(from, to)` in `of_rows`. `last` is how many were numbered at the end of the group before, `levels` the constants of the first module's three levels. (`Group::Statement` is 2, `Code` 5, `Rest` 7, `REST` 255.) -/
def rowsIn (count : Nat → Nat) (levels : List (Nat × Nat)) (isLibrary : Bool) (last : Nat → Nat) (g : Ending) (t : Nat) : Nat × Nat :=
  if t = 10 ∧ isLibrary = false then if g.group % 2 = 0 then ((SHOWN[g.group / 2]?).bind fun l => levels[l]?).getD (0, 0) else (0, 0)
  else if (t = 10 ∨ t = 12) ∧ isLibrary = true ∧ g.group = 2 then (0, count t)
  else if t = 13 ∧ isLibrary = true ∧ g.group = 5 then (0, count t)
  else if (t = 12 ∨ t = 13) ∧ isLibrary = false ∧ g.group = 255 then (0, count t)
  else if (t = 11 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17) ∧ (g.group = 7 ∧ isLibrary = true ∨ g.group = 255) then (0, count t)
  else (last t, g.ends t)

/-- `from_end_to_end`: whether the group is read as a whole. -/
def isWhole (isLibrary : Bool) (group : Nat) : Bool := !isLibrary || !(group = 2 ∨ group = 3 ∨ group = 4 ∨ group = 5 : Bool)

/-- An entry of `runs` in `of_rows`. -/
structure Stretch where
  table : Nat
  group : Nat
  first : Nat
  last : Nat
  shift : Nat

/-- What a group has of some tables. -/
def stretchesIn (count : Nat → Nat) (levels : List (Nat × Nat)) (isLibrary : Bool) (last : Nat → Nat) (g : Ending) (tables : List Nat) : List Stretch :=
  tables.flatMap fun t => if (rowsIn count levels isLibrary last g t).1 < (rowsIn count levels isLibrary last g t).2 then
    [⟨t, g.group, (rowsIn count levels isLibrary last g t).1, (rowsIn count levels isLibrary last g t).2, shiftOf t (isWhole isLibrary g.group)⟩] else []

/-- The two loops that make `runs`. -/
def stretches (count : Nat → Nat) (levels : List (Nat × Nat)) (isLibrary : Bool) : (last : Nat → Nat) → List Ending → List Stretch
  | _, [] => []
  | last, g :: l => stretchesIn count levels isLibrary last g IN_A_GROUP ++ stretches count levels isLibrary g.ends l

/-- `blocks`, and the pieces of each: `long` says of a table's rows from one to another whether they've more than `MOST_UNPACKED` bytes. -/
def piecesOf (long : Nat → Nat → Nat → Bool) (l : List Stretch) : List Piece := l.flatMap fun x => blocks (long x.table) x.table x.group x.shift x.first x.last

/-! ## Each table's pieces follow each other -/

theorem shiftOf_le (t : Nat) (e : Bool) : shiftOf t e ≤ 13 := by
  have : e.toNat ≤ 1 := Bool.toNat_le e
  unfold shiftOf
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- One behind the other, from the row `a` to the row `b`; those that have no rows don't count. -/
def Chain : (a : Nat) → List (Nat × Nat) → (b : Nat) → Prop
  | a, [], b => a = b
  | a, x :: l, b => if x.1 < x.2 then x.1 = a ∧ Chain x.2 l b else Chain a l b

/-- What each group has of the table `t`. -/
def givenOf (count : Nat → Nat) (levels : List (Nat × Nat)) (isLibrary : Bool) (t : Nat) : (last : Nat → Nat) → List Ending → List (Nat × Nat)
  | _, [] => []
  | last, g :: l => rowsIn count levels isLibrary last g t :: givenOf count levels isLibrary t g.ends l

theorem piecesOf_append (long : Nat → Nat → Nat → Bool) (a b : List Stretch) : piecesOf long (a ++ b) = piecesOf long a ++ piecesOf long b := by simp [piecesOf]

theorem stretchesIn_tables {count : Nat → Nat} {levels : List (Nat × Nat)} {isLibrary : Bool} {last : Nat → Nat} {g : Ending} {tables : List Nat} : ∀ x ∈ stretchesIn count levels isLibrary last g tables, x.table ∈ tables ∧ x.first < x.last ∧ x.shift ≤ 13 ∧ x.group = g.group := by
  intro x hx
  obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
  split at hx
  · next c => simp only [List.mem_singleton] at hx; subst hx; exact ⟨hu, c, shiftOf_le _ _, rfl⟩
  · simp at hx

theorem piecesOf_tables {long : Nat → Nat → Nat → Bool} {l : List Stretch} (h : ∀ x ∈ l, x.first < x.last ∧ x.shift ≤ 13) : ∀ p ∈ piecesOf long l, ∃ x ∈ l, p.table = x.table ∧ p ∈ blocks (long x.table) x.table x.group x.shift x.first x.last := by
  intro p hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨h1, h2⟩ := h x hx
  exact ⟨x, hx, (blocks_follow (Nat.le_of_lt h1) (by omega)).2 p hp, hp⟩

/-- What a group has of a table is one stretch, if anything. -/
theorem stretchesIn_follow {count : Nat → Nat} {levels : List (Nat × Nat)} {isLibrary : Bool} {last : Nat → Nat} {g : Ending} {long : Nat → Nat → Nat → Bool} {t a b : Nat} {tables : List Nat} (once : tables.Nodup) (m : t ∈ tables)
    (h : if (rowsIn count levels isLibrary last g t).1 < (rowsIn count levels isLibrary last g t).2 then (rowsIn count levels isLibrary last g t).1 = a ∧ (rowsIn count levels isLibrary last g t).2 = b else a = b) :
    Follow t a (piecesOf long (stretchesIn count levels isLibrary last g tables)) b := by
  have none_ : ∀ (l : List Nat) (x : Nat), t ∉ l → Follow t x (piecesOf long (stretchesIn count levels isLibrary last g l)) x := fun l x n => by
    refine Follow.none fun p hp => ?_
    obtain ⟨y, hy, e, -⟩ := piecesOf_tables (fun x hx => ⟨(stretchesIn_tables x hx).2.1, (stretchesIn_tables x hx).2.2.1⟩) p hp
    rw [e]
    exact fun c => n (c ▸ (stretchesIn_tables y hy).1)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem m
  have e : stretchesIn count levels isLibrary last g (u ++ t :: v) = stretchesIn count levels isLibrary last g u ++ (stretchesIn count levels isLibrary last g [t] ++ stretchesIn count levels isLibrary last g v) := by simp [stretchesIn]
  have n1 : t ∉ u := fun c => (List.nodup_append.mp once).2.2 t c t List.mem_cons_self rfl
  have n2 : t ∉ v := (List.nodup_cons.mp (List.nodup_append.mp once).2.1).1
  rw [e, piecesOf_append, piecesOf_append]
  refine (none_ u a n1).append (Follow.append (b := b) ?_ (none_ v b n2))
  simp only [stretchesIn, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  split at h
  · next c =>
    rw [ite_eq_left c]
    simp only [piecesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := (blocks_follow (long := long t) (t := t) (g := g.group) (Nat.le_of_lt c) (s := shiftOf t (isWhole isLibrary g.group)) (by have := shiftOf_le t (isWhole isLibrary g.group); omega)).1
    rw [h.1, h.2] at this ⊢
    exact this
  · next c =>
    rw [ite_eq_right c]
    exact h

theorem stretches_follow {count : Nat → Nat} {levels : List (Nat × Nat)} {isLibrary : Bool} {long : Nat → Nat → Nat → Bool} {t a b : Nat} {last : Nat → Nat} {l : List Ending} (ht : t < TABLES) (h : Chain a (givenOf count levels isLibrary t last l) b) :
    Follow t a (piecesOf long (stretches count levels isLibrary last l)) b := by
  induction l generalizing a last with
  | nil => exact h
  | cons g l ih =>
    rw [stretches, piecesOf_append]
    have once : IN_A_GROUP.Nodup := by decide
    have mem : t ∈ IN_A_GROUP := by
      have : ∀ t, t < 18 → t ∈ IN_A_GROUP := by decide
      exact this t ht
    simp only [givenOf, Chain] at h
    split at h
    · next c => exact (stretchesIn_follow (b := (rowsIn count levels isLibrary last g t).2) once mem (by rw [ite_eq_left c]; exact ⟨h.1, rfl⟩)).append (ih h.2)
    · next c => exact (stretchesIn_follow (b := a) once mem (by rw [ite_eq_right c])).append (ih h)

/-- What `of_module` and `of_library` give: which groups there are, in their order (a library's are `Group`'s, a module's two for each official file and `REST`). Each table's numbers only go up, and at the last group's end all rows have one; the tables from `Const` on have none here. -/
structure Endings (count : Nat → Nat) (isLibrary : Bool) (l : List Ending) : Prop where
  groups : l.map Ending.group = if isLibrary = true then [0, 1, 2, 3, 4, 5, 6, 7] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 255]
  up : l.Pairwise fun a b => ∀ t, a.ends t ≤ b.ends t
  all : ∀ e, l.getLast? = some e → ∀ t, t < 10 → e.ends t = count t
  none_ : ∀ e ∈ l, ∀ t, 10 ≤ t → e.ends t = 0

/-- **Each table's pieces follow each other, from its first row to its last.** -/
theorem all_follow {count : Nat → Nat} {levels : List (Nat × Nat)} {isLibrary : Bool} {long : Nat → Nat → Nat → Bool} {l : List Ending} (h : Endings count isLibrary l) (own : isLibrary = false → levels.length = 3 ∧ Chain 0 levels (count 10)) {t : Nat} (ht : t < TABLES) :
    Follow t 0 (piecesOf long (stretches count levels isLibrary (fun _ => 0) l)) (count t) := by
  refine stretches_follow ht ?_
  by_cases small : t < 10
  · -- the rows that `order.rs` numbers: each group has those from the end of the one before to its own
    have its : ∀ last g, rowsIn count levels isLibrary last g t = (last t, g.ends t) := fun last g => by
      unfold rowsIn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have key : ∀ (l : List Ending) (last : Nat → Nat), (∀ g ∈ l, last t ≤ g.ends t) → (l.Pairwise fun a b => ∀ t, a.ends t ≤ b.ends t) → (∀ e, l.getLast? = some e → e.ends t = count t) → (l = [] → last t = count t) → Chain (last t) (givenOf count levels isLibrary t last l) (count t) := by
      intro l
      induction l with
      | nil => intro last _ _ _ e; exact e rfl
      | cons g l ih =>
        intro last low up end_ _
        obtain ⟨u1, u2⟩ := List.pairwise_cons.mp up
        have next := ih g.ends (fun x hx => u1 x hx t) u2 (fun e he => end_ e (by
          cases l with
          | nil => simp at he
          | cons a b => rw [List.getLast?_cons_cons]; exact he)) (fun e => by subst e; exact end_ g rfl)
        simp only [givenOf, Chain, its]
        split
        · exact ⟨trivial, next⟩
        · have : last t = g.ends t := by have := low g List.mem_cons_self; omega
          rw [this]; exact next
    refine key l (fun _ => 0) (fun g _ => Nat.zero_le _) h.up (fun e he => h.all e he t small) fun e => ?_
    subst e
    have := h.groups
    split at this <;> simp at this
  · -- those that are cut otherwise: a group has all of them, or a module's levels one each
    have zero : ∀ g ∈ l, g.ends t = 0 := fun g hg => h.none_ g hg t (by omega)
    cases isLibrary with
    | true =>
      have g := h.groups
      simp only [↓reduceIte] at g
      obtain ⟨g0, l, rfl, h0, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g1, l, rfl, h1, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g2, l, rfl, h2, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g3, l, rfl, h3, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g4, l, rfl, h4, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g5, l, rfl, h5, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g6, l, rfl, h6, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g7, l, rfl, h7, g⟩ := List.map_eq_cons_iff.mp g
      have e := List.map_eq_nil_iff.mp g
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at zero
      obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := zero
      have t18 : t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 := by unfold TABLES at ht; omega
      rcases t18 with e | e | e | e | e | e | e | e <;> subst e <;> simp [givenOf, Chain, rowsIn, h0, h1, h2, h3, h4, h5, h6, h7, z0, z1, z2, z3, z4, z5, z6, z7] <;> omega
    | false =>
      have g := h.groups
      simp only [Bool.false_eq_true, ↓reduceIte] at g
      obtain ⟨g0, l, rfl, h0, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g1, l, rfl, h1, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g2, l, rfl, h2, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g3, l, rfl, h3, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g4, l, rfl, h4, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g5, l, rfl, h5, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g6, l, rfl, h6, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g7, l, rfl, h7, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g8, l, rfl, h8, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g9, l, rfl, h9, g⟩ := List.map_eq_cons_iff.mp g
      obtain ⟨g10, l, rfl, h10, g⟩ := List.map_eq_cons_iff.mp g
      have e := List.map_eq_nil_iff.mp g
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at zero
      obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := zero
      have t18 : t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 := by unfold TABLES at ht; omega
      rcases t18 with e | e | e | e | e | e | e | e <;> subst e
      · obtain ⟨len, ch⟩ := own rfl
        match levels, len with
        | [x, y, z], _ => simpa [givenOf, Chain, rowsIn, SHOWN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] using ch
      all_goals simp [givenOf, Chain, rowsIn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] <;> omega

end RowsOfAFile
