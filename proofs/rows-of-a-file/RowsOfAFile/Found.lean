import RowsOfAFile.Modules

/-!
# Found by a name's hash

`with` and `found` of `read.rs`, `index::Rows` of `rows.rs`: which rows of an index have a hash. The search begins near the place where the hash would be if all were spread evenly; it finds the same wherever it begins.
-/

namespace RowsOfAFile

open Out

/-- `take_while(|&i| u32_at(rows, 2 * i) == half)`, and the number behind each: `k` rows more, from the `i`-th on. -/
def takeSame (w : Words) (half : Nat) : (k i : Nat) → Out (List Nat)
  | 0, _ => ok []
  | k + 1, i => do
    let hash ← w.get (2 * i)
    if hash = half then do
      let v ← w.get (2 * i + 1)
      let l ← takeSame w half k (i + 1)
      ok (v :: l)
    else ok []

/-- `with`, of `n` rows. -/
def withHash (w : Words) (n half : Nat) : Out (List Nat) := do
  let first ← partition (fun i => do ok (decide ((← w.get (2 * i)) < half))) 0 n
  takeSame w half (n - first) first

/-- `Form::whole` of an index: where the row is, and what's worked out of its piece. -/
def Opened.whole (f : Opened) (j : Junk) (t id : Nat) (named : Bool) : Out (At × Words) :=
  if id ≥ (f.tables t).n then no else do
  let a ← rowAt (f.tables t) id
  let b ← f.bytes a.piece
  let w ← indexWork b (← idx (f.firsts t) a.ordinal) a.rows named (j.words (indexSize a.rows named))
  ok (a, w)

/-- `read::Found`: a row of an index, and its name, of a function; 0 for a constant, whose row says it. -/
structure InIndex where
  hash : Nat
  row : Nat
  name : Nat
deriving DecidableEq, Repr

/-- `index::near`: where among `n` hashes from `from_` to below `to` the hash would be. -/
def near (hash from_ to n : Nat) : Out Nat := do ok ((hash - from_) * n / max (← sub to from_) 1)

/-- `index::Rows::get`, of a piece's `rows` rows. (`Rows::of` cuts the words behind the pairs: there are the names, where they are `named`.) -/
def foundAt (w : Words) (rows : Nat) (named : Bool) (i : Nat) : Out InIndex := do
  let hash ← w.get (2 * i)
  let row ← w.get (2 * i + 1)
  let name ← (if named then w.get (2 * rows + i) else ok 0)
  ok ⟨hash, row, name⟩

/-- `index::Rows::first`. -/
def firstWith (w : Words) (rows half : Nat) : Out Nat := if rows = 0 then ok 0 else do
  let from_ ← w.get 0
  let to ← w.get (2 * (rows - 1))
  let at_ ← near half from_ (to + 1) rows
  partitionNear (fun i => do ok (decide ((← w.get (2 * i)) < half))) rows at_

/-- `take_while`: `k` rows more, from the `i`-th on, while `on` holds of their hashes. -/
def takeFound (w : Words) (rows : Nat) (named : Bool) (on : Nat → Bool) : (k i : Nat) → Out (List InIndex)
  | 0, _ => ok []
  | k + 1, i => do
    let f ← foundAt w rows named i
    if on f.hash = true then do ok (f :: (← takeFound w rows named on k (i + 1))) else ok []

/-- `index::Rows::with`, and the same in `Form::hashed`: from the first row on whose hash isn't below `half`. -/
def withFound (w : Words) (rows : Nat) (named : Bool) (half : Nat) (on : Nat → Bool) : Out (List InIndex) := do
  let first ← firstWith w rows half
  takeFound w rows named on (rows - first) first

/-- The loop in `Form::found` and in `Form::hashed`: `k` pieces more, from the `ordinal`-th on. (`found` first works out all of them.) -/
def Opened.foundLoop (f : Opened) (j : Junk) (t : Nat) (named : Bool) (half : Nat) (on : Nat → Bool) : (k ordinal : Nat) → Out (List InIndex)
  | 0, _ => ok []
  | k + 1, ordinal => do
    let first ← firstOf (f.tables t) ordinal
    let its ← f.whole j t first.first named
    let l ← withFound its.2 its.1.rows named half on
    let more ← f.foundLoop j t named half on k (ordinal + 1)
    ok (l ++ more)

/-- `Form::found`: the rows of the index `t` whose hash is `half`. -/
def Opened.found (f : Opened) (j : Junk) (t half : Nat) (named : Bool) : Out (List InIndex) := do
  let at_ ← near half 0 (2 ^ 32) (f.firsts t).length
  let to ← partitionNear (fun i => do ok (decide ((← idx (f.firsts t) i) ≤ half))) (f.firsts t).length at_
  let from_ ← partitionNear (fun i => do ok (decide ((← idx (f.firsts t) i) < half))) (f.firsts t).length to
  f.foundLoop j t named half (fun h => decide (h = half)) (to - (from_ - 1)) (from_ - 1)

/-- `Form::hashed`: the rows of the index `t` whose hashes are from `low` to `high`. -/
def Opened.hashed (f : Opened) (j : Junk) (t low high : Nat) (named : Bool) : Out (List InIndex) := do
  let begins ← partition (fun i => do ok (decide ((← idx (f.firsts t) i) < low))) 0 (f.firsts t).length
  let ends ← partition (fun i => do ok (decide ((← idx (f.firsts t) i) ≤ high))) 0 (f.firsts t).length
  f.foundLoop j t named low (fun h => decide (h ≤ high)) (ends - (begins - 1)) (begins - 1)

/-- What the rows have that have the hash. -/
def having (l : List (Nat × Nat)) (half : Nat) : List Nat := (l.filter fun r => r.1 = half).map (·.2)

theorem having_append (a b : List (Nat × Nat)) (half : Nat) : having (a ++ b) half = having a half ++ having b half := by simp [having]

theorem having_none {l : List (Nat × Nat)} {half : Nat} (h : ∀ r ∈ l, r.1 ≠ half) : having l half = [] := by
  unfold having
  rw [List.filter_eq_nil_iff.mpr fun r hr => by simpa using h r hr]; rfl

/-- The rows of an index, each with its name's number, where they have these: 0 where not. -/
def foundRows (l : List (Nat × Nat)) (names : List Nat) (named : Bool) : List InIndex := List.zipWith (fun r n => ⟨r.1, r.2, n⟩) l (if named then names else List.replicate l.length 0)

/-- Those that have the hash. -/
def finds (l : List InIndex) (half : Nat) : List InIndex := l.filter fun r => r.hash = half
/-- Those whose hash is from `low` to `high`. -/
def among (l : List InIndex) (low high : Nat) : List InIndex := l.filter fun r => low ≤ r.hash ∧ r.hash ≤ high

theorem among_one (l : List InIndex) (half : Nat) : among l half half = finds l half := by
  unfold among finds; congr; funext r; exact decide_eq_decide.mpr ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => by omega⟩
theorem among_append (a b : List InIndex) (low high : Nat) : among (a ++ b) low high = among a low high ++ among b low high := by simp [among]
theorem among_none {l : List InIndex} {low high : Nat} (h : ∀ r ∈ l, r.hash < low ∨ high < r.hash) : among l low high = [] := List.filter_eq_nil_iff.mpr fun r hr => by have := h r hr; simp; omega

theorem foundRows_at {l : List (Nat × Nat)} {names : List Nat} {named : Bool} {i : Nat} {x : InIndex} (h : (foundRows l names named)[i]? = some x) : ∃ r, l[i]? = some r ∧ x.hash = r.1 ∧ x.row = r.2 ∧ if named then names[i]? = some x.name else x.name = 0 := by
  unfold foundRows at h
  rw [List.getElem?_zipWith] at h
  split at h
  · next r n h1 h2 =>
    cases h
    refine ⟨r, h1, rfl, rfl, ?_⟩
    cases named with
    | true => exact h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      rw [List.getElem?_replicate] at h2
      split at h2 <;> simp_all
  · cases h
theorem length_foundRows {l : List (Nat × Nat)} {names : List Nat} {named : Bool} (h : named = true → names.length = l.length) : (foundRows l names named).length = l.length := by
  unfold foundRows
  cases named with
  | true => simp [h rfl]
  | false => simp
theorem foundRows_between {l : List (Nat × Nat)} {names : List Nat} {named : Bool} {x y : Nat} (_ : y ≤ l.length) : between (foundRows l names named) x y = foundRows (between l x y) (between names x y) named := by
  unfold foundRows between
  rw [List.drop_zipWith, List.take_zipWith]
  cases named with
  | true => rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, List.drop_replicate, List.take_replicate, List.length_take, List.length_drop]

/-- Its hashes don't go down. -/
def Rises (l : List InIndex) : Prop := ∀ (i j : Nat) (a b : InIndex), i ≤ j → l[i]? = some a → l[j]? = some b → a.hash ≤ b.hash

/-- What holds for some numbers and none behind them holds for those below some number. -/
theorem cut_at {p : Nat → Bool} {n : Nat} (down : ∀ i j, i ≤ j → j < n → p j = true → p i = true) : ∃ k, k ≤ n ∧ ∀ i, i < n → p i = decide (i < k) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih fun i j hij hj => down i j hij (by omega)
    by_cases c : p n = true
    · refine ⟨n + 1, Nat.le_refl _, fun i hi => ?_⟩
      rw [down i n (by omega) (by omega) c]; simp; omega
    · refine ⟨k, by omega, fun i hi => ?_⟩
      by_cases d : i = n
      · subst d; rw [show p i = false by simpa using c]; simp; omega
      · exact h i (by omega)

theorem InOrder.le {l : List (Nat × Nat)} (h : InOrder l) {i j : Nat} {a b : Nat × Nat} (hij : i ≤ j) (ha : l[i]? = some a) (hb : l[j]? = some b) : a.1 ≤ b.1 := by
  by_cases c : i = j
  · subst c; rw [ha] at hb; cases hb; exact Nat.le_refl _
  · have hi := (List.getElem?_eq_some_iff.mp ha)
    have hj := (List.getElem?_eq_some_iff.mp hb)
    obtain ⟨hi, ei⟩ := hi
    obtain ⟨hj, ej⟩ := hj
    have := List.pairwise_iff_getElem.mp h i j hi hj (by omega)
    rw [ei, ej] at this
    rcases this with g | g <;> omega

/-- **`with` finds the rows that have the hash,** all of them, in their order. -/
theorem withHash_is {w : Words} {l : List (Nat × Nat)} {half : Nat} (ord : InOrder l) (hw : ∀ (i : Nat) (r : Nat × Nat), l[i]? = some r → w.get (2 * i) = ok r.1 ∧ w.get (2 * i + 1) = ok r.2) : withHash w l.length half = ok (having l half) := by
  have at_ : ∀ i, i < l.length → ∃ r, l[i]? = some r := fun i hi => ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨k, hk, below⟩ := cut_at (p := fun i => match l[i]? with | some r => decide (r.1 < half) | none => false) (n := l.length) fun i j hij hj hp => by
    obtain ⟨a, ha⟩ := at_ i (by omega)
    obtain ⟨b, hb⟩ := at_ j hj
    simp only [ha, hb, decide_eq_true_eq] at hp ⊢
    have := ord.le hij ha hb; omega
  have part : partition (fun i => do ok (decide ((← w.get (2 * i)) < half))) 0 l.length = ok k := partition_is (fun i _ hi => by
    obtain ⟨a, ha⟩ := at_ i hi
    rw [(hw i a ha).1]
    have := below i hi
    simp only [ha] at this
    simp only [ok_then, this]) (Nat.zero_le _) hk
  have take : ∀ (n i : Nat), i + n = l.length → k ≤ i → takeSame w half n i = ok (having (l.drop i) half) := by
    intro n
    induction n with
    | zero => intro i hi _; rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ n ih =>
      intro i hi hki
      obtain ⟨a, ha⟩ := at_ i (by omega)
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp ha
      have ge : half ≤ a.1 := by
        have := below i (by omega)
        simp only [ha] at this
        have : ¬(a.1 < half) := by
          intro c
          rw [decide_eq_true c] at this
          have := of_decide_eq_true this.symm; omega
        omega
      rw [takeSame, (hw i a ha).1]
      simp only [ok_then]
      have dr : l.drop i = a :: l.drop (i + 1) := by rw [List.drop_eq_getElem_cons lt, e]
      split
      · next c =>
        rw [(hw i a ha).2]
        simp only [ok_then]
        rw [ih (i + 1) (by omega) (by omega), dr]
        simp only [ok_then, having, c, decide_true, List.filter_cons_of_pos, List.map_cons]
      · next c =>
        rw [having_none]
        intro r hr
        obtain ⟨m, hm⟩ := List.getElem?_of_mem hr
        rw [List.getElem?_drop] at hm
        have := ord.le (by omega : i ≤ i + m) ha hm
        omega
  unfold withHash
  rw [part]
  simp only [ok_then]
  rw [take (l.length - k) k (by omega) (Nat.le_refl _)]
  congr 1
  have : l = l.take k ++ l.drop k := (List.take_append_drop _ _).symm
  conv => rhs; rw [this]
  rw [having_append, having_none (l := l.take k), List.nil_append]
  intro r hr
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hr
  have lm : m < k := by have := (List.getElem?_eq_some_iff.mp hm).1; simp at this; omega
  rw [List.getElem?_take_of_lt lm] at hm
  have := below m (by omega)
  simp only [hm, decide_eq_decide] at this
  omega

theorem near_is {hash from_ to n : Nat} (h : from_ ≤ to) : near hash from_ to n = ok ((hash - from_) * n / max (to - from_) 1) := by unfold near; rw [sub_is h]; rfl

/-- **So does `Rows::with`,** each row with its name, and what stands for it in `Form::hashed`: from `half` to `high`, as long as `on` holds. -/
theorem withFound_is {w : Words} {l : List InIndex} {named : Bool} {half high : Nat} {on : Nat → Bool} (while_ : ∀ h, half ≤ h → on h = decide (h ≤ high)) (ord : Rises l) (hw : ∀ (i : Nat) (r : InIndex), l[i]? = some r → foundAt w l.length named i = ok r ∧ w.get (2 * i) = ok r.hash) : withFound w l.length named half on = ok (among l half high) := by
  have at_ : ∀ i, i < l.length → ∃ r, l[i]? = some r := fun i hi => ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨k, hk, below⟩ := cut_at (p := fun i => match l[i]? with | some r => decide (r.hash < half) | none => false) (n := l.length) fun i j hij hj hp => by
    obtain ⟨a, ha⟩ := at_ i (by omega)
    obtain ⟨b, hb⟩ := at_ j hj
    simp only [ha, hb, decide_eq_true_eq] at hp ⊢
    have := ord i j a b hij ha hb; omega
  have part : firstWith w l.length half = ok k := by
    unfold firstWith
    split
    · congr 1; omega
    · next some_ =>
      obtain ⟨a, ha⟩ := at_ 0 (by omega)
      obtain ⟨b, hb⟩ := at_ (l.length - 1) (by omega)
      have h0 := (hw 0 a ha).2
      rw [Nat.mul_zero] at h0
      rw [h0]
      simp only [ok_then]
      rw [(hw _ b hb).2]
      simp only [ok_then]
      rw [near_is (by have := ord 0 _ a b (Nat.zero_le _) ha hb; omega)]
      simp only [ok_then]
      exact partitionNear_is _ (fun i hi => by
        obtain ⟨a, ha⟩ := at_ i hi
        rw [(hw i a ha).2]
        have := below i hi
        simp only [ha] at this
        simp only [ok_then, this]) hk
  have take : ∀ (n i : Nat), i + n = l.length → k ≤ i → takeFound w l.length named on n i = ok (among (l.drop i) half high) := by
    intro n
    induction n with
    | zero => intro i hi _; rw [List.drop_eq_nil_of_le (by omega)]; rfl
    | succ n ih =>
      intro i hi hki
      obtain ⟨a, ha⟩ := at_ i (by omega)
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp ha
      have ge : half ≤ a.hash := by
        have := below i (by omega)
        simp only [ha] at this
        have : ¬(a.hash < half) := by
          intro c
          rw [decide_eq_true c] at this
          have := of_decide_eq_true this.symm; omega
        omega
      rw [takeFound, (hw i a ha).1]
      simp only [ok_then, while_ _ ge, decide_eq_true_eq]
      have dr : l.drop i = a :: l.drop (i + 1) := by rw [List.drop_eq_getElem_cons lt, e]
      split
      · next c =>
        rw [ih (i + 1) (by omega) (by omega), dr]
        simp only [ok_then, among]
        rw [List.filter_cons_of_pos (by simp; omega)]
      · next c =>
        rw [among_none]
        intro r hr
        obtain ⟨m, hm⟩ := List.getElem?_of_mem hr
        rw [List.getElem?_drop] at hm
        have := ord i (i + m) a r (by omega) ha hm
        omega
  unfold withFound
  rw [part]
  simp only [ok_then]
  rw [take (l.length - k) k (by omega) (Nat.le_refl _)]
  congr 1
  have : l = l.take k ++ l.drop k := (List.take_append_drop _ _).symm
  conv => rhs; rw [this]
  rw [among_append, among_none (l := l.take k), List.nil_append]
  intro r hr
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hr
  have lm : m < k := by have := (List.getElem?_eq_some_iff.mp hm).1; simp at this; omega
  rw [List.getElem?_take_of_lt lm] at hm
  have := below m (by omega)
  simp only [hm, decide_eq_decide] at this
  omega

theorem takeFound_calm {w : Words} {on : Nat → Bool} {n k i : Nat} {named : Bool} (hw : indexSize n named ≤ w.len) (h : i + k ≤ n) : Calm (takeFound w n named on k i) := by
  induction k generalizing i with
  | zero => exact calm_ok _
  | succ k ih =>
    have two : 2 * n + (if named then n else 0) ≤ w.len := hw
    have one : Calm (foundAt w n named i) := by
      unfold foundAt
      rw [Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
      simp only [ok_then]
      refine calm_then ?_ fun _ _ => calm_ok _
      split
      · next c => subst c; simp only [↓reduceIte] at two; rw [Words.get, ite_eq_left (by omega)]; exact calm_ok _
      · exact calm_ok _
    rw [takeFound]
    refine calm_then one fun f _ => ?_
    split
    · exact calm_then (ih (by omega)) fun _ _ => calm_ok _
    · exact calm_ok _
theorem withFound_calm {w : Words} {on : Nat → Bool} {n half : Nat} {named : Bool} (hw : indexSize n named ≤ w.len) (up : 0 < n → w.at_ 0 ≤ w.at_ (2 * (n - 1))) : Calm (withFound w n named half on) := by
  have two : 2 * n + (if named then n else 0) ≤ w.len := hw
  have first : Calm (firstWith w n half) ∧ ∀ k, firstWith w n half = ok k → k ≤ n := by
    unfold firstWith
    split
    · exact ⟨calm_ok _, fun k h => by cases h; omega⟩
    · rw [Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
      simp only [ok_then]
      rw [near_is (by have := up (by omega); omega)]
      simp only [ok_then]
      exact partitionNear_ok _ fun i hi => by rw [Words.get, ite_eq_left (by omega)]; exact calm_ok _
  unfold withFound
  exact calm_then first.1 fun k h => takeFound_calm hw (by have := first.2 k h; omega)

theorem takeSame_calm {w : Words} {half n k i : Nat} (hw : 2 * n ≤ w.len) (h : i + k ≤ n) : Calm (takeSame w half k i) := by
  induction k generalizing i with
  | zero => exact calm_ok _
  | succ k ih =>
    rw [takeSame, Words.get, ite_eq_left (by omega)]
    simp only [ok_then]
    split
    · rw [Words.get, ite_eq_left (by omega)]
      simp only [ok_then]
      exact calm_then (ih (by omega)) fun _ _ => calm_ok _
    · exact calm_ok _

theorem withHash_calm {w : Words} {n half : Nat} (hw : 2 * n ≤ w.len) : Calm (withHash w n half) := by
  obtain ⟨c, k⟩ := partition_ok (is := fun i => do ok (decide ((← w.get (2 * i)) < half))) (from_ := 0) (to := n) fun i hi => by rw [Words.get, ite_eq_left (by omega)]; exact calm_ok _
  exact calm_then c fun first h => takeSame_calm hw (by have := (k first h).2.1; omega)

theorem foundLoop_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 12 ∨ t = 13) (half : Nat) (on : Nat → Bool) (named : Bool) (k ordinal : Nat) : Calm (f.foundLoop j t named half on k ordinal) := by
  have t18 : t < TABLES := by rcases ht with e | e <;> subst e <;> decide
  obtain ⟨right, top⟩ := h.tables t t18
  have whole : ∀ id, Calm (f.whole j t id named) ∧ ∀ r, f.whole j t id named = ok r → indexSize r.1.rows named ≤ r.2.len ∧ (0 < r.1.rows → r.2.at_ 0 ≤ r.2.at_ (2 * (r.1.rows - 1))) := by
    intro id
    unfold Opened.whole
    split
    · exact ⟨nofun, nofun⟩
    · next lt =>
      obtain ⟨a, i, k, r, s, e1, ar⟩ := rowAt_is right (row := id) (by omega)
      obtain ⟨a1, a2, a3, a4, a5, a6, size, a7, a8, a9⟩ := ar.fits right
      rw [e1]
      simp only [ok_then]
      obtain ⟨cb, -⟩ := h.bytes a.piece size a7
      refine step_ok cb fun b _ => ?_
      have ord : a.ordinal < (f.firsts t).length := by
        rw [h.firsts t ht]
        obtain ⟨-, -, b3, -, -⟩ := right.right.step i r s ar.run ar.next
        have hk := (ceilDiv_lt (Nat.two_pow_pos r.shift)).mpr (show k * 2 ^ r.shift < s.row - r.row by have := ar.first; have := ar.inside; omega)
        have il := (List.getElem?_eq_some_iff.mp ar.next).1
        have hl : (f.tables t).runs[(f.tables t).runs.length - 1]? = some (f.tables t).runs[(f.tables t).runs.length - 1] := List.getElem?_eq_getElem (by omega)
        have := (right.right.up (i := i + 1) (j := (f.tables t).runs.length - 1) (by omega) ar.next hl).2.2.1
        have := ar.ordinal
        unfold Rows.pieces
        rw [List.getLast?_eq_getElem?, hl]
        simp only; omega
      rw [idx_is (List.getElem?_eq_getElem ord)]
      simp only [ok_then]
      obtain ⟨c1, k1⟩ := index_ok (b := b) (first := (f.firsts t)[a.ordinal]) (rows := a.rows) (named := named) (to := j.words (indexSize a.rows named)) rfl
      refine step_ok c1 fun w hw => ⟨nofun, fun r hr => ?_⟩
      cases hr
      have rise := index_rises (first := (f.firsts t)[a.ordinal]) (to := j.words (indexSize a.rows named)) rfl hw 0 (a.rows - 1) (Nat.zero_le _)
      exact ⟨by rw [k1 w hw]; exact Nat.le_refl _, fun some_ => rise (by simp only at some_ ⊢; omega)⟩
  induction k generalizing ordinal with
  | zero => exact calm_ok _
  | succ k ih =>
    rw [Opened.foundLoop]
    have c0 : Calm (firstOf (f.tables t) ordinal) := by
      rcases firstOf_is right top ordinal with ⟨e, -⟩ | ⟨a, _, _, _, _, e, -⟩ <;> rw [e] <;> nofun
    exact calm_then c0 fun first _ => calm_then (whole _).1 fun its hi => calm_then (withFound_calm ((whole _).2 its hi).1 ((whole _).2 its hi).2) fun _ _ => calm_then (ih _) fun _ _ => calm_ok _

/-- **Whatever a file is, looking for a hash in it never panics,** -/
theorem found_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 12 ∨ t = 13) (half : Nat) (named : Bool) : Calm (f.found j t half named) := by
  have loop := foundLoop_calm h j ht half (fun h => decide (h = half)) named
  unfold Opened.found
  rw [near_is (Nat.zero_le _)]
  simp only [ok_then]
  exact calm_then (partitionNear_ok _ fun i hi => by rw [idx_is (List.getElem?_eq_getElem hi)]; exact calm_ok _).1 fun _ _ => calm_then (partitionNear_ok _ fun i hi => by rw [idx_is (List.getElem?_eq_getElem hi)]; exact calm_ok _).1 fun _ _ => loop _ _
/-- nor for some of them. -/
theorem hashed_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 12 ∨ t = 13) (low high : Nat) (named : Bool) : Calm (f.hashed j t low high named) :=
  calm_then (partition_ok fun i hi => by rw [idx_is (List.getElem?_eq_getElem hi)]; exact calm_ok _).1 fun _ _ => calm_then (partition_ok fun i hi => by rw [idx_is (List.getElem?_eq_getElem hi)]; exact calm_ok _).1 fun _ _ => foundLoop_calm h j ht low _ named _ _

theorem between_append {α : Type} (l : List α) {x y z : Nat} (h1 : x ≤ y) (h2 : y ≤ z) : between l x y ++ between l y z = between l x z := by
  unfold between
  rw [show z - x = (y - x) + (z - y) by omega, List.take_add, List.drop_drop, show x + (y - x) = y by omega]

theorem mem_between_at {α : Type} {l : List α} {x y : Nat} {a : α} (h : a ∈ between l x y) : ∃ i, x ≤ i ∧ i < y ∧ l[i]? = some a := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  have lt : i < y - x := by have := (List.getElem?_eq_some_iff.mp hi).1; simp [between] at this; omega
  rw [between_at lt] at hi
  exact ⟨x + i, by omega, by omega, hi⟩

/-- What both searches come to in an index that was written: which pieces are gone through, however it's looked for them, and that these have all that's asked for. -/
theorem written_in_range {s : Content} {all : List Piece} {makers m : Nat} {behind : Nat → Bytes} (fits : s.Fits m) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (room : ∀ c, (behind c).length = SPARE) (j : Junk) {t : Nat} {named : Bool} (hk : kindOf t = .index named) {half high : Nat} (some_ : half ≤ high) {on : Nat → Bool} (while_ : ∀ h, half ≤ h → on h = decide (h ≤ high)) :
    let is := fun (p : Nat → Bool) i => (do ok (p (← idx ((s.opened all makers behind).firsts t) i)) : Out Bool)
    let n := ((s.opened all makers behind).firsts t).length
    ∃ k1 k2, ((∀ near_, partitionNear (is fun a => decide (a ≤ high)) n near_ = ok k1) ∧ partition (is fun a => decide (a ≤ high)) 0 n = ok k1) ∧ ((∀ near_, partitionNear (is fun a => decide (a < half)) n near_ = ok k2) ∧ partition (is fun a => decide (a < half)) 0 n = ok k2) ∧
      (s.opened all makers behind).foundLoop j t named half on (k1 - (k2 - 1)) (k2 - 1) = ok (among (foundRows (s.index t) s.functions named) half high) := by
  intro is n
  have t12 : (t = 12 ∧ named = false) ∨ (t = 13 ∧ named = true) := by
    unfold kindOf at hk
    split at hk <;> simp_all
  have ht : t < TABLES := by rcases t12 with ⟨e, -⟩ | ⟨e, -⟩ <;> subst e <;> decide
  have count : s.count t = (s.index t).length := by unfold Content.count; rw [hk]
  have top := fits.count t
  obtain ⟨l0, T, e1, e2, e3, hn, -, -, -, none_, some_⟩ := written_table fits cut group makers behind ht
  obtain ⟨l1, T1, w1, w2, w3, right, -⟩ := written_are_found (cut.follow t ht) cut.few top (Content.sized cut)
  rw [e1] at w1; cases w1
  rw [e2] at w2; cases w2
  have ord := fits.order t
  -- the rows with their names
  generalize hRR : foundRows (s.index t) s.functions named = R
  have lenR : R.length = s.count t := by
    rw [← hRR, count]
    refine length_foundRows fun n => ?_
    rcases t12 with ⟨-, e⟩ | ⟨e, -⟩
    · rw [n] at e; cases e
    · subst e; exact fits.functions.1
  have atR : ∀ (i : Nat) (x : InIndex), R[i]? = some x → ∃ r, (s.index t)[i]? = some r ∧ x.hash = r.1 := fun i x h => by
    rw [← hRR] at h
    obtain ⟨r, h1, h2, -⟩ := foundRows_at h
    exact ⟨r, h1, h2⟩
  have riseR : ∀ x y, Rises (between R x y) := fun x y i k a b hik ha hb => by
    have la : i < y - x := by have := (List.getElem?_eq_some_iff.mp ha).1; simp [between] at this; omega
    have lb : k < y - x := by have := (List.getElem?_eq_some_iff.mp hb).1; simp [between] at this; omega
    rw [between_at la] at ha
    rw [between_at lb] at hb
    obtain ⟨r, h1, h2⟩ := atR _ _ ha
    obtain ⟨u, h3, h4⟩ := atR _ _ hb
    have := ord.le (by omega : x + i ≤ x + k) h1 h3
    omega
  -- where the pieces begin, and where the last one ends
  generalize hFR : firstRows (putRuns t (s.count t) all) ++ [s.count t] = FR at some_
  have firsts : (s.opened all makers behind).firsts t = (firstRows (putRuns t (s.count t) all)).map fun r => firstHash ((s.index t).drop r) := rfl
  by_cases z : putRuns t (s.count t) all = []
  · -- it has none
    have n0 := (none_ z).1
    have l0 : s.index t = [] := List.length_eq_zero_iff.mp (by omega)
    have R0 : R = [] := List.length_eq_zero_iff.mp (by omega)
    have nz : n = 0 := by show ((s.opened all makers behind).firsts t).length = 0; rw [firsts, z]; rfl
    rw [nz, R0]
    have none_ : ∀ p, (∀ near_, partitionNear (is p) 0 near_ = ok 0) ∧ partition (is p) 0 0 = ok 0 := fun p =>
      ⟨fun _ => partitionNear_is _ (fun i hi => absurd hi (Nat.not_lt_zero _)) (Nat.le_refl _), partition_is (fun i _ hi => absurd hi (Nat.not_lt_zero _)) (Nat.le_refl _) (Nat.le_refl _)⟩
    exact ⟨0, 0, none_ _, none_ _, rfl⟩
  · obtain ⟨p1, p2, p3⟩ := some_ z
    have lenF : ((s.opened all makers behind).firsts t).length = T.pieces := by rw [firsts, List.length_map, p2]
    have lenFR : FR.length = T.pieces + 1 := by rw [← hFR, List.length_append, p2]; rfl
    have lastFR : FR[T.pieces]? = some (s.count t) := by rw [← hFR, List.getElem?_append_right (by omega), p2]; simp
    have up : ∀ (i k x y : Nat), i ≤ k → FR[i]? = some x → FR[k]? = some y → x ≤ y := by
      intro i k x y hik hx hy
      by_cases e : i = k
      · subst e; rw [hx] at hy; cases hy; exact Nat.le_refl _
      · obtain ⟨hi, ex⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨hk', ey⟩ := List.getElem?_eq_some_iff.mp hy
        have := List.pairwise_iff_getElem.mp p3 i k hi hk' (by omega)
        rwa [ex, ey] at this
    -- each piece, and what's found in it
    have piece : ∀ o, o < T.pieces → ∃ a w x y, firstOf T o = ok a ∧ (s.opened all makers behind).whole j t a.first named = ok (a, w) ∧ FR[o]? = some x ∧ FR[o + 1]? = some y ∧ x < y ∧ y ≤ s.count t ∧
        ((s.opened all makers behind).firsts t)[o]? = some (firstHash ((s.index t).drop x)) ∧ withFound w a.rows named half on = ok (among (between R x y) half high) := by
      intro o ho
      rcases firstOf_is right (by omega) o with ⟨-, g⟩ | ⟨a, i, k, r, u, g1, g2, g3, g4, g5⟩
      · omega
      · have fit := g3.fits right
        have il := (List.getElem?_eq_some_iff.mp g3.next).1
        have lt : a.first < s.count t := by
          have hl : T.runs[T.runs.length - 1]? = some T.runs[T.runs.length - 1] := List.getElem?_eq_getElem (by omega)
          have := (right.right.up (i := i + 1) (j := T.runs.length - 1) (by omega) g3.next hl).1
          have hn := right.n
          rw [ite_eq_right (by omega)] at hn
          unfold lastRow at hn
          rw [List.getLast?_eq_getElem?, hl] at hn
          simp only at hn
          have := g3.inside; omega
        obtain ⟨-, a', q1, q2, q3, q4, q5, q6, q7, -, -, -, -, -⟩ := Content.found (makers := makers) (behind := behind) fits cut ht lt
        obtain ⟨-, a'', q1', -, -, -, -, -, -, -, -, -, -, q8⟩ := Content.found (makers := makers) (behind := behind) fits cut ht lt
        rw [e3, g2] at q1 q1'
        cases q1; cases q1'
        rw [g4] at q8
        have len : (between (s.index t) a.first (a.first + a.rows)).length = a.rows := by rw [length_between (by omega)]; omega
        have names : (if named then between s.functions a.first (a.first + a.rows) else []).length = if named then a.rows else 0 := by
          rcases t12 with ⟨-, e⟩ | ⟨e13, e⟩ <;> subst e
          · rfl
          · subst e13
            simp only [↓reduceIte]
            rw [length_between (by rw [fits.functions.1, ← count]; exact q5)]; omega
        obtain ⟨w, x1, x2, x3⟩ := index_is_read (rows := between (s.index t) a.first (a.first + a.rows)) (names := if named then between s.functions a.first (a.first + a.rows) else []) (named := named) (to := j.words (indexSize a.rows named)) (room a.piece)
          (fun r hr => fits.index t r (mem_between hr)) (ord.between _ _) (by rw [len, names]) (fun v hv => by
            split at hv
            · exact fits.functions.2 v (mem_between hv)
            · simp at hv) (by rw [len]; rfl)
        rw [len] at x1
        have back : ReadBack (runsOf t 0 [] all) (s.count t) T.runs := by
          obtain ⟨l2, T2, y1, y2, y3, -, -, y4, -⟩ := written_are_found (cut.follow t ht) cut.few top (Content.sized cut)
          rw [e1] at y1; cases y1
          rw [e2] at y2; cases y2
          rcases y4 with ⟨b, -⟩ | b
          · rw [y3, b] at il; simp at il
          · rw [y3]; exact b
        obtain ⟨last, hl⟩ : ∃ last, (runsOf t 0 [] all).getLast? = some last := by
          cases h : (runsOf t 0 [] all).getLast? with
          | some x => exact ⟨x, rfl⟩
          | none =>
            have e : runsOf t 0 [] all = [] := by simpa using h
            have := back.some_
            rw [e] at this; simp at this
        have ep : putRuns t (s.count t) all = runsOf t 0 [] all ++ [endRun (s.count t) last] := by unfold putRuns; rw [hl]
        obtain ⟨f1, f2⟩ := firstRows_is right back (endRun (s.count t) last) rfl g3
        rw [← ep, g4] at f1 f2
        rw [hFR] at f2
        have f1' : FR[o]? = some a.first := by rw [← hFR, List.getElem?_append_left (List.getElem?_eq_some_iff.mp f1).1]; exact f1
        refine ⟨a, w, a.first, a.first + a.rows, g1, ?_, f1', f2, by omega, q5, q8, ?_⟩
        · unfold Opened.whole
          rw [e3, ite_eq_right (by omega), g2]
          simp only [ok_then]
          rw [q2]
          simp only [ok_then]
          rw [g4, idx_is q8]
          simp only [ok_then]
          have : s.piece t a.first (a.first + a.rows) = putIndex (between (s.index t) a.first (a.first + a.rows)) (if named then between s.functions a.first (a.first + a.rows) else []) := by unfold Content.piece; rw [hk]
          rw [this, firstHash_between (n := a.rows) (by omega), x1]; rfl
        · have lenB : (between R a.first (a.first + a.rows)).length = a.rows := by rw [length_between (by omega)]; omega
          have := withFound_is (w := w) (named := named) (half := half) while_ (riseR a.first (a.first + a.rows)) fun i x hx => by
            rw [lenB]
            have li : i < a.rows := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
            rw [← hRR, foundRows_between (by omega)] at hx
            obtain ⟨r, h1, h2, h3, h4⟩ := foundRows_at hx
            obtain ⟨y1, y2⟩ := x2 i r h1
            refine ⟨?_, by rw [y1, h2]⟩
            unfold foundAt
            rw [y1, y2]
            simp only [ok_then]
            split
            · next n =>
              rw [ite_eq_left n] at h4
              have := x3 i x.name (by rw [ite_eq_left n]; exact h4)
              rw [len] at this
              rw [this, ← h2, ← h3]; rfl
            · next n => rw [ite_eq_right n] at h4; rw [← h2, ← h3, ← h4]; rfl
          rwa [lenB] at this
    have loop : ∀ (k o x y : Nat), o + k ≤ T.pieces → FR[o]? = some x → FR[o + k]? = some y → (s.opened all makers behind).foundLoop j t named half on k o = ok (among (between R x y) half high) := by
      intro k
      induction k with
      | zero =>
        intro o x y _ hx hy
        rw [Nat.add_zero, hx] at hy; cases hy
        simp [Opened.foundLoop, among, between]
      | succ k ih =>
        intro o x y ho hx hy
        obtain ⟨a, w, x', y', g1, g2, g3, g4, g5, g6, -, g8⟩ := piece o (by omega)
        rw [hx] at g3; cases g3
        have := ih (o + 1) y' y (by omega) g4 (by rwa [show o + 1 + k = o + (k + 1) by omega])
        rw [Opened.foundLoop, e3, g1]
        simp only [ok_then]
        rw [g2]
        simp only [ok_then]
        rw [g8]
        simp only [ok_then]
        rw [this]
        simp only [ok_then]
        rw [← among_append, between_append _ (by omega) (up (o + 1) (o + (k + 1)) y' y (by omega) g4 hy)]
    -- how the first hashes go up
    have hash : ∀ o, o < T.pieces → ∃ x r, FR[o]? = some x ∧ (s.index t)[x]? = some r ∧ ((s.opened all makers behind).firsts t)[o]? = some r.1 := by
      intro o ho
      obtain ⟨a, w, x, y, -, -, g3, -, g5, g6, g7, -⟩ := piece o ho
      have hr : (s.index t)[x]? = some (s.index t)[x] := List.getElem?_eq_getElem (by omega)
      refine ⟨x, _, g3, hr, ?_⟩
      rw [g7, List.drop_eq_getElem_cons (by omega)]; rfl
    have hashUp : ∀ i k, i ≤ k → k < T.pieces → ∀ a b, ((s.opened all makers behind).firsts t)[i]? = some a → ((s.opened all makers behind).firsts t)[k]? = some b → a ≤ b := by
      intro i k hik hk' a b ha hb
      obtain ⟨x, r, x1, x2, x3⟩ := hash i (by omega)
      obtain ⟨y, u, y1, y2, y3⟩ := hash k hk'
      rw [ha] at x3; cases x3
      rw [hb] at y3; cases y3
      exact ord.le (up i k x y hik x1 y1) x2 y2
    have parts : ∀ (p : Nat → Bool), (∀ a b, a ≤ b → p b = true → p a = true) → ∃ k, k ≤ T.pieces ∧ ((∀ near_, partitionNear (is p) n near_ = ok k) ∧ partition (is p) 0 n = ok k) ∧
        ∀ i a, ((s.opened all makers behind).firsts t)[i]? = some a → (p a = true ↔ i < k) := by
      intro p down
      obtain ⟨k, k1, k2⟩ := cut_at (p := fun i => match ((s.opened all makers behind).firsts t)[i]? with | some a => p a | none => false) (n := T.pieces) fun i k hik hk' hp => by
        obtain ⟨_, r, _, _, x3⟩ := hash i (by omega)
        obtain ⟨_, u, _, _, y3⟩ := hash k hk'
        simp only [x3, y3] at hp ⊢
        exact down _ _ (hashUp i k hik hk' _ _ x3 y3) hp
      have each : ∀ i, i < n → is p i = ok (decide (i < k)) := fun i hi => by
        obtain ⟨_, r, _, _, x3⟩ := hash i (by omega)
        have := k2 i (by omega)
        simp only [x3] at this
        show (do ok (p (← idx _ i)) : Out Bool) = _
        rw [idx_is x3]
        simp only [ok_then, this]
      refine ⟨k, k1, ⟨fun near_ => partitionNear_is near_ each (by omega), partition_is (fun i _ => each i) (Nat.zero_le _) (by omega)⟩, fun i a ha => ?_⟩
      · have := k2 i (by have := (List.getElem?_eq_some_iff.mp ha).1; omega)
        simp only [ha] at this
        rw [this]; simp
    obtain ⟨k1, a1, a2, a3⟩ := parts (fun a => decide (a ≤ high)) fun a b h hb => by simp at hb ⊢; omega
    obtain ⟨k2, b1, b2, b3⟩ := parts (fun a => decide (a < half)) fun a b h hb => by simp at hb ⊢; omega
    have k21 : k2 ≤ k1 := by
      rcases Nat.lt_or_ge k1 k2 with c | c
      · obtain ⟨_, r, _, _, x3⟩ := hash k1 (by omega)
        have h2 := (b3 k1 _ x3).mpr c
        have := (a3 k1 _ x3).mp (by simp at h2 ⊢; omega)
        omega
      · exact c
    refine ⟨k1, k2, a2, b2, ?_⟩
    have at_ : ∀ i, i ≤ T.pieces → ∃ x, FR[i]? = some x := fun i hi => ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨x, hx⟩ := at_ (k2 - 1) (by omega)
    obtain ⟨y, hy⟩ := at_ k1 a1
    have xy := up (k2 - 1) k1 x y (by omega) hx hy
    have yR := up k1 T.pieces y _ a1 hy lastFR
    rw [loop (k1 - (k2 - 1)) (k2 - 1) x y (by omega) hx (by rwa [show k2 - 1 + (k1 - (k2 - 1)) = k1 by omega])]
    congr 1
    -- the rows before them have less, and those behind them more
    have whole : R = between R 0 x ++ between R x y ++ between R y (s.count t) := by
      rw [between_append _ (Nat.zero_le _) xy, between_append _ (Nat.zero_le _) yR, between, Nat.sub_zero, List.drop_zero, ← lenR, List.take_length]
    conv => rhs; rw [whole]
    rw [among_append, among_append, among_none (l := between R 0 x), among_none (l := between R y (s.count t))]
    · simp
    · intro z hr
      obtain ⟨i, i1, i2, i3⟩ := mem_between_at hr
      obtain ⟨r, i3, hz⟩ := atR _ _ i3
      rw [hz]
      by_cases c : k1 = T.pieces
      · rw [c, lastFR] at hy; cases hy; omega
      · obtain ⟨x', u, x1, x2, x3⟩ := hash k1 (by omega)
        rw [hy] at x1; cases x1
        have h2 := (a3 k1 _ x3)
        have : ¬(u.1 ≤ high) := fun g => by have := h2.mp (by simpa using g); omega
        have := ord.le i1 x2 i3
        omega
    · intro z hr
      obtain ⟨i, -, i2, i3⟩ := mem_between_at hr
      obtain ⟨r, i3, hz⟩ := atR _ _ i3
      rw [hz]
      by_cases c : k2 = 0
      · -- the first piece begins with the first row
        subst c
        have c0 : 0 < s.count t := by omega
        obtain ⟨-, a, q1, -, q3, -, -, -, -, -, -, q9, -, -⟩ := Content.found (makers := makers) (behind := behind) fits cut ht c0
        obtain ⟨a', w, x', y', g1, g2, g3, -⟩ := piece 0 (by omega)
        rw [Nat.zero_sub, g3] at hx; cases hx
        -- (the piece that has row 0 begins there, and none begins before it)
        obtain ⟨a4, i4, k4, r4, s4, v1, v2⟩ := rowAt_is right (row := 0) (by omega)
        have back : ReadBack (runsOf t 0 [] all) (s.count t) T.runs := by
          obtain ⟨l2, T2, y1, y2, y3, -, -, y4, -⟩ := written_are_found (cut.follow t ht) cut.few top (Content.sized cut)
          rw [e1] at y1; cases y1
          rw [e2] at y2; cases y2
          have il := (List.getElem?_eq_some_iff.mp v2.next).1
          rcases y4 with ⟨b, -⟩ | b
          · rw [y3, b] at il; simp at il
          · rw [y3]; exact b
        obtain ⟨last, hl⟩ : ∃ last, (runsOf t 0 [] all).getLast? = some last := by
          cases h : (runsOf t 0 [] all).getLast? with
          | some x => exact ⟨x, rfl⟩
          | none =>
            have e : runsOf t 0 [] all = [] := by simpa using h
            have := back.some_
            rw [e] at this; simp at this
        have ep : putRuns t (s.count t) all = runsOf t 0 [] all ++ [endRun (s.count t) last] := by unfold putRuns; rw [hl]
        obtain ⟨f1, -⟩ := firstRows_is right back (endRun (s.count t) last) rfl v2
        rw [← ep] at f1
        have f1' : FR[a4.ordinal]? = some a4.first := by rw [← hFR, List.getElem?_append_left (List.getElem?_eq_some_iff.mp f1).1]; exact f1
        have := up 0 a4.ordinal x a4.first (Nat.zero_le _) g3 f1'
        have := v2.inside
        omega
      · obtain ⟨x', u, x1, x2, x3⟩ := hash (k2 - 1) (by omega)
        rw [hx] at x1; cases x1
        have h2 := (b3 (k2 - 1) _ x3).mpr (by omega)
        have := ord.le (by omega : i ≤ x) i3 x2
        simp at h2
        omega

/-- **Whoever looks for a hash in an index that was written gets each row that has it, its number and its name,** all of them, in their order: also where they go on from one piece to the next. -/
theorem written_is_found {s : Content} {all : List Piece} {makers m : Nat} {behind : Nat → Bytes} (fits : s.Fits m) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (room : ∀ c, (behind c).length = SPARE) (j : Junk) {t : Nat} {named : Bool} (hk : kindOf t = .index named) (half : Nat) :
    (s.opened all makers behind).found j t half named = ok (finds (foundRows (s.index t) s.functions named) half) := by
  obtain ⟨k1, k2, ⟨a, -⟩, ⟨b, -⟩, e⟩ := written_in_range (makers := makers) fits cut group room j hk (Nat.le_refl half) (on := fun h => decide (h = half)) fun h le => by simp; omega
  unfold Opened.found
  rw [near_is (Nat.zero_le _)]
  simp only [ok_then]
  rw [a]
  simp only [ok_then]
  rw [b]
  simp only [ok_then]
  rw [e, among_one]
/-- **The same of all hashes from one to another.** -/
theorem written_is_hashed {s : Content} {all : List Piece} {makers m : Nat} {behind : Nat → Bytes} (fits : s.Fits m) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (room : ∀ c, (behind c).length = SPARE) (j : Junk) {t : Nat} {named : Bool} (hk : kindOf t = .index named) {low high : Nat} (some_ : low ≤ high) :
    (s.opened all makers behind).hashed j t low high named = ok (among (foundRows (s.index t) s.functions named) low high) := by
  obtain ⟨k1, k2, ⟨-, a⟩, ⟨-, b⟩, e⟩ := written_in_range (makers := makers) fits cut group room j hk some_ (on := fun h => decide (h ≤ high)) fun h _ => rfl
  unfold Opened.hashed
  rw [b]
  simp only [ok_then]
  rw [a]
  exact e

/-- And whoever looks for them in a file that agrees with that one. -/
theorem found_agrees {s : Content} {all : List Piece} {makers m : Nat} {behind : Nat → Bytes} {f : Opened} (fits : s.Fits m) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (room : ∀ c, (behind c).length = SPARE) (agree : Agree f (s.opened all makers behind)) (j : Junk) {t : Nat} {named : Bool}
    (hk : kindOf t = .index named) (h0 : 0 < s.count t) :
    (∀ half, f.found j t half named = ok (finds (foundRows (s.index t) s.functions named) half)) ∧ ∀ low high, low ≤ high → f.hashed j t low high named = ok (among (foundRows (s.index t) s.functions named) low high) := by
  have t12 : t = 12 ∨ t = 13 := by
    unfold kindOf at hk
    split at hk <;> simp_all
  have ht : t < TABLES := by rcases t12 with e | e <;> subst e <;> decide
  have n : ((s.opened all makers behind).tables t).n = s.count t := by
    obtain ⟨x, T, -, -, h3, h4, -⟩ := written_table fits cut group makers behind ht
    rw [h3, h4]
  have firsts := agree.firsts t t12 (by omega)
  have whole : ∀ id, f.whole j t id named = (s.opened all makers behind).whole j t id named := fun id => by
    unfold Opened.whole
    rw [agree.tables t ht, agree.bytes, firsts]
  have loop : ∀ half on n o, f.foundLoop j t named half on n o = (s.opened all makers behind).foundLoop j t named half on n o := by
    intro half on n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro o; rw [Opened.foundLoop, Opened.foundLoop, agree.tables t ht]; simp only [whole, ih]
  constructor
  · intro half
    rw [← written_is_found (makers := makers) fits cut group room j hk half]
    unfold Opened.found
    rw [firsts]
    simp only [loop]
  · intro low high some_
    rw [← written_is_hashed (makers := makers) fits cut group room j hk some_]
    unfold Opened.hashed
    rw [firsts]
    simp only [loop]

end RowsOfAFile
