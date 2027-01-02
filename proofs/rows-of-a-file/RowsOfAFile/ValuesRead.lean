import RowsOfAFile.Values
import RowsOfAFile.Exprs

/-!
# What `Values::work` leaves of a piece, whatever its bytes are
-/

namespace RowsOfAFile

open Out

/-- The far numbers of the kind `kind` and of those behind it, as they're read from `p` on: `farLists` without what's written. -/
def parseFars (b : Bytes) : (kind : Nat) → (n : List Nat) → (p : Nat) → Out (List (List Nat) × Nat)
  | _, [], p => ok ([], p)
  | kind, n :: l, p => do
    let (far, p) ← farPiece b kind p n
    let (fars, p) ← parseFars b (kind + 1) l p
    ok (far :: fars, p)

theorem length_twos (l : List Nat) : ((l.map two).flatten).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, two, List.length_cons, List.length_nil]; omega

theorem length_farAsWords (kind : Nat) (far : List Nat) : (farAsWords kind far).length = wordsOf kind * far.length := by
  unfold farAsWords wordsOf
  split
  · exact length_twos far
  · simp

theorem twos_at {l : List Nat} {i v : Nat} (h : l[i]? = some v) : ((l.map two).flatten)[2 * i]? = some (v % 2 ^ 32) ∧ ((l.map two).flatten)[2 * i + 1]? = some (v / 2 ^ 32) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp at h; subst h; simp [two]
    | succ i =>
      obtain ⟨h1, h2⟩ := ih (by simpa using h)
      simp only [List.map_cons, List.flatten_cons, two, List.cons_append, List.nil_append]
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      exact ⟨by simpa using h1, by simpa using h2⟩

/-- How large a far number of the kind is at most. -/
def farLimit (kind : Nat) : Nat := if kind = 0 then 2 ^ 64 else 2 ^ 32

theorem farAsWords_lt {kind : Nat} {far : List Nat} (h : ∀ x ∈ far, x < farLimit kind) : ∀ x ∈ farAsWords kind far, x < 2 ^ 32 := by
  unfold farAsWords farLimit at *
  split
  · next k =>
    rw [ite_eq_left k] at h
    intro x hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    have := h v hv
    simp only [two, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · next k => rw [ite_eq_right k] at h; exact h

/-- The words that say where the far numbers of each kind begin, from the kind `kind` on, and these themselves, the first of them at `next`. -/
def HasFars (w : Words) : (kind next : Nat) → List (List Nat) → Prop
  | _, _, [] => True
  | kind, next, far :: fars => w.Has (6 + kind) [next] ∧ w.Has next (farAsWords kind far) ∧ (∀ x ∈ far, x < farLimit kind) ∧ HasFars w (kind + 1) (next + wordsOf kind * far.length) fars

theorem HasFars.same {w v : Words} {kind next : Nat} {fars : List (List Nat)} {i n : Nat} (h : HasFars w kind next fars) (s : Words.Same w v i n)
    (d1 : 6 + kind + fars.length ≤ i ∨ i + n ≤ 6 + kind) (d2 : next + farWords kind (fars.map List.length) ≤ i ∨ i + n ≤ next) : HasFars v kind next fars := by
  induction fars generalizing kind next with
  | nil => trivial
  | cons far fars ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [List.map_cons, farWords, List.length_cons] at d1 d2
    refine ⟨h1.same s (by simp only [List.length_singleton]; omega), h2.same s (by rw [length_farAsWords]; omega), h3, ih h4 (by omega) (by omega)⟩

theorem parseFar_ok (b : Bytes) (kind p n : Nat) : Calm (farPiece b kind p n) ∧ ∀ far q, farPiece b kind p n = ok (far, q) → far.length = n ∧ (∀ x ∈ far, x < farLimit kind) ∧ p ≤ q := by
  unfold farLimit farPiece
  split
  · exact far64_ok b p n
  · exact far32_ok b p n

theorem parseFars_ok (b : Bytes) (kind p : Nat) (n : List Nat) : Calm (parseFars b kind n p) ∧ ∀ fars q, parseFars b kind n p = ok (fars, q) → fars.map List.length = n ∧ p ≤ q := by
  induction n generalizing kind p with
  | nil => exact ⟨nofun, fun fars q h => by cases h; exact ⟨rfl, Nat.le_refl _⟩⟩
  | cons n l ih =>
    obtain ⟨c, k⟩ := parseFar_ok b kind p n
    rw [parseFars]
    refine ⟨calm_then c fun _ _ => calm_then (ih _ _).1 fun _ _ => calm_ok _, fun fars q h => ?_⟩
    obtain ⟨⟨far, p1⟩, h1, h⟩ := then_ok.mp h
    obtain ⟨⟨fars', p2⟩, h2, h⟩ := then_ok.mp h
    cases h
    obtain ⟨k1, -, k3⟩ := k _ _ h1
    obtain ⟨k4, k5⟩ := (ih _ _).2 _ _ h2
    exact ⟨by simp [k1, k4], by simp only at *; omega⟩

/-- **The first loop** writes what it reads, each kind's far numbers behind the last one's. -/
theorem farLists_is {b : Bytes} {kind p next : Nat} {n : List Nat} {w : Words} (hk : kind + n.length = 8) (h14 : 15 ≤ next) (hw : next + farWords kind n ≤ w.len) (h32 : next + farWords kind n < 2 ^ 32) :
    (parseFars b kind n p = no → farLists b kind n p next w = no) ∧
    ∀ fars q, parseFars b kind n p = ok (fars, q) → ∃ w', farLists b kind n p next w = ok (q, next + farWords kind n, w') ∧ HasFars w' kind next fars ∧
      w'.len = w.len ∧ ∀ j, j < 6 + kind ∨ (14 ≤ j ∧ j < next) ∨ next + farWords kind n ≤ j → w'.at_ j = w.at_ j := by
  induction n generalizing kind p next w with
  | nil =>
    refine ⟨nofun, fun fars q h => ?_⟩
    cases h
    exact ⟨w, rfl, trivial, rfl, fun _ _ => rfl⟩
  | cons n l ih =>
    simp only [List.length_cons] at hk
    simp only [farWords] at hw h32
    obtain ⟨w1, e1, a1, l1, o1⟩ := Words.set_is (w := w) (i := 6 + kind) next (by omega)
    obtain ⟨calm, k⟩ := parseFar_ok b kind p n
    rw [parseFars, farLists, e1]
    simp only [ok_then]
    rw [ite_eq_right (by omega)]
    cases h1 : farPiece b kind p n with
    | no => exact ⟨fun _ => rfl, nofun⟩
    | panics => exact absurd h1 calm
    | ok r =>
      obtain ⟨far, p1⟩ := r
      obtain ⟨k1, k2, k3⟩ := k _ _ h1
      simp only [ok_then]
      have lf : (farAsWords kind far).length = wordsOf kind * n := by rw [length_farAsWords, k1]
      obtain ⟨w2, e2, a2, l2, o2⟩ := Words.setAll_is (w := w1) (i := next) (l := farAsWords kind far) (by omega) (farAsWords_lt k2)
      rw [e2]
      simp only [ok_then]
      obtain ⟨no_, yes⟩ := ih (kind := kind + 1) (p := p1) (next := next + wordsOf kind * n) (w := w2) (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun h => ?_, fun fars q h => ?_⟩
      · refine no_ ?_
        cases h2 : parseFars b (kind + 1) l p1 with
        | no => rfl
        | ok r => rw [h2] at h; cases h
        | panics => rw [h2] at h; cases h
      · obtain ⟨⟨fars', p2⟩, h2, h⟩ := then_ok.mp h
        cases h
        obtain ⟨w3, e3, a3, l3, o3⟩ := yes _ _ h2
        have hl := (parseFars_ok b (kind + 1) p1 l).2 _ _ h2
        refine ⟨w3, by rw [e3, farWords, Nat.add_assoc], ⟨⟨by simp only [List.length_singleton]; omega, fun j v hj => ?_⟩, ⟨by have := a2.1; omega, fun j v hj => ?_⟩, k2, by rw [k1]; exact a3⟩, by omega, fun j hj => ?_⟩
        · cases j with
          | zero => simp at hj; subst hj; rw [Nat.add_zero, o3 _ (by omega), o2 _ (by omega), a1, Nat.mod_eq_of_lt (by omega)]
          | succ j => simp at hj
        · have := (List.getElem?_eq_some_iff.mp hj).1
          rw [o3 _ (by omega), a2.2 j v hj]
        · simp only [farWords] at hj
          rw [o3 j (by omega), o2 j (by omega), o1 j (by omega)]

/-! ## How much the rows before one have -/

theorem given_ok (b : Bytes) (n p : Nat) : Calm (given b n p) ∧ ∀ v q, given b n p = ok (v, q) → p ≤ q := by
  unfold given
  split
  · exact ⟨readCount_calm b p, fun v q h => by have := (readCount_ok h).2.1; omega⟩
  · exact ⟨nofun, fun v q h => by cases h; exact Nat.le_refl _⟩

theorem Counted.read_ok (b : Bytes) (shapes : List Shape) (a : Counted) (said : Nat) : Calm (a.read b shapes said) ∧ ∀ sh r sc a', a.read b shapes said = ok (sh, r, sc, a') →
    a'.refs = a.refs + r ∧ a'.scalars = a.scalars + sc ∧ a'.mixed = (if sh.how = MIXED then a.mixed + r else a.mixed) ∧ a.counts ≤ a'.counts ∧ a'.objects = min (a.objects + objectWords sh.kind r sc) (2 ^ 64 - 1) := by
  unfold Counted.read
  have first : Calm (if said = RARE then readNumber b a.counts else ok (said, a.counts)) ∧ ∀ k p, (if said = RARE then readNumber b a.counts else ok (said, a.counts)) = ok (k, p) → a.counts ≤ p := by
    split
    · exact ⟨readNumber_calm _ _, fun k p h => by have := (readNumber_ok h).2.1; omega⟩
    · exact ⟨nofun, fun k p h => by cases h; exact Nat.le_refl _⟩
  refine ⟨calm_then first.1 fun _ _ => calm_then (calm_of _) fun _ _ => calm_then (given_ok _ _ _).1 fun _ _ => calm_then (given_ok _ _ _).1 fun _ _ => calm_then (calm_when _) fun _ _ => calm_ok _, fun sh r sc a' h => ?_⟩
  obtain ⟨⟨k, p1⟩, h1, h⟩ := then_ok.mp h
  obtain ⟨sh', _, h⟩ := then_ok.mp h
  obtain ⟨⟨r', p2⟩, h2, h⟩ := then_ok.mp h
  obtain ⟨⟨sc', p3⟩, h3, h⟩ := then_ok.mp h
  have g1 := first.2 _ _ h1
  have g2 := (given_ok _ _ _).2 _ _ h2
  have g3 := (given_ok _ _ _).2 _ _ h3
  obtain ⟨_, _, h⟩ := then_ok.mp h
  cases h
  exact ⟨rfl, rfl, rfl, by simp only at *; omega, rfl⟩

/-- `S j` is how much the rows before the row `j` have, for the rows from the `i`-th to the last one, whose shapes' bytes are `says`. -/
def Runs (b : Bytes) (shapes : List Shape) (S : Nat → Counted) (i : Nat) (says : Bytes) : Prop :=
  ∀ j, j < says.length → ∃ c sh r sc, says[j]? = some c ∧ (S (i + j)).read b shapes c.toNat = ok (sh, r, sc, S (i + j + 1))

theorem Runs.tail {b : Bytes} {shapes : List Shape} {S : Nat → Counted} {i : Nat} {s : UInt8} {says : Bytes} (h : Runs b shapes S i (s :: says)) : Runs b shapes S (i + 1) says := fun j hj => by
  obtain ⟨c, sh, r, sc, h1, h2⟩ := h (j + 1) (by simpa using hj)
  rw [show i + (j + 1) = i + 1 + j by omega] at h2
  exact ⟨c, sh, r, sc, by simpa using h1, h2⟩

/-- Its words at every eighth row. -/
def HasCounted (w : Words) (S : Nat → Counted) (i rows : Nat) : Prop :=
  ∀ j, i ≤ j → j < rows → j % EVERY = 0 → w.Has (PARTS + COUNTED * (j / EVERY)) ([(S j).counts, (S j).refs, (S j).mixed, (S j).scalars, (S j).objects].map (· % 2 ^ 32))

/-- **The second loop** goes over the rows, or finds that there's no such piece. -/
theorem countRows_is {b : Bytes} {shapes : List Shape} {i rows : Nat} {says : Bytes} {a : Counted} {w : Words} (hr : i + says.length = rows) (hw : firstFar rows ≤ w.len) :
    Calm (countRows b shapes i says a w) ∧
    (∀ a' w', countRows b shapes i says a w = ok (a', w') → ∃ S, S i = a ∧ S rows = a' ∧ Runs b shapes S i says ∧ HasCounted w' S i rows ∧ w'.len = w.len ∧
      ∀ k, k < PARTS + COUNTED * ((i + 7) / EVERY) ∨ firstFar rows ≤ k → w'.at_ k = w.at_ k) ∧
    (∀ S, S i = a → Runs b shapes S i says → ∃ w', countRows b shapes i says a w = ok (S rows, w')) := by
  induction says generalizing i a w with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hr
    subst hr
    exact ⟨nofun, fun a' w' h => by cases h; exact ⟨fun _ => a, rfl, rfl, fun j hj => by simp at hj, fun j h1 h2 => by omega, rfl, fun _ _ => rfl⟩, fun S h _ => ⟨w, by rw [h]; rfl⟩⟩
  | cons s says ih =>
    simp only [List.length_cons] at hr
    have fits : i % EVERY = 0 → PARTS + COUNTED * (i / EVERY) + 5 ≤ w.len := fun _ => by unfold firstFar at *; omega
    -- (what's written at every eighth row)
    have wrote : ∃ w1, (if i % EVERY = 0 then w.setAll (PARTS + COUNTED * (i / EVERY)) [a.counts, a.refs, a.mixed, a.scalars, a.objects] else ok w) = ok w1 ∧ w1.len = w.len ∧
        (i % EVERY = 0 → w1.Has (PARTS + COUNTED * (i / EVERY)) ([a.counts, a.refs, a.mixed, a.scalars, a.objects].map (· % 2 ^ 32))) ∧
        ∀ k, k < PARTS + COUNTED * ((i + 7) / EVERY) ∨ firstFar rows ≤ k → w1.at_ k = w.at_ k := by
      split
      · next h =>
        obtain ⟨w1, e1, h1, l1, o1⟩ := Words.setAll_cut (w := w) (i := PARTS + COUNTED * (i / EVERY)) (l := [a.counts, a.refs, a.mixed, a.scalars, a.objects]) (fits h)
        refine ⟨w1, e1, l1, fun _ => h1, fun k hk => o1 k ?_⟩
        simp only [List.length_cons, List.length_nil]
        unfold firstFar at *; omega
      · next h => exact ⟨w, rfl, rfl, fun h' => absurd h' h, fun _ _ => rfl⟩
    obtain ⟨w1, e1, l1, h1, o1⟩ := wrote
    rw [countRows, e1]
    simp only [ok_then]
    obtain ⟨calm, k⟩ := Counted.read_ok b shapes a s.toNat
    refine ⟨calm_then calm fun _ _ => (ih (by omega) (by omega)).1, fun a' w' h => ?_, fun S h0 runs => ?_⟩
    · obtain ⟨⟨sh, r, sc, a1⟩, h2, h⟩ := then_ok.mp h
      obtain ⟨S, s0, s1, runs, had, l2, o2⟩ := (ih (i := i + 1) (a := a1) (w := w1) (by omega) (by omega)).2.1 a' w' h
      refine ⟨fun j => if j = i then a else S j, ite_eq_left rfl, by show (if rows = i then a else S rows) = a'; rw [ite_eq_right (by omega), s1], ?_, ?_, by omega, fun k hk => ?_⟩
      · intro j hj
        cases j with
        | zero => exact ⟨s, sh, r, sc, rfl, by simp only [Nat.add_zero, ↓reduceIte]; rw [ite_eq_right (by omega), s0]; exact h2⟩
        | succ j =>
          obtain ⟨c, sh', r', sc', g1, g2⟩ := runs j (by simpa using hj)
          refine ⟨c, sh', r', sc', by simpa using g1, ?_⟩
          simp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + (j + 1) = i + 1 + j by omega]
          exact g2
      · intro j hj1 hj2 hj3
        by_cases e : j = i
        · subst e
          simp only [↓reduceIte]
          refine (h1 hj3).same (k := PARTS + COUNTED * ((j + 1 + 7) / EVERY)) (n := firstFar rows - (PARTS + COUNTED * ((j + 1 + 7) / EVERY))) ⟨l2, fun k hk => o2 k ?_⟩ (.inl ?_)
          · unfold firstFar at *; omega
          · simp only [List.length_map, List.length_cons, List.length_nil]; omega
        · simp only
          rw [ite_eq_right e]
          exact had j (by omega) hj2 hj3
      · rw [o2 k (by unfold firstFar at *; omega), o1 k hk]
    · obtain ⟨c, sh, r, sc, g1, g2⟩ := runs 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at g1
      subst g1
      rw [Nat.add_zero, h0] at g2
      rw [g2]
      exact (ih (i := i + 1) (a := S (i + 1)) (w := w1) (by omega) (by omega)).2.2 S rfl runs.tail

/-! ## Where the numbers of every sixteenth reference begin -/

theorem take_drop_cut (l : Bytes) (n m k : Nat) (h : n + k ≤ m) : ((l.drop n).take k) = ((l.take m).drop n).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- **The third loop.** -/
theorem placesOf_is {b : Bytes} {controls refs width places base n i p : Nat} {w : Words} (hw : width ≤ 3) (hb : controls + refs + 16 ≤ b.length) (hn : i + n = (refs + 15) / REFS) (hl : places + i + n ≤ w.len)
    (hp : p = base + ((lengthsOf width ((b.drop controls).take refs)).take (REFS * i)).sum) :
    ∃ w', placesOf b controls refs width places n i p w = ok (base + (lengthsOf width ((b.drop controls).take refs)).sum, w') ∧ w'.len = w.len ∧
      (∀ j, i ≤ j → j < (refs + 15) / REFS → w'.at_ (places + j) = (base + ((lengthsOf width ((b.drop controls).take refs)).take (REFS * j)).sum) % 2 ^ 32) ∧
      ∀ k, k < places + i ∨ places + (refs + 15) / REFS ≤ k → w'.at_ k = w.at_ k := by
  have lc : (lengthsOf width ((b.drop controls).take refs)).length = refs := by simp [lengthsOf]; omega
  induction n generalizing i p w with
  | zero =>
    refine ⟨w, ?_, rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
    rw [placesOf, hp, List.take_of_length_le (by rw [lc]; omega)]
  | succ n ih =>
    obtain ⟨w1, e1, a1, l1, o1⟩ := Words.set_is (w := w) (i := places + i) p (by omega)
    have here : i * REFS < refs := by omega
    rw [placesOf, e1]
    simp only [ok_then]
    rw [ite_eq_right (by omega)]
    rw [long_is hw (by omega) (by rw [List.length_drop]; omega)]
    simp only [ok_then]
    have next : p + (lengthsOf width ((b.drop (controls + i * REFS)).take (min (refs - i * REFS) REFS))).sum = base + ((lengthsOf width ((b.drop controls).take refs)).take (REFS * (i + 1))).sum := by
      rw [hp, Nat.mul_add, Nat.mul_one, List.take_add, List.sum_append, Nat.add_assoc]
      congr 2
      simp only [lengthsOf, ← List.map_take, ← List.map_drop]
      congr 2
      rw [List.drop_take, List.take_take, ← List.drop_drop, Nat.mul_comm i REFS, Nat.min_comm]
    rw [next]
    obtain ⟨w2, e2, l2, a2, o2⟩ := ih (i := i + 1) (p := base + ((lengthsOf width ((b.drop controls).take refs)).take (REFS * (i + 1))).sum) (w := w1) (by omega) (by omega) rfl
    refine ⟨w2, e2, by omega, fun j h1 h2 => ?_, fun k hk => ?_⟩
    · by_cases e : j = i
      · subst e; rw [o2 _ (by omega), a1, hp]
      · exact a2 j (by omega) h2
    · rw [o2 k (by omega), o1 k (by omega)]

/-! ## All of it -/

/-- What there is beside a piece `b` of values once it's worked out: `fars` are its far numbers by kind, `S j` how much the rows before the row `j` have, `says` the bytes that say the rows' shapes, from `p0` on, and `cs` the references'
control bytes, from `controls` on. -/
structure ValueWorked (b : Bytes) (w : Words) (rows : Nat) (shapes : List Shape) (fars : List (List Nat)) (S : Nat → Counted) (says cs : Bytes) (p0 controls end_ width : Nat) : Prop where
  heads : w.Has 0 [p0, (S rows).counts, controls, controls + (S rows).refs + (lengthsOf width cs).sum, width, end_]
  far : HasFars w 0 (firstFar rows) fars
  last : w.Has 14 [end_]
  eight : fars.length = 8
  end_is : end_ = firstFar rows + farWords 0 (fars.map List.length)
  start : S 0 = ⟨p0 + rows, 0, 0, 0, 0⟩
  shapes_ : Stands b p0 says
  count : says.length = rows
  runs : Runs b shapes S 0 says
  counted : HasCounted w S 0 rows
  kinds : controls = (S rows).counts + (S rows).mixed
  stands : Stands b controls cs
  refs : cs.length = (S rows).refs
  width_is : width = valueWidth ((fars.map List.length).foldl max 0)
  places : ∀ j, j < ((S rows).refs + 15) / REFS → w.at_ (end_ + j) = controls + (S rows).refs + ((lengthsOf width cs).take (REFS * j)).sum
  long : w.len = end_ + ((S rows).refs + 15) / REFS
  ends : controls + (S rows).refs + (lengthsOf width cs).sum + (S rows).scalars + 16 = b.length

theorem valueWidth_is (n : Nat) : 1 ≤ valueWidth n ∧ valueWidth n ≤ 3 := by
  unfold valueWidth
  split <;> split <;> omega

theorem Stands.of_own {b x : Bytes} {p n : Nat} (h : RowsOfAFile.own b p n = ok x) : Stands b p x := by
  obtain ⟨h1, h2, h3⟩ := own_ok h
  rw [h2]
  exact ⟨b.take p, (b.drop p).drop n, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop], by simp; omega⟩

theorem lengthsOf_take_le (w : Nat) (cs : Bytes) (n : Nat) : ((lengthsOf w cs).take n).sum ≤ (lengthsOf w cs).sum := sum_take_le _ _

/-- **What `Values::work` comes to,** whatever the bytes are: a piece that's whole, or none. -/
theorem valueWork_is {b : Bytes} {rows end_ p objects : Nat} {n : List Nat} {shapes : List Shape} {to : Words} (h1 : valueFar b rows = ok (n, end_, p)) (hs : to.len = end_ + (b.length + 15) / REFS) (hb : b.length < 2 ^ 32 + 16) :
    (valueWork b rows shapes objects to = no ∧ ∀ fars q says S cs, parseFars b 0 n p = ok (fars, q) → own b q rows = ok says → S 0 = ⟨q + rows, 0, 0, 0, 0⟩ → Runs b shapes S 0 says → (S rows).objects = objects →
      own b ((S rows).counts + (S rows).mixed) (S rows).refs = ok cs → (S rows).counts + (S rows).mixed + (S rows).refs + (lengthsOf (valueWidth (n.foldl max 0)) cs).sum + (S rows).scalars + 16 ≠ b.length) ∨
    ∃ w fars S says cs q controls, valueWork b rows shapes objects to = ok w ∧ (S rows).objects = objects ∧ parseFars b 0 n p = ok (fars, q) ∧ ValueWorked b w rows shapes fars S says cs q controls end_ (valueWidth (n.foldl max 0)) := by
  obtain ⟨⟨n', p'⟩, g1, g2⟩ := then_ok.mp h1
  have n8 : n'.length = 8 := by
    have : ∀ k p l q, farCounts b k p = ok (l, q) → l.length = k := by
      intro k
      induction k with
      | zero => intro p l q h; cases h; rfl
      | succ k ih =>
        intro p l q h
        obtain ⟨⟨n, p1⟩, _, h⟩ := then_ok.mp h
        obtain ⟨⟨l1, p2⟩, h2, h⟩ := then_ok.mp h
        cases h
        simp [ih _ _ _ h2]
    exact this _ _ _ _ g1
  simp only at g2
  by_cases small : firstFar rows + farWords 0 n' < 2 ^ 32
  rotate_left
  · rw [ite_eq_right small] at g2; cases g2
  rw [ite_eq_left small] at g2
  cases g2
  have ff : 15 ≤ firstFar rows := by unfold firstFar; omega
  have ffr : firstFar rows = 15 + 5 * ((rows + 7) / 8) := rfl
  unfold valueWork
  rw [h1]
  simp only [ok_then]
  obtain ⟨no1, yes1⟩ := farLists_is (b := b) (kind := 0) (p := p) (next := firstFar rows) (n := n) (w := to) (by omega) ff (by omega) small
  cases hp : parseFars b 0 n p with
  | panics => exact absurd hp (parseFars_ok b 0 p n).1
  | no => rw [no1 hp]; exact .inl ⟨rfl, nofun⟩
  | ok r =>
    obtain ⟨fars, q⟩ := r
    obtain ⟨w1, e1, f1, l1, o1⟩ := yes1 _ _ hp
    have lens := ((parseFars_ok b 0 p n).2 _ _ hp).1
    have f8 : fars.length = 8 := by rw [← n8, ← lens, List.length_map]
    rw [e1]
    simp only [ok_then]
    obtain ⟨w2, e2, a2, l2, o2⟩ := Words.set_is (w := w1) (i := 14) (firstFar rows + farWords 0 n) (by omega)
    rw [e2]
    simp only [ok_then]
    cases ho : own b q rows with
    | panics => exact absurd ho (own_calm _ _ _)
    | no => exact .inl ⟨rfl, fun _ _ _ _ _ e1 e2 => by cases e1; rw [ho] at e2; cases e2⟩
    | ok says =>
      simp only [ok_then]
      have ls := (own_ok ho).2.2
      have sq := (own_ok ho).1
      obtain ⟨calm, yes2, all2⟩ := countRows_is (b := b) (shapes := shapes) (i := 0) (rows := rows) (says := says) (a := ⟨q + rows, 0, 0, 0, 0⟩) (w := w2) (by omega) (by omega)
      cases hc : countRows b shapes 0 says ⟨q + rows, 0, 0, 0, 0⟩ w2 with
      | panics => exact absurd hc calm
      | no =>
        refine .inl ⟨rfl, fun _ _ _ S _ e1 e2 s0 runs _ => ?_⟩
        cases e1; rw [ho] at e2; cases e2
        obtain ⟨w', h⟩ := all2 S s0 runs
        rw [hc] at h; cases h
      | ok r =>
        obtain ⟨all, w3⟩ := r
        obtain ⟨S, s0, s1, runs, had, l3, o3⟩ := yes2 _ _ hc
        subst s1
        simp only [ok_then]
        -- (whoever goes over the same rows comes to the same)
        have same : ∀ S', S' 0 = ⟨q + rows, 0, 0, 0, 0⟩ → Runs b shapes S' 0 says → S' rows = S rows := by
          intro S' h0 r'
          obtain ⟨w', h⟩ := all2 S' h0 r'
          rw [hc] at h; exact (congrArg Prod.fst (Out.ok.inj h)).symm
        by_cases ho' : (S rows).objects = objects
        rotate_left
        · rw [show decide ((S rows).objects = objects) = false from decide_eq_false ho']
          refine .inl ⟨rfl, fun _ _ _ S' cs e1 e2 h0 r' he => ?_⟩
          cases e1; rw [ho] at e2; cases e2
          rw [same S' h0 r'] at he
          exact absurd he ho'
        rw [show decide ((S rows).objects = objects) = true from decide_eq_true ho']
        simp only [when_true, ok_then]
        cases hk : own b (S rows).counts (S rows).mixed with
        | panics => exact absurd hk (own_calm _ _ _)
        | no =>
          refine .inl ⟨rfl, fun _ _ _ S' cs e1 e2 h0 r' _ e3 e4 => ?_⟩
          cases e1; rw [ho] at e2; cases e2
          rw [same S' h0 r'] at e3 e4
          unfold own SPARE at hk; rw [ite_eq_left (by omega)] at hk; cases hk
        | ok kinds =>
          simp only [ok_then]
          cases hr : own b ((S rows).counts + (S rows).mixed) (S rows).refs with
          | panics => exact absurd hr (own_calm _ _ _)
          | no =>
            refine .inl ⟨rfl, fun _ _ _ S' cs e1 e2 h0 r' _ e3 e4 => ?_⟩
            cases e1; rw [ho] at e2; cases e2
            rw [same S' h0 r', hr] at e3; cases e3
          | ok cs =>
            simp only [ok_then]
            obtain ⟨r1, r2, r3⟩ := own_ok hr
            have hw := valueWidth_is (n.foldl max 0)
            generalize hwd : valueWidth (n.foldl max 0) = width at *
            obtain ⟨w4, e4, l4, a4, o4⟩ := placesOf_is (b := b) (controls := (S rows).counts + (S rows).mixed) (refs := (S rows).refs) (width := width) (places := firstFar rows + farWords 0 n)
              (base := (S rows).counts + (S rows).mixed + (S rows).refs) (n := ((S rows).refs + 15) / REFS) (i := 0) (p := (S rows).counts + (S rows).mixed + (S rows).refs) (w := w3)
              hw.2 r1 (by omega) (by omega) (by simp)
            rw [e4]
            simp only [ok_then]
            rw [← r2] at e4 a4 ⊢
            cases hx : own b ((S rows).counts + (S rows).mixed + (S rows).refs + (lengthsOf width cs).sum) (S rows).scalars with
            | panics => exact absurd hx (own_calm _ _ _)
            | no =>
              refine .inl ⟨rfl, fun _ _ _ S' cs' e1 e2 h0 r' _ e3 e4 => ?_⟩
              cases e1; rw [ho] at e2; cases e2
              rw [same S' h0 r', hr] at e3; cases e3
              rw [same S' h0 r'] at e4
              unfold own SPARE at hx; rw [ite_eq_left (by omega)] at hx; cases hx
            | ok sc =>
              simp only [ok_then]
              have x1 := (own_ok hx).1
              have ffl : firstFar rows + farWords 0 n < 2 ^ 32 := small
              obtain ⟨w5, e5, a5, l5, o5⟩ := Words.setAll_cut (w := w4) (i := 0) (l := [q, (S rows).counts, (S rows).counts + (S rows).mixed, (S rows).counts + (S rows).mixed + (S rows).refs + (lengthsOf width cs).sum, width, firstFar rows + farWords 0 n])
                (by simp only [List.length_cons, List.length_nil]; omega)
              rw [e5]
              simp only [ok_then]
              split
              · next ends =>
                unfold SPARE at ends
                refine .inr ⟨_, fars, S, says, cs, q, (S rows).counts + (S rows).mixed, rfl, ho', rfl, ?_⟩
                have o5' : ∀ j, 6 ≤ j → w5.at_ j = w4.at_ j := fun j hj => o5 j (.inr (by simpa using hj))
                have len5 : w5.len = to.len := by omega
                have fits : firstFar rows + farWords 0 n + ((S rows).refs + 15) / REFS ≤ to.len := by omega
                have clen : (w5.cut (firstFar rows + farWords 0 n + ((S rows).refs + 15) / REFS)).len = firstFar rows + farWords 0 n + ((S rows).refs + 15) / REFS := by
                  simp only [Words.cut]; omega
                refine ⟨?_, ?_, ?_, f8, by rw [lens], s0, Stands.of_own ho, ls, runs, ?_, rfl, Stands.of_own hr, r3, ?_, fun j hj => ?_, clen, ends⟩
                · have := a5.cut (n := firstFar rows + farWords 0 n + ((S rows).refs + 15) / REFS) (by simp only [List.length_map, List.length_cons, List.length_nil]; omega)
                  have e : [q, (S rows).counts, (S rows).counts + (S rows).mixed, (S rows).counts + (S rows).mixed + (S rows).refs + (lengthsOf width cs).sum, width, firstFar rows + farWords 0 n].map (· % 2 ^ 32) =
                      [q, (S rows).counts, (S rows).counts + (S rows).mixed, (S rows).counts + (S rows).mixed + (S rows).refs + (lengthsOf width cs).sum, width, firstFar rows + farWords 0 n] := by
                    simp only [List.map_cons, List.map_nil]
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt small]
                  rwa [e] at this
                · -- (nobody writes on the far numbers afterwards)
                  have key : ∀ j, (6 ≤ j ∧ j < 14) ∨ (firstFar rows ≤ j ∧ j < firstFar rows + farWords 0 n) → w5.at_ j = w1.at_ j := fun j hj => by
                    rw [o5' j (by omega), o4 j (by omega), o3 j (by omega), o2 j (by omega)]
                  have go : ∀ (kind next : Nat) (l : List (List Nat)), HasFars w1 kind next l → kind + l.length ≤ 8 → firstFar rows ≤ next → next + farWords kind (l.map List.length) ≤ firstFar rows + farWords 0 n →
                      HasFars (w5.cut (firstFar rows + farWords 0 n + ((S rows).refs + 15) / REFS)) kind next l := by
                    intro kind next l
                    induction l generalizing kind next with
                    | nil => intros; trivial
                    | cons far l ih =>
                      rintro ⟨g1, g2, g3, g4⟩ k1 k2 k3
                      simp only [List.length_cons, List.map_cons, farWords] at k1 k3
                      refine ⟨⟨by simp only [List.length_singleton]; omega, fun j v hj => ?_⟩, ⟨by rw [length_farAsWords]; omega, fun j v hj => ?_⟩, g3, ih _ _ g4 (by omega) (by omega) (by omega)⟩
                      · have := (List.getElem?_eq_some_iff.mp hj).1
                        simp only [List.length_singleton] at this
                        rw [← g1.2 j v hj]; exact key _ (by omega)
                      · have := (List.getElem?_eq_some_iff.mp hj).1
                        rw [length_farAsWords] at this
                        rw [← g2.2 j v hj]; exact key _ (by omega)
                  exact go 0 _ fars f1 (by omega) (Nat.le_refl _) (by rw [lens]; exact Nat.le_refl _)
                · refine ⟨by simp only [List.length_singleton]; omega, fun j v hj => ?_⟩
                  cases j with
                  | succ j => simp at hj
                  | zero =>
                    simp at hj; subst hj
                    show w5.at_ 14 = _
                    rw [o5' 14 (by omega), o4 14 (by omega), o3 14 (by omega), a2, Nat.mod_eq_of_lt small]
                · intro j hj1 hj2 hj3
                  have := had j hj1 hj2 hj3
                  have inside : PARTS + COUNTED * (j / EVERY) + 5 ≤ firstFar rows := by unfold firstFar; omega
                  have := (this.same (k := firstFar rows) (n := to.len) (v := w4) ⟨l4, fun k hk => o4 k (by omega)⟩ (.inl (by simpa using inside))).same (k := 0) (n := 6) (v := w5) ⟨l5, fun k hk => o5' k (by omega)⟩ (.inr (by omega))
                  exact this.cut (by simp only [List.length_map, List.length_cons, List.length_nil]; omega)
                · rw [lens, hwd]
                · show w5.at_ _ = _
                  rw [o5' _ (by omega), a4 j (Nat.zero_le _) hj, Nat.mod_eq_of_lt]
                  have := lengthsOf_take_le width cs (REFS * j)
                  omega
              · next ends =>
                refine .inl ⟨rfl, fun _ _ _ S' cs' e1 e2 h0 r' _ e3 e4 => ?_⟩
                cases e1; rw [ho] at e2; cases e2
                rw [same S' h0 r', hr] at e3; cases e3
                rw [same S' h0 r'] at e4
                unfold SPARE at ends; omega

end RowsOfAFile
