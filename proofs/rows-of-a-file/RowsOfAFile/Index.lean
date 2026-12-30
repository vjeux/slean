import RowsOfAFile.Texts

/-!
# An index

`index_rows` of `write.rs`, `index` of `rows.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## As it's written -/

/-- Of each row how much its hash is above the one before it. -/
def putHashes : (last : Nat) → List (Nat × Nat) → Bytes
  | _, [] => []
  | last, r :: l => putNumber (r.1 - last) ++ putHashes r.1 l

/-- `before.filter(|b| b.0 == *hash).map_or(0, |b| b.1)`. -/
def baseOf (before : Option (Nat × Nat)) (hash : Nat) : Nat := match before with
  | some b => if b.1 = hash then b.2 else 0
  | none => 0

/-- Of each row its number, or how much that is above the one before it, which has its hash. -/
def putNumbers : (before : Option (Nat × Nat)) → List (Nat × Nat) → Bytes
  | _, [] => []
  | before, r :: l => putNumber (r.2 - baseOf before r.1) ++ putNumbers (some r) l

/-- `rows.first().map_or(0, |r| r.0)`. -/
def firstHash : List (Nat × Nat) → Nat
  | [] => 0
  | r :: _ => r.1

/-- `index_rows`, and what `Source::piece` puts behind that for a `CodeIndex`: `names` are the numbers of the rows' names, none for a `ConstIndex`. -/
def putIndex (rows : List (Nat × Nat)) (names : List Nat) : Bytes := putHashes (firstHash rows) rows ++ putNumbers none rows ++ putCounts names

/-! ## As it's read -/

/-- The first loop of `index::work`, `n` rows from the `i`-th on. (`checked_add`, then `u32::try_from`: a sum that has no 64 bits has no 32 either.) -/
def hashLoop (b : Bytes) : (n i p hash : Nat) → Words → Out (Nat × Words)
  | 0, _, p, _, w => ok (p, w)
  | n + 1, i, p, hash, w => do
    let (d, p) ← readNumber b p
    if hash + d < 2 ^ 32 then do
      let w ← w.set (2 * i) (hash + d)
      hashLoop b n (i + 1) p (hash + d) w
    else no

/-- `i > 0 && u32_at(to, 2 * i) == u32_at(to, 2 * i - 2)`. -/
def sameHash (w : Words) (i : Nat) : Out Bool := if i = 0 then ok false else do ok ((← w.get (2 * i)) = (← w.get (2 * i - 2)))

/-- The second one. -/
def rowLoop (b : Bytes) : (n i p last : Nat) → Words → Out (Nat × Words)
  | 0, _, p, _, w => ok (p, w)
  | n + 1, i, p, last, w => do
    let (v, p) ← readNumber b p
    let same ← sameHash w i
    let last := if same then last + v else v
    if last < 2 ^ 32 then do
      let w ← w.set (2 * i + 1) last
      rowLoop b n (i + 1) p last w
    else no

/-- The third one, whose words begin with the `at_`-th. -/
def nameNumberLoop (b : Bytes) : (n at_ p : Nat) → Words → Out (Nat × Words)
  | 0, _, p, w => ok (p, w)
  | n + 1, at_, p, w => do
    let (v, p) ← readNumber b p
    if v < 2 ^ 32 then do
      let w ← w.set at_ v
      nameNumberLoop b n (at_ + 1) p w
    else no

/-- `if are_named { .. }`. -/
def namesLoop (b : Bytes) (named : Bool) (rows p : Nat) (w : Words) : Out (Nat × Words) := if named then nameNumberLoop b rows (2 * rows) p w else ok (p, w)

/-- `index::size`, in words. -/
def indexSize (rows : Nat) (named : Bool) : Nat := 2 * rows + if named then rows else 0

/-- `index::work`. -/
def indexWork (b : Bytes) (first rows : Nat) (named : Bool) (to : Words) : Out Words := do
  let (p, w) ← hashLoop b rows 0 0 first to
  let (p, w) ← rowLoop b rows 0 p 0 w
  let (p, w) ← namesLoop b named rows p w
  if p + SPARE = b.length then ok (w.cut (indexSize rows named)) else no

/-! ## Whatever the bytes are -/

theorem hashLoop_ok {b : Bytes} {n i p hash : Nat} {w : Words} (hw : 2 * (i + n) ≤ w.len) : Calm (hashLoop b n i p hash w) ∧ ∀ q w', hashLoop b n i p hash w = ok (q, w') → w'.len = w.len := by
  induction n generalizing i p hash w with
  | zero => exact ⟨nofun, fun q w' h => by cases h; rfl⟩
  | succ n ih =>
    rw [hashLoop]
    refine ⟨calm_then (readNumber_calm b p) fun r _ => ?_, fun q w' h => ?_⟩
    · obtain ⟨d, p1⟩ := r
      simp only
      split
      · obtain ⟨w1, e, _, s⟩ := Words.set_is (w := w) (i := 2 * i) (hash + d) (by omega)
        rw [e]; exact (ih (by rw [s.1]; omega)).1
      · exact calm_no
    · obtain ⟨⟨d, p1⟩, _, h⟩ := then_ok.mp h
      simp only at h
      split at h
      · obtain ⟨w1, e, _, s⟩ := Words.set_is (w := w) (i := 2 * i) (hash + d) (by omega)
        rw [e] at h
        rw [(ih (by rw [s.1]; omega)).2 _ _ h, s.1]
      · cases h

theorem sameHash_is {w : Words} {i : Nat} (hw : 2 * i < w.len) : sameHash w i = ok (decide (0 < i ∧ w.at_ (2 * i) = w.at_ (2 * i - 2))) := by
  unfold sameHash
  by_cases z : i = 0
  · subst z; rfl
  · rw [ite_eq_right z, Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
    simp only [ok_then]
    congr 1
    simp; omega

theorem rowLoop_ok {b : Bytes} {n i p last : Nat} {w : Words} (hw : 2 * (i + n) ≤ w.len) : Calm (rowLoop b n i p last w) ∧ ∀ q w', rowLoop b n i p last w = ok (q, w') → w'.len = w.len := by
  induction n generalizing i p last w with
  | zero => exact ⟨nofun, fun q w' h => by cases h; rfl⟩
  | succ n ih =>
    rw [rowLoop, sameHash_is (by omega)]
    simp only [ok_then]
    refine ⟨calm_then (readNumber_calm b p) fun r _ => ?_, fun q w' h => ?_⟩
    · obtain ⟨v, p1⟩ := r
      simp only
      generalize (if decide (0 < i ∧ w.at_ (2 * i) = w.at_ (2 * i - 2)) = true then last + v else v) = l
      split
      · obtain ⟨w1, e, _, s⟩ := Words.set_is (w := w) (i := 2 * i + 1) l (by omega)
        rw [e]; exact (ih (by rw [s.1]; omega)).1
      · exact calm_no
    · obtain ⟨⟨v, p1⟩, _, h⟩ := then_ok.mp h
      simp only at h
      generalize (if decide (0 < i ∧ w.at_ (2 * i) = w.at_ (2 * i - 2)) = true then last + v else v) = l at h
      split at h
      · obtain ⟨w1, e, _, s⟩ := Words.set_is (w := w) (i := 2 * i + 1) l (by omega)
        rw [e] at h
        rw [(ih (by rw [s.1]; omega)).2 _ _ h, s.1]
      · cases h

theorem nameNumberLoop_ok {b : Bytes} {n at_ p : Nat} {w : Words} (hw : at_ + n ≤ w.len) : Calm (nameNumberLoop b n at_ p w) ∧ ∀ q w', nameNumberLoop b n at_ p w = ok (q, w') → w'.len = w.len := by
  induction n generalizing at_ p w with
  | zero => exact ⟨nofun, fun q w' h => by cases h; rfl⟩
  | succ n ih =>
    rw [nameNumberLoop]
    refine ⟨calm_then (readNumber_calm b p) fun r _ => ?_, fun q w' h => ?_⟩
    · obtain ⟨v, p1⟩ := r
      simp only
      split
      · obtain ⟨w1, e, _, s⟩ := Words.set_is (w := w) (i := at_) v (by omega)
        rw [e]; exact (ih (by rw [s.1]; omega)).1
      · exact calm_no
    · obtain ⟨⟨v, p1⟩, _, h⟩ := then_ok.mp h
      simp only at h
      split at h
      · obtain ⟨w1, e, _, s⟩ := Words.set_is (w := w) (i := at_) v (by omega)
        rw [e] at h
        rw [(ih (by rw [s.1]; omega)).2 _ _ h, s.1]
      · cases h

theorem namesLoop_ok {b : Bytes} {named : Bool} {rows p : Nat} {w : Words} (hw : w.len = indexSize rows named) : Calm (namesLoop b named rows p w) ∧ ∀ q w', namesLoop b named rows p w = ok (q, w') → w'.len = w.len := by
  unfold indexSize at hw
  unfold namesLoop
  cases named with
  | false => exact ⟨nofun, fun q w' h => by cases h; rfl⟩
  | true =>
    simp only [↓reduceIte] at hw ⊢
    exact nameNumberLoop_ok (by omega)

/-- **Whatever the bytes are,** there's no such piece, or each of its rows has its words; and never a panic. -/
theorem index_ok {b : Bytes} {first rows : Nat} {named : Bool} {to : Words} (hw : to.len = indexSize rows named) :
    Calm (indexWork b first rows named to) ∧ ∀ w, indexWork b first rows named to = ok w → w.len = indexSize rows named := by
  have two : 2 * rows ≤ to.len := by rw [hw]; exact Nat.le_add_right _ _
  obtain ⟨c1, k1⟩ := hashLoop_ok (b := b) (n := rows) (i := 0) (p := 0) (hash := first) (w := to) (by omega)
  unfold indexWork
  cases h1 : hashLoop b rows 0 0 first to with
  | no => exact ⟨nofun, nofun⟩
  | panics => exact absurd h1 c1
  | ok r =>
    obtain ⟨p, w1⟩ := r
    have l1 := k1 _ _ h1
    simp only [ok_then]
    obtain ⟨c2, k2⟩ := rowLoop_ok (b := b) (n := rows) (i := 0) (p := p) (last := 0) (w := w1) (by omega)
    cases h2 : rowLoop b rows 0 p 0 w1 with
    | no => exact ⟨nofun, nofun⟩
    | panics => exact absurd h2 c2
    | ok r =>
      obtain ⟨p, w2⟩ := r
      have l2 := k2 _ _ h2
      simp only [ok_then]
      obtain ⟨c3, k3⟩ := namesLoop_ok (b := b) (named := named) (rows := rows) (p := p) (w := w2) (by omega)
      cases h3 : namesLoop b named rows p w2 with
      | no => exact ⟨nofun, nofun⟩
      | panics => exact absurd h3 c3
      | ok r =>
        obtain ⟨p, w3⟩ := r
        have l3 := k3 _ _ h3
        simp only [ok_then]
        split
        · exact ⟨nofun, fun w h => by cases h; simp only [Words.cut]; omega⟩
        · exact ⟨nofun, nofun⟩

/-! The hashes of a piece never go down, whatever its bytes are: each is said by how much it's above the one before. -/

theorem hashLoop_rises {b : Bytes} {n i p hash q : Nat} {w w' : Words} (hw : 2 * (i + n) ≤ w.len) (e : hashLoop b n i p hash w = ok (q, w')) :
    (∀ j, j < 2 * i → w'.at_ j = w.at_ j) ∧ ∀ j, i ≤ j → j < i + n → hash ≤ w'.at_ (2 * j) ∧ (i < j → w'.at_ (2 * (j - 1)) ≤ w'.at_ (2 * j)) := by
  induction n generalizing i p hash w with
  | zero => cases e; exact ⟨fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    rw [hashLoop] at e
    obtain ⟨⟨d, p1⟩, _, e⟩ := then_ok.mp e
    simp only at e
    split at e
    · next small =>
      obtain ⟨w1, e1, a1, s⟩ := Words.set_is (w := w) (i := 2 * i) (hash + d) (by omega)
      rw [e1] at e
      obtain ⟨k1, k2⟩ := ih (by rw [s.1]; omega) e
      have mine : w'.at_ (2 * i) = hash + d := by rw [k1 _ (by omega), a1, Nat.mod_eq_of_lt small]
      refine ⟨fun j hj => by rw [k1 _ (by omega), s.2 _ (by omega)], fun j h1 h2 => ?_⟩
      by_cases c : j = i
      · subst c; exact ⟨by omega, fun h => by omega⟩
      · obtain ⟨g1, g2⟩ := k2 j (by omega) (by omega)
        refine ⟨by omega, fun _ => ?_⟩
        by_cases d' : j = i + 1
        · subst d'; rw [Nat.add_sub_cancel, mine]; exact g1
        · exact g2 (by omega)
    · cases e
theorem rowLoop_keeps {b : Bytes} {n i p last q : Nat} {w w' : Words} (hw : 2 * (i + n) ≤ w.len) (e : rowLoop b n i p last w = ok (q, w')) (j : Nat) : w'.at_ (2 * j) = w.at_ (2 * j) := by
  induction n generalizing i p last w with
  | zero => cases e; rfl
  | succ n ih =>
    rw [rowLoop, sameHash_is (by omega)] at e
    obtain ⟨⟨v, p1⟩, _, e⟩ := then_ok.mp e
    simp only [ok_then] at e
    generalize (if decide (0 < i ∧ w.at_ (2 * i) = w.at_ (2 * i - 2)) = true then last + v else v) = l at e
    split at e
    · obtain ⟨w1, e1, _, s⟩ := Words.set_is (w := w) (i := 2 * i + 1) l (by omega)
      rw [e1] at e
      rw [ih (by rw [s.1]; omega) e, s.2 _ (by omega)]
    · cases e
theorem nameNumberLoop_keeps {b : Bytes} {n at_ p q : Nat} {w w' : Words} (hw : at_ + n ≤ w.len) (e : nameNumberLoop b n at_ p w = ok (q, w')) (j : Nat) (hj : j < at_) : w'.at_ j = w.at_ j := by
  induction n generalizing at_ p w with
  | zero => cases e; rfl
  | succ n ih =>
    rw [nameNumberLoop] at e
    obtain ⟨⟨v, p1⟩, _, e⟩ := then_ok.mp e
    simp only at e
    split at e
    · obtain ⟨w1, e1, _, s⟩ := Words.set_is (w := w) (i := at_) v (by omega)
      rw [e1] at e
      rw [ih (by rw [s.1]; omega) e (by omega), s.2 _ (by omega)]
    · cases e

theorem index_rises {b : Bytes} {first rows : Nat} {named : Bool} {to w : Words} (hw : to.len = indexSize rows named) (e : indexWork b first rows named to = ok w) : ∀ i j, i ≤ j → j < rows → w.at_ (2 * i) ≤ w.at_ (2 * j) := by
  have two : 2 * rows ≤ to.len := by rw [hw]; exact Nat.le_add_right _ _
  unfold indexWork at e
  obtain ⟨⟨p1, w1⟩, e1, e⟩ := then_ok.mp e
  obtain ⟨⟨p2, w2⟩, e2, e⟩ := then_ok.mp e
  obtain ⟨⟨p3, w3⟩, e3, e⟩ := then_ok.mp e
  have l1 := (hashLoop_ok (b := b) (n := rows) (i := 0) (p := 0) (hash := first) (w := to) (by omega)).2 _ _ e1
  have l2 := (rowLoop_ok (b := b) (n := rows) (i := 0) (p := p1) (last := 0) (w := w1) (by omega)).2 _ _ e2
  simp only at e
  split at e
  · cases e
    have up := (hashLoop_rises (by omega) e1).2
    have same : ∀ j, j < rows → w3.at_ (2 * j) = w1.at_ (2 * j) := fun j hj => by
      rw [← rowLoop_keeps (by omega) e2 j]
      unfold namesLoop at e3
      split at e3
      · next n => subst n; exact nameNumberLoop_keeps (by unfold indexSize at hw; simp only [↓reduceIte] at hw; omega) e3 _ (by omega)
      · cases e3; rfl
    intro i j hij hj
    show w3.at_ (2 * i) ≤ w3.at_ (2 * j)
    rw [same i (by omega), same j hj]
    induction j with
    | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ j ih =>
      by_cases c : i = j + 1
      · subst c; exact Nat.le_refl _
      · have := ih (by omega) (by omega)
        have := (up (j + 1) (Nat.zero_le _) (by omega)).2 (by omega)
        rw [Nat.add_sub_cancel] at this
        omega
  · cases e

/-! ## What was written is what's read -/

/-- The order of an index: by the hashes, and by the numbers where these are the same (`sort_unstable`). -/
def InOrder (rows : List (Nat × Nat)) : Prop := rows.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2

theorem hashLoop_put {b : Bytes} {l : List (Nat × Nat)} {i p last : Nat} {w : Words} (hw : 2 * (i + l.length) ≤ w.len) (h : ∀ r ∈ l, r.1 < 2 ^ 32) (up : ∀ r ∈ l, last ≤ r.1) (ord : InOrder l) (st : Stands b p (putHashes last l))
    (hp : p + (putHashes last l).length + 8 ≤ b.length) :
    ∃ w', hashLoop b l.length i p last w = ok (p + (putHashes last l).length, w') ∧ w'.len = w.len ∧ (∀ j r, l[j]? = some r → w'.at_ (2 * (i + j)) = r.1) ∧ ∀ j, j < 2 * i → w'.at_ j = w.at_ j := by
  induction l generalizing i p last w with
  | nil => exact ⟨w, rfl, rfl, by simp, fun _ _ => rfl⟩
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨u1, _⟩ := List.forall_mem_cons.mp up
    obtain ⟨o1, o2⟩ := List.pairwise_cons.mp ord
    simp only [List.length_cons, putHashes, List.length_append] at hw st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    obtain ⟨w1, e1, a1, s1⟩ := Words.set_is (w := w) (i := 2 * i) r.1 (by omega)
    obtain ⟨w2, e2, l2, a2, k2⟩ := ih (i := i + 1) (last := r.1) (w := w1) (by rw [s1.1]; omega) h2 (fun x hx => by rcases o1 x hx with g | g <;> omega) o2 st2 (by omega)
    refine ⟨w2, ?_, by rw [l2, s1.1], fun j x hj => ?_, fun j hj => by rw [k2 j (by omega), s1.2 j (by omega)]⟩
    · rw [hashLoop, readNumber_put st1 (by omega) (by omega)]
      simp only [ok_then]
      rw [show last + (r.1 - last) = r.1 by omega, ite_eq_left h1, e1]
      simp only [ok_then]
      rw [e2, Nat.add_assoc]
    · cases j with
      | zero => simp at hj; subst hj; rw [Nat.add_zero, k2 _ (by omega), a1, Nat.mod_eq_of_lt h1]
      | succ j =>
        have := a2 j x (by simpa using hj)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem rowLoop_put {b : Bytes} {all l : List (Nat × Nat)} {i p : Nat} {before : Option (Nat × Nat)} {w : Words} (e : all.drop i = l) (hi : i ≤ all.length) (hb : before = if i = 0 then none else all[i - 1]?) (hw : 2 * all.length ≤ w.len) (h : ∀ r ∈ all, r.2 < 2 ^ 32)
    (ord : InOrder all) (hash : ∀ j r, all[j]? = some r → w.at_ (2 * j) = r.1) (st : Stands b p (putNumbers before l)) (hp : p + (putNumbers before l).length + 8 ≤ b.length) :
    ∃ w', rowLoop b l.length i p (before.elim 0 (·.2)) w = ok (p + (putNumbers before l).length, w') ∧ w'.len = w.len ∧ (∀ j r, i ≤ j → all[j]? = some r → w'.at_ (2 * j + 1) = r.2) ∧ (∀ j, w'.at_ (2 * j) = w.at_ (2 * j)) ∧ (∀ j, j < i → w'.at_ (2 * j + 1) = w.at_ (2 * j + 1)) ∧
      ∀ j, 2 * all.length ≤ j → w'.at_ j = w.at_ j := by
  induction l generalizing i p before w with
  | nil =>
    refine ⟨w, rfl, rfl, fun j r hj hr => ?_, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have := (List.getElem?_eq_some_iff.mp hr).1
    have := congrArg List.length e
    simp at this; omega
  | cons r l ih =>
    have il : i < all.length := by
      have := congrArg List.length e
      simp at this; omega
    have hr : all[i]? = some r := by
      have := congrArg (·[0]?) e
      simpa using this
    have h1 : r.2 < 2 ^ 32 := h r (List.mem_of_getElem? hr)
    simp only [List.length_cons, putNumbers, List.length_append] at st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    -- whose hash it has
    have base : (if decide (0 < i ∧ w.at_ (2 * i) = w.at_ (2 * i - 2)) = true then before.elim 0 (·.2) + (r.2 - baseOf before r.1) else r.2 - baseOf before r.1) = r.2 := by
      by_cases z : i = 0
      · subst z
        rw [ite_eq_left rfl] at hb
        subst hb
        simp [baseOf]
      · rw [ite_eq_right z] at hb
        have hq : all[i - 1]? = some all[i - 1] := List.getElem?_eq_getElem (by omega)
        rw [hq] at hb
        rw [hb]
        have w1 := hash i r hr
        have w2 := hash (i - 1) _ hq
        rw [show 2 * (i - 1) = 2 * i - 2 by omega] at w2
        have o := List.pairwise_iff_getElem.mp ord (i - 1) i (by omega) il (by omega)
        have er : all[i] = r := by
          rw [List.getElem?_eq_getElem il] at hr
          exact Option.some.inj hr
        rw [er] at o
        simp only [w1, w2, baseOf, Option.elim_some, decide_eq_true_eq]
        by_cases s : r.1 = all[i - 1].1
        · rw [ite_eq_left ⟨by omega, s⟩, ite_eq_left s.symm]; omega
        · rw [ite_eq_right (fun g => s g.2), ite_eq_right (fun g => s g.symm)]; omega
    obtain ⟨w1, e1, a1, s1⟩ := Words.set_is (w := w) (i := 2 * i + 1) r.2 (by omega)
    obtain ⟨w2, e2, l2, a2, k2, o2, t2⟩ := ih (i := i + 1) (before := some r) (w := w1) (by
        have := congrArg (List.drop 1) e
        rwa [List.drop_drop, show i + 1 = i + 1 from rfl, List.drop_succ_cons, List.drop_zero] at this) (by omega) (by rw [ite_eq_right (by omega), Nat.add_sub_cancel]; exact hr.symm) (by rw [s1.1]; exact hw)
      (fun j x hj => by rw [s1.2 _ (by omega)]; exact hash j x hj) st2 (by omega)
    refine ⟨w2, ?_, by rw [l2, s1.1], fun j x hj hx => ?_, fun j => by rw [k2 j, s1.2 _ (by omega)], fun j hj => by rw [o2 j (by omega), s1.2 _ (by omega)], fun j hj => by rw [t2 j hj, s1.2 _ (by omega)]⟩
    · rw [rowLoop, readNumber_put st1 (by omega) (by omega), sameHash_is (by omega)]
      simp only [ok_then]
      rw [base, ite_eq_left h1, e1]
      simp only [ok_then]
      simp only [Option.elim_some] at e2
      rw [e2, Nat.add_assoc]
    · by_cases c : j = i
      · subst c
        rw [hr] at hx; cases hx
        rw [o2 j (by omega), a1, Nat.mod_eq_of_lt h1]
      · exact a2 j x (by omega) hx

theorem nameNumberLoop_put {b : Bytes} {l : List Nat} {at_ p : Nat} {w : Words} (hw : at_ + l.length ≤ w.len) (h : ∀ v ∈ l, v < 2 ^ 32) (st : Stands b p (putCounts l)) (hp : p + (putCounts l).length + 8 ≤ b.length) :
    ∃ w', nameNumberLoop b l.length at_ p w = ok (p + (putCounts l).length, w') ∧ w'.Has at_ l ∧ Words.Same w w' at_ l.length := by
  induction l generalizing at_ p w with
  | nil => exact ⟨w, rfl, ⟨hw, by simp⟩, rfl, fun _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [putCounts, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at hw st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    obtain ⟨w1, e1, a1, s1⟩ := Words.set_is (w := w) (i := at_) v (by omega)
    obtain ⟨w2, e2, a2, s2⟩ := ih (at_ := at_ + 1) (w := w1) (by rw [s1.1]; omega) h2 st2 (by simp only [putCounts]; omega)
    refine ⟨w2, ?_, ⟨by rw [s2.1, s1.1]; exact hw, fun j x hj => ?_⟩, by rw [s2.1, s1.1], fun j hj => by rw [s2.2 j (by omega), s1.2 j (by omega)]⟩
    · rw [nameNumberLoop, readNumber_put st1 (by omega) (by omega)]
      simp only [ok_then]
      rw [ite_eq_left h1, e1]
      simp only [ok_then]
      rw [e2]
      simp only [putCounts, Nat.add_assoc]
    · cases j with
      | zero => simp at hj; subst hj; rw [Nat.add_zero, s2.2 at_ (.inl (by omega)), a1, Nat.mod_eq_of_lt h1]
      | succ j =>
        have := a2.2 j x (by simpa using hj)
        rwa [show at_ + 1 + j = at_ + (j + 1) by omega] at this

/-- **An index: whoever reads what was written gets the same,** of each row its hash and its number, and of a function its name's. `first` is the piece's first hash, as the front says it. -/
theorem index_is_read {rows : List (Nat × Nat)} {names : List Nat} {named : Bool} {spare : Bytes} {to : Words} (hs : spare.length = SPARE) (h : ∀ r ∈ rows, r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32) (ord : InOrder rows) (hn : names.length = if named then rows.length else 0)
    (h' : ∀ v ∈ names, v < 2 ^ 32) (hw : to.len = indexSize rows.length named) :
    ∃ w, indexWork (putIndex rows names ++ spare) (firstHash rows) rows.length named to = ok w ∧ (∀ i r, rows[i]? = some r → w.get (2 * i) = ok r.1 ∧ w.get (2 * i + 1) = ok r.2) ∧ ∀ i v, names[i]? = some v → w.get (2 * rows.length + i) = ok v := by
  generalize hb : putIndex rows names ++ spare = b
  have st : Stands b 0 (putIndex rows names) := hb ▸ .whole _ _
  have lb : b.length = (putHashes (firstHash rows) rows).length + (putNumbers none rows).length + (putCounts names).length + 16 := by rw [← hb]; simp [putIndex, hs, SPARE, Nat.add_assoc]
  unfold putIndex at st
  obtain ⟨st, st3⟩ := st.split
  obtain ⟨st1, st2⟩ := st.split
  simp only [Nat.zero_add, List.length_append] at st2 st3
  have hw' := hw
  unfold indexSize at hw'
  have least : ∀ r ∈ rows, firstHash rows ≤ r.1 := by
    intro r hr
    cases rows with
    | nil => simp at hr
    | cons a l =>
      rcases List.mem_cons.mp hr with e | m
      · rw [e]; exact Nat.le_refl _
      · rcases (List.pairwise_cons.mp ord).1 r m with g | g <;> simp only [firstHash] <;> omega
  obtain ⟨w1, e1, l1, a1, -⟩ := hashLoop_put (i := 0) (w := to) (by omega) (fun r hr => (h r hr).1) least ord st1 (by omega)
  obtain ⟨w2, e2, l2, a2, k2, -, -⟩ := rowLoop_put (all := rows) (l := rows) (i := 0) (before := none) (w := w1) rfl (Nat.zero_le _) rfl (by omega) (fun r hr => (h r hr).2) ord (fun j r hr => by have := a1 j r hr; rwa [Nat.zero_add] at this) st2 (by omega)
  simp only [Option.elim_none, Nat.zero_add] at e1 e2
  -- the names, where there are some
  have third : ∃ w3, namesLoop b named rows.length ((putHashes (firstHash rows) rows).length + (putNumbers none rows).length) w2 =
      ok ((putHashes (firstHash rows) rows).length + (putNumbers none rows).length + (putCounts names).length, w3) ∧ w3.len = w2.len ∧ (∀ j, j < 2 * rows.length → w3.at_ j = w2.at_ j) ∧ ∀ i v, names[i]? = some v → w3.at_ (2 * rows.length + i) = v := by
    cases named with
    | false =>
      have : names = [] := by simpa using hn
      subst this
      exact ⟨w2, by simp [putCounts, namesLoop], rfl, fun _ _ => rfl, by simp⟩
    | true =>
      simp only [↓reduceIte, namesLoop] at hn hw' ⊢
      obtain ⟨w3, e3, a3, s3⟩ := nameNumberLoop_put (at_ := 2 * rows.length) (w := w2) (by omega) h' st3 (by omega)
      rw [hn] at e3
      exact ⟨w3, e3, s3.1, fun j hj => s3.2 j (.inl hj), a3.2⟩
  obtain ⟨w3, e3, l3, o3, a3⟩ := third
  refine ⟨w3.cut (indexSize rows.length named), ?_, fun i r hr => ?_, fun i v hv => ?_⟩
  · unfold indexWork
    rw [e1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    rw [e3]
    simp only [ok_then]
    rw [ite_eq_left (by unfold SPARE; omega)]
  · have il := (List.getElem?_eq_some_iff.mp hr).1
    have g1 := a1 i r hr
    have g2 := a2 i r (Nat.zero_le _) hr
    rw [Nat.zero_add] at g1
    constructor
    · rw [Words.get, ite_eq_left (by simp only [Words.cut, indexSize]; omega)]
      show ok (w3.at_ (2 * i)) = _
      rw [o3 _ (by omega), k2, g1]
    · rw [Words.get, ite_eq_left (by simp only [Words.cut, indexSize]; omega)]
      show ok (w3.at_ (2 * i + 1)) = _
      rw [o3 _ (by omega), g2]
  · have il := (List.getElem?_eq_some_iff.mp hv).1
    rw [Words.get, ite_eq_left (by simp only [Words.cut, indexSize]; omega)]
    exact congrArg ok (a3 i v hv)

end RowsOfAFile
