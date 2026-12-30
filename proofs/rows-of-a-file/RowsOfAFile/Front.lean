import RowsOfAFile.Exprs
import RowsOfAFile.Runs
import RowsOfAFile.Disk
import RowsOfAFile.Values

/-!
# The front

The end of `Front::bytes` of `write.rs`, `Front::new` and `array` of `read.rs`, and the rows of its arrays.
-/

namespace RowsOfAFile

open Out

/-! ## As it's written -/

/-- An array of the front, by the numbers of `Array` and `Table`: how many entries it has, and its bytes. -/
structure Arr where
  what : Nat
  table : Nat
  count : Nat
  bytes : Bytes

/-- `ArrayRow`. -/
def putArrRow (a : Arr) (at_ : Nat) : Bytes := [UInt8.ofNat a.what, UInt8.ofNat a.table, 0, 0] ++ bytes 4 a.count ++ bytes 4 at_

/-- The loop over the arrays, the first of which begins at `at_`. -/
def putArrRows : (at_ : Nat) → List Arr → Bytes
  | _, [] => []
  | at_, a :: l => putArrRow a at_ ++ putArrRows (at_ + a.bytes.length) l

/-- The end of `Front::bytes`, where the arrays are in their order. (`ARRAY_ROW` is 12.) -/
def putFront (l : List Arr) : Bytes := bytes 4 l.length ++ putArrRows (4 + 12 * l.length) l ++ (l.map Arr.bytes).flatten

/-! ## As it's read -/

/-- `ENTRIES`: how long an entry of each kind of array is; of the makers' it says 0, and of the kind 8, which is none. -/
def ENTRIES : List Nat := [12, 24, 4, 96, 8, 4, 24, 4, 0, 0, 24]

/-- `Front::arrays`: of each kind and table where the array begins, and how many entries it has. -/
abbrev Slots := Nat → Nat → Nat × Nat

/-- `last >= Some((what, table))`. -/
def isBehind (last : Option (Nat × Nat)) (what table : Nat) : Bool := match last with
  | none => true
  | some l => l.1 < what ∨ l.1 = what ∧ l.2 < table

/-- The loop in `Front::new`. (Neither the product nor the sum has more than 64 bits.) -/
def frontLoop (b : Bytes) : (n i : Nat) → (last : Option (Nat × Nat)) → Slots → Out Slots
  | 0, _, _, slots => ok slots
  | n + 1, i, last, slots => do
    let row ← get b (4 + i * 12) 12
    let what ← byteAt row 0
    let table ← byteAt row 1
    let count ← wordOf 4 row 1
    let at_ ← wordOf 4 row 2
    let each ← of ENTRIES[what]?
    if at_ % 4 ≠ 0 ∨ at_ + each * count > b.length ∨ isBehind last what table = false then no else
    if table < 18 then frontLoop b n (i + 1) (some (what, table)) (fun w t => if w = what ∧ t = table then (at_, count) else slots w t) else no

/-- `Front::new`. -/
def frontNew (b : Bytes) : Out Slots := do
  let n ← le <$> get b 0 4
  frontLoop b n 0 none fun _ _ => (0, 0)

/-- `Front::array`. -/
def Slots.array (s : Slots) (b : Bytes) (what table : Nat) : Out Bytes := do
  let each ← idx ENTRIES what
  cut b (s what table).1 (each * (s what table).2)

/-! ## Whatever the bytes are -/

/-- Each array is inside of the front. -/
def Slots.Inside (s : Slots) (length : Nat) : Prop := ∀ what table each, ENTRIES[what]? = some each → (s what table).1 + each * (s what table).2 ≤ length

theorem wordOf_some {n k : Nat} {w : Bytes} (h : n * k + n ≤ w.length) : ∃ v, wordOf n w k = ok v ∧ v < 256 ^ n := by
  refine ⟨le ((w.drop (n * k)).take n), by rw [wordOf, cut_of h]; rfl, ?_⟩
  have := le_lt ((w.drop (n * k)).take n)
  rwa [show ((w.drop (n * k)).take n).length = n by simp; omega] at this

theorem frontLoop_ok {b : Bytes} {n i : Nat} {last : Option (Nat × Nat)} {slots : Slots} (h : slots.Inside b.length) : Calm (frontLoop b n i last slots) ∧ ∀ s, frontLoop b n i last slots = ok s → s.Inside b.length := by
  induction n generalizing i last slots with
  | zero => exact ⟨nofun, fun s e => by cases e; exact h⟩
  | succ n ih =>
    rw [frontLoop]
    cases g : get b (4 + i * 12) 12 with
    | no => exact ⟨nofun, nofun⟩
    | panics => exact absurd g (calm_get _ _ _)
    | ok row =>
      have lr := (get_ok g).2.2
      obtain ⟨c0, -, e0⟩ := byteAt_calm (b := row) (i := 0) (by omega)
      obtain ⟨c1, -, e1⟩ := byteAt_calm (b := row) (i := 1) (by omega)
      obtain ⟨count, e2, -⟩ := wordOf_some (n := 4) (k := 1) (w := row) (by omega)
      obtain ⟨at_, e3, -⟩ := wordOf_some (n := 4) (k := 2) (w := row) (by omega)
      simp only [ok_then]
      rw [e0]
      simp only [ok_then]
      rw [e1]
      simp only [ok_then]
      rw [e2]
      simp only [ok_then]
      rw [e3]
      simp only [ok_then]
      cases e4 : ENTRIES[c0.toNat]? with
      | none => exact ⟨nofun, nofun⟩
      | some each =>
        simp only [of_some, ok_then]
        split
        · exact ⟨nofun, nofun⟩
        · next c =>
          split
          · refine ih fun w t each' he => ?_
            by_cases d : w = c0.toNat ∧ t = c1.toNat
            · simp only [d, and_self, ↓reduceIte]
              rw [d.1, e4] at he; cases he; omega
            · rw [ite_eq_right d]; exact h w t each' he
          · exact ⟨nofun, nofun⟩

theorem frontNew_ok (b : Bytes) : Calm (frontNew b) ∧ ∀ s, frontNew b = ok s → s.Inside b.length := by
  unfold frontNew
  have start : Slots.Inside (fun _ _ => (0, 0)) b.length := fun _ _ _ _ => by simp
  refine ⟨calm_then (calm_map (calm_get _ _ _)) fun n _ => (frontLoop_ok start).1, fun s h => ?_⟩
  obtain ⟨n, _, h⟩ := then_ok.mp h
  exact (frontLoop_ok start).2 s h

theorem Slots.Inside.array {s : Slots} {b : Bytes} (h : s.Inside b.length) {what : Nat} (hw : what < 11) (table : Nat) : ∃ x, s.array b what table = ok x ∧ ∀ each, ENTRIES[what]? = some each → x.length = each * (s what table).2 := by
  have hq : ENTRIES[what]? = some ENTRIES[what] := List.getElem?_eq_getElem (by simpa [ENTRIES] using hw)
  have := h what table _ hq
  unfold Slots.array
  rw [idx_is hq]
  simp only [ok_then]
  rw [cut_of this]
  exact ⟨_, rfl, fun each he => by rw [hq] at he; cases he; simp; omega⟩

/-! ## What was written is what's read -/

/-- What the arrays of a front are: in their order, no two of one kind and table; each entry as long as the reader takes it to be, all of them a multiple of 4. -/
structure Arrs (l : List Arr) : Prop where
  order : l.Pairwise fun a b => a.what < b.what ∨ a.what = b.what ∧ a.table < b.table
  what : ∀ a ∈ l, a.what < 11 ∧ a.table < 18 ∧ a.count < 2 ^ 32
  long : ∀ a ∈ l, ∀ each, ENTRIES[a.what]? = some each → a.bytes.length % 4 = 0 ∧ each * a.count ≤ a.bytes.length ∧ (a.what ≠ 9 → a.bytes.length = each * a.count)
  small : (putFront l).length < 2 ^ 32

theorem length_putArrRows (at_ : Nat) (l : List Arr) : (putArrRows at_ l).length = 12 * l.length := by
  induction l generalizing at_ with
  | nil => rfl
  | cons a l ih => simp only [putArrRows, putArrRow, List.length_append, ih, length_bytes, List.length_cons, List.length_nil]; omega

theorem length_putFront (l : List Arr) : (putFront l).length = 4 + 12 * l.length + ((l.map Arr.bytes).flatten).length := by
  simp only [putFront, List.length_append, length_bytes, length_putArrRows]

/-- Where the array `k` begins. -/
def arrAt (l : List Arr) (k : Nat) : Nat := 4 + 12 * l.length + ((l.take k).map fun a => a.bytes.length).sum

theorem putArrRows_at {at_ k : Nat} {l : List Arr} {a : Arr} (h : l[k]? = some a) : Stands (putArrRows at_ l) (12 * k) (putArrRow a (at_ + ((l.take k).map fun a => a.bytes.length).sum)) := by
  induction l generalizing at_ k with
  | nil => simp at h
  | cons x l ih =>
    have lx : (putArrRow x at_).length = 12 := by simp [putArrRow]
    cases k with
    | zero => simp at h; subst h; exact ⟨[], putArrRows (at_ + x.bytes.length) l, by simp [putArrRows], rfl⟩
    | succ k =>
      have := ih (at_ := at_ + x.bytes.length) (by simpa using h)
      obtain ⟨u, v, e1, e2⟩ := this
      refine ⟨putArrRow x at_ ++ u, v, by simp only [putArrRows, e1, List.append_assoc, List.take_succ_cons, List.map_cons, List.sum_cons]; simp only [Nat.add_assoc], by simp [lx, e2]; omega⟩

/-- **The front's arrays are found again,** each where it was put. -/
theorem frontNew_is {l : List Arr} (h : Arrs l) : ∃ s, frontNew (putFront l) = ok s ∧ (∀ k a, l[k]? = some a → s a.what a.table = (arrAt l k, a.count) ∧ Stands (putFront l) (arrAt l k) a.bytes) ∧
    ∀ w t, (∀ a ∈ l, ¬(a.what = w ∧ a.table = t)) → s w t = (0, 0) := by
  have lf := length_putFront l
  have small := h.small
  -- where everything stands
  have st : Stands (putFront l) 0 (bytes 4 l.length ++ putArrRows (4 + 12 * l.length) l ++ (l.map Arr.bytes).flatten) := ⟨[], [], by simp [putFront], rfl⟩
  obtain ⟨st, st3⟩ := st.split
  obtain ⟨st1, st2⟩ := st.split
  simp only [Nat.zero_add, List.length_append, length_bytes, length_putArrRows] at st2 st3
  have arrStands : ∀ k a, l[k]? = some a → Stands (putFront l) (arrAt l k) a.bytes := by
    intro k a hk
    have := st3.piece (i := k) (x := a.bytes) (by simp [hk])
    have e : ((l.map Arr.bytes).map List.length).take k = (l.take k).map fun a => a.bytes.length := by rw [← List.map_take, ← List.map_take, List.map_map]; rfl
    rw [e] at this
    exact this
  have loop : ∀ (n i : Nat) (last : Option (Nat × Nat)) (slots : Slots), i + n = l.length → last = (if i = 0 then none else l[i - 1]?.map fun a => (a.what, a.table)) →
      (∀ k a, k < i → l[k]? = some a → slots a.what a.table = (arrAt l k, a.count)) → (∀ w t, (∀ k a, k < i → l[k]? = some a → ¬(a.what = w ∧ a.table = t)) → slots w t = (0, 0)) →
      ∃ s, frontLoop (putFront l) n i last slots = ok s ∧ (∀ k a, l[k]? = some a → s a.what a.table = (arrAt l k, a.count)) ∧ ∀ w t, (∀ a ∈ l, ¬(a.what = w ∧ a.table = t)) → s w t = (0, 0) := by
    intro n
    induction n with
    | zero =>
      intro i last slots hi _ h1 h2
      refine ⟨slots, rfl, fun k a hk => h1 k a (by have := (List.getElem?_eq_some_iff.mp hk).1; omega) hk, fun w t hw => h2 w t fun k a _ hk => hw a (List.mem_of_getElem? hk)⟩
    | succ n ih =>
      intro i last slots hi hlast h1 h2
      have il : i < l.length := by omega
      have hq : l[i]? = some l[i] := List.getElem?_eq_getElem il
      generalize l[i] = a at hq
      have mem := List.mem_of_getElem? hq
      obtain ⟨w1, w2, w3⟩ := h.what a mem
      obtain ⟨each, he⟩ : ∃ each, ENTRIES[a.what]? = some each := ⟨_, List.getElem?_eq_getElem (by simpa [ENTRIES] using w1)⟩
      obtain ⟨g1, g2, -⟩ := h.long a mem each he
      have sa := (arrStands i a hq).fits
      have atLt : arrAt l i < 2 ^ 32 := by omega
      -- its row
      have row : Stands (putFront l) (4 + i * 12) (putArrRow a (arrAt l i)) := by
        obtain ⟨u, v, e1, e2⟩ := putArrRows_at (at_ := 4 + 12 * l.length) hq
        obtain ⟨u', v', e3, e4⟩ := st2
        exact ⟨u' ++ u, v ++ v', by rw [e3, e1]; simp only [List.append_assoc, arrAt], by simp only [List.length_append]; omega⟩
      have l12 : (putArrRow a (arrAt l i)).length = 12 := by simp [putArrRow]
      have gt := row.get
      rw [l12] at gt
      have b0 : byteAt (putArrRow a (arrAt l i)) 0 = ok a.what := by
        rw [byteAt_is (c := UInt8.ofNat a.what) (by simp [putArrRow]), ofNat_is, Nat.mod_eq_of_lt (by omega)]
      have b1 : byteAt (putArrRow a (arrAt l i)) 1 = ok a.table := by
        rw [byteAt_is (c := UInt8.ofNat a.table) (by simp [putArrRow]), ofNat_is, Nat.mod_eq_of_lt (by omega)]
      have b2 : wordOf 4 (putArrRow a (arrAt l i)) 1 = ok a.count := Stands.wordOf ⟨[UInt8.ofNat a.what, UInt8.ofNat a.table, 0, 0], bytes 4 (arrAt l i), by simp [putArrRow], rfl⟩ (by simpa using w3)
      have b3 : wordOf 4 (putArrRow a (arrAt l i)) 2 = ok (arrAt l i) := Stands.wordOf ⟨[UInt8.ofNat a.what, UInt8.ofNat a.table, 0, 0] ++ bytes 4 a.count, [], by simp [putArrRow], by simp⟩ (by simpa using atLt)
      rw [frontLoop, gt]
      simp only [ok_then]
      rw [b0]
      simp only [ok_then]
      rw [b1]
      simp only [ok_then]
      rw [b2]
      simp only [ok_then]
      rw [b3]
      simp only [ok_then]
      rw [he]
      simp only [of_some, ok_then]
      -- it begins at a multiple of 4
      have four : arrAt l i % 4 = 0 := by
        have key : ∀ k, k ≤ l.length → ((l.take k).map fun a => a.bytes.length).sum % 4 = 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            have hx : l[k]? = some l[k] := List.getElem?_eq_getElem (by omega)
            have m := h.what _ (List.mem_of_getElem? hx)
            have := (h.long _ (List.mem_of_getElem? hx) _ (List.getElem?_eq_getElem (l := ENTRIES) (i := l[k].what) (by simpa [ENTRIES] using m.1))).1
            have := ihk (by omega)
            rw [List.take_add_one, hx]
            simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        have := key i (by omega)
        unfold arrAt; omega
      -- it's behind the one before it
      have behind : isBehind last a.what a.table = true := by
        rw [hlast]
        split
        · rfl
        · next z =>
          have hp : l[i - 1]? = some l[i - 1] := List.getElem?_eq_getElem (by omega)
          have o := List.pairwise_iff_getElem.mp h.order (i - 1) i (by omega) il (by omega)
          have e : l[i] = a := by rw [List.getElem?_eq_getElem il] at hq; exact Option.some.inj hq
          rw [e] at o
          rw [hp]
          simpa [isBehind] using o
      rw [ite_eq_right (by rw [behind]; simp only [Bool.true_eq_false, or_false]; omega), ite_eq_left w2]
      refine ih (i + 1) _ _ (by omega) (by rw [ite_eq_right (by omega), Nat.add_sub_cancel, hq]; rfl) (fun k x hk hx => ?_) (fun w t hw => ?_)
      · by_cases c : k = i
        · subst c; rw [hq] at hx; cases hx; simp
        · have o := List.pairwise_iff_getElem.mp h.order k i (by omega) il (by omega)
          have e1 : l[i] = a := by rw [List.getElem?_eq_getElem il] at hq; exact Option.some.inj hq
          have e2 : l[k] = x := by rw [List.getElem?_eq_getElem (by omega : k < l.length)] at hx; exact Option.some.inj hx
          rw [e1, e2] at o
          rw [ite_eq_right (by omega)]
          exact h1 k x (by omega) hx
      · have := hw i a (by omega) hq
        rw [ite_eq_right (fun g => this ⟨g.1.symm, g.2.symm⟩)]
        exact h2 w t fun k x hk hx => hw k x (by omega) hx
  obtain ⟨s, e, k1, k2⟩ := loop l.length 0 none (fun _ _ => (0, 0)) (by omega) rfl (fun k a hk => by omega) (fun _ _ _ => rfl)
  have n4 := st1.get
  rw [length_bytes] at n4
  refine ⟨s, ?_, fun k a hk => ⟨k1 k a hk, arrStands k a hk⟩, k2⟩
  unfold frontNew
  rw [n4, map_ok, le_bytes_of_lt (by simp; omega)]
  exact e

/-- **An array is what was put there,** and one that there isn't is empty. -/
theorem array_is {l : List Arr} (h : Arrs l) {s : Slots} (hs : frontNew (putFront l) = ok s) {a : Arr} (ha : a ∈ l) (nine : a.what ≠ 9) : s.array (putFront l) a.what a.table = ok a.bytes := by
  obtain ⟨s', e, k1, -⟩ := frontNew_is h
  rw [hs] at e; cases e
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
  obtain ⟨g1, g2⟩ := k1 k a hk
  obtain ⟨w1, -, -⟩ := h.what a ha
  have he : ENTRIES[a.what]? = some ENTRIES[a.what] := List.getElem?_eq_getElem (by simpa [ENTRIES] using w1)
  have := (h.long a ha _ he).2.2 nine
  unfold Slots.array
  rw [idx_is he, g1]
  simp only [ok_then]
  rw [← this]
  exact g2.cut

theorem array_none {l : List Arr} (h : Arrs l) {s : Slots} (hs : frontNew (putFront l) = ok s) {what table : Nat} (hw : what < 11) (none_ : ∀ a ∈ l, ¬(a.what = what ∧ a.table = table)) : s.array (putFront l) what table = ok [] := by
  obtain ⟨s', e, -, k2⟩ := frontNew_is h
  rw [hs] at e; cases e
  have he : ENTRIES[what]? = some ENTRIES[what] := List.getElem?_eq_getElem (by simpa [ENTRIES] using hw)
  unfold Slots.array
  rw [idx_is he, k2 what table none_]
  simp only [ok_then, Nat.mul_zero]
  rw [cut_of (by simp)]; simp

/-! ## Rows of one length -/

def mapAll {α : Type} (f : Bytes → Out α) : List Bytes → Out (List α)
  | [] => ok []
  | x :: l => do
    let a ← f x
    let l ← mapAll f l
    ok (a :: l)

/-- `chunks_exact(n).map(f)`. -/
def rowsOf {α : Type} (n : Nat) (f : Bytes → Out α) (b : Bytes) : Out (List α) := mapAll f ((List.range (b.length / n)).map fun i => (b.drop (n * i)).take n)

theorem rowsOf_map {α β : Type} {n : Nat} {f : Bytes → Out α} {put : β → Bytes} {g : β → α} (hn : 0 < n) {l : List β} (len : ∀ a ∈ l, (put a).length = n) (h : ∀ a ∈ l, f (put a) = ok (g a)) : rowsOf n f ((l.map put).flatten) = ok (l.map g) := by
  have chunks : ∀ (l : List β), (∀ a ∈ l, (put a).length = n) → ((l.map put).flatten).length = n * l.length ∧ (List.range l.length).map (fun i => (((l.map put).flatten).drop (n * i)).take n) = l.map put := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hl
      obtain ⟨i1, i2⟩ := ih h2
      refine ⟨by simp only [List.map_cons, List.flatten_cons, List.length_append, i1, h1, List.length_cons, Nat.mul_add]; omega, ?_⟩
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.map_cons, List.flatten_cons]
      congr 1
      · rw [Nat.mul_zero, List.drop_zero, ← h1, List.take_left]
      · refine Eq.trans (List.map_congr_left fun i _ => ?_) i2
        simp only [Function.comp]
        rw [show n * (i + 1) = (put a).length + n * i by rw [h1, Nat.mul_add]; omega, ← List.drop_drop, List.drop_left]
  obtain ⟨c1, c2⟩ := chunks l len
  unfold rowsOf
  rw [c1, Nat.mul_div_cancel_left _ hn, c2]
  clear c1 c2 chunks len
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, mapAll, h1]
    simp only [ok_then]
    rw [ih h2]; rfl

theorem rowsOf_is {α : Type} {n : Nat} {f : Bytes → Out α} {put : α → Bytes} (hn : 0 < n) {l : List α} (len : ∀ a ∈ l, (put a).length = n) (h : ∀ a ∈ l, f (put a) = ok a) : rowsOf n f ((l.map put).flatten) = ok l := by
  have := rowsOf_map (g := id) hn len h
  rwa [List.map_id] at this

theorem mapAll_ok {α : Type} {f : Bytes → Out α} {P : α → Prop} (xs : List Bytes) (h : ∀ x ∈ xs, Calm (f x) ∧ ∀ a, f x = ok a → P a) : Calm (mapAll f xs) ∧ ∀ l, mapAll f xs = ok l → l.length = xs.length ∧ ∀ a ∈ l, P a := by
  induction xs with
  | nil => exact ⟨nofun, fun l e => by cases e; exact ⟨rfl, by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨⟨c1, k1⟩, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨c2, k2⟩ := ih h2
    rw [mapAll]
    refine ⟨calm_then c1 fun _ _ => calm_then c2 fun _ _ => calm_ok _, fun l e => ?_⟩
    obtain ⟨a, e1, e⟩ := then_ok.mp e
    obtain ⟨l', e2, e⟩ := then_ok.mp e
    cases e
    obtain ⟨g1, g2⟩ := k2 l' e2
    exact ⟨by simp [g1], fun y hy => by rcases List.mem_cons.mp hy with m | m; rw [m]; exact k1 a e1; exact g2 y m⟩

theorem rowsOf_ok {α : Type} {n : Nat} {f : Bytes → Out α} {P : α → Prop} (b : Bytes) (h : ∀ x : Bytes, x.length = n → Calm (f x) ∧ ∀ a, f x = ok a → P a) :
    Calm (rowsOf n f b) ∧ ∀ l, rowsOf n f b = ok l → l.length = b.length / n ∧ ∀ a ∈ l, P a := by
  have := mapAll_ok (f := f) (P := P) ((List.range (b.length / n)).map fun i => (b.drop (n * i)).take n) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi := List.mem_range.mp hi
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
    have := Nat.mul_div_le b.length n
    rw [Nat.succ_eq_add_one, Nat.mul_add] at *
    exact h _ (by simp; omega)
  rwa [List.length_map, List.length_range] at this

/-- `RunRow`: `run`. -/
def putRunRow (r : RunRow) : Bytes := bytes 4 r.row ++ bytes 4 r.piece ++ [UInt8.ofNat r.shift, UInt8.ofNat r.group, 0, 0]
def runRow (b : Bytes) : Out RunRow := do ok ⟨← wordOf 4 b 0, ← wordOf 4 b 1, ← byteAt b 8, ← byteAt b 9⟩

theorem runRow_is {r : RunRow} (h : r.row < 2 ^ 32 ∧ r.piece < 2 ^ 32 ∧ r.shift < 256 ∧ r.group < 256) : runRow (putRunRow r) = ok r := by
  have a : wordOf 4 (putRunRow r) 0 = ok r.row := Stands.wordOf ⟨[], bytes 4 r.piece ++ [UInt8.ofNat r.shift, UInt8.ofNat r.group, 0, 0], by simp [putRunRow], rfl⟩ (by simpa using h.1)
  have b : wordOf 4 (putRunRow r) 1 = ok r.piece := Stands.wordOf ⟨bytes 4 r.row, [UInt8.ofNat r.shift, UInt8.ofNat r.group, 0, 0], by simp [putRunRow], by simp⟩ (by simpa using h.2.1)
  have c : byteAt (putRunRow r) 8 = ok r.shift := by rw [byteAt_is (c := UInt8.ofNat r.shift) (by simp [putRunRow, bytes]), ofNat_is, Nat.mod_eq_of_lt h.2.2.1]
  have d : byteAt (putRunRow r) 9 = ok r.group := by rw [byteAt_is (c := UInt8.ofNat r.group) (by simp [putRunRow, bytes]), ofNat_is, Nat.mod_eq_of_lt h.2.2.2]
  unfold runRow
  rw [a, b, c, d]; rfl

/-- `PieceRow`: `piece`. -/
def putPieceRow (p : PieceRow) : Bytes := bytes 4 p.length ++ bytes 4 p.unpacked ++ p.sum
def pieceRow (b : Bytes) : Out PieceRow := do ok ⟨← wordOf 4 b 0, ← wordOf 4 b 1, ← cut b 8 16⟩

theorem pieceRow_is {p : PieceRow} (h : p.length < 2 ^ 32 ∧ p.unpacked < 2 ^ 32 ∧ p.sum.length = 16) : pieceRow (putPieceRow p) = ok p := by
  have a : wordOf 4 (putPieceRow p) 0 = ok p.length := Stands.wordOf ⟨[], bytes 4 p.unpacked ++ p.sum, by simp [putPieceRow], rfl⟩ (by simpa using h.1)
  have b : wordOf 4 (putPieceRow p) 1 = ok p.unpacked := Stands.wordOf ⟨bytes 4 p.length, p.sum, by simp [putPieceRow], by simp⟩ (by simpa using h.2.1)
  have c : cut (putPieceRow p) 8 16 = ok p.sum := by
    have : Stands (putPieceRow p) 8 p.sum := ⟨bytes 4 p.length ++ bytes 4 p.unpacked, [], by simp [putPieceRow], by simp⟩
    have := this.cut
    rwa [h.2.2] at this
  unfold pieceRow
  rw [a, b, c]; rfl

/-- `u32_at(.., 0)` of each four bytes: `Begins` and `Firsts`. -/
def wordRow (b : Bytes) : Out Nat := wordOf 4 b 0

theorem wordRow_is {v : Nat} (h : v < 2 ^ 32) : wordRow (bytes 4 v) = ok v := Stands.wordOf ⟨[], [], by simp, rfl⟩ (by simpa using h)

/-- `ShapeRow`. -/
def putShapeRow (s : Shape) : Bytes := [UInt8.ofNat s.kind, UInt8.ofNat s.tag] ++ bytes 2 s.refs ++ bytes 2 s.scalars ++ [UInt8.ofNat s.how, 0] ++ s.kinds.map UInt8.ofNat
def shapeRow (b : Bytes) : Out Shape := do
  ok ⟨← byteAt b 0, ← byteAt b 1, ← le <$> cut b 2 2, ← le <$> cut b 4 2, ← byteAt b 6, (← cut b 8 16).map UInt8.toNat⟩

theorem shapeRow_is {s : Shape} (h : s.kind < 256 ∧ s.tag < 256 ∧ s.refs < 2 ^ 16 ∧ s.scalars < 2 ^ 16 ∧ s.how < 256 ∧ s.kinds.length = 16 ∧ ∀ k ∈ s.kinds, k < 256) : shapeRow (putShapeRow s) = ok s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have a : byteAt (putShapeRow s) 0 = ok s.kind := by rw [byteAt_is (c := UInt8.ofNat s.kind) (by simp [putShapeRow]), ofNat_is, Nat.mod_eq_of_lt h1]
  have b : byteAt (putShapeRow s) 1 = ok s.tag := by rw [byteAt_is (c := UInt8.ofNat s.tag) (by simp [putShapeRow]), ofNat_is, Nat.mod_eq_of_lt h2]
  have c : le <$> cut (putShapeRow s) 2 2 = ok s.refs := by
    have : Stands (putShapeRow s) 2 (bytes 2 s.refs) := ⟨[UInt8.ofNat s.kind, UInt8.ofNat s.tag], bytes 2 s.scalars ++ [UInt8.ofNat s.how, 0] ++ s.kinds.map UInt8.ofNat, by simp [putShapeRow], rfl⟩
    have := this.cut
    rw [length_bytes] at this
    rw [this, map_ok, le_bytes_of_lt (by simpa using h3)]
  have d : le <$> cut (putShapeRow s) 4 2 = ok s.scalars := by
    have : Stands (putShapeRow s) 4 (bytes 2 s.scalars) := ⟨[UInt8.ofNat s.kind, UInt8.ofNat s.tag] ++ bytes 2 s.refs, [UInt8.ofNat s.how, 0] ++ s.kinds.map UInt8.ofNat, by simp [putShapeRow], by simp⟩
    have := this.cut
    rw [length_bytes] at this
    rw [this, map_ok, le_bytes_of_lt (by simpa using h4)]
  have e : byteAt (putShapeRow s) 6 = ok s.how := by rw [byteAt_is (c := UInt8.ofNat s.how) (by simp [putShapeRow, bytes]), ofNat_is, Nat.mod_eq_of_lt h5]
  have f : cut (putShapeRow s) 8 16 = ok (s.kinds.map UInt8.ofNat) := by
    have : Stands (putShapeRow s) 8 (s.kinds.map UInt8.ofNat) := ⟨[UInt8.ofNat s.kind, UInt8.ofNat s.tag] ++ bytes 2 s.refs ++ bytes 2 s.scalars ++ [UInt8.ofNat s.how, 0], [], by simp [putShapeRow], by simp⟩
    have := this.cut
    rwa [List.length_map, h6] at this
  unfold shapeRow
  rw [a, b, c, d, e, f]
  simp only [ok_then, List.map_map]
  congr 2
  conv => rhs; rw [← List.map_id s.kinds]
  exact List.map_congr_left fun k hk => by simp only [Function.comp, ofNat_is, id]; exact Nat.mod_eq_of_lt (h7 k hk)

/-- A pair of the array `ModulesByName`. -/
def putPair (x : Nat × Nat) : Bytes := bytes 4 x.1 ++ bytes 4 x.2
def pairRow (b : Bytes) : Out (Nat × Nat) := do ok (← wordOf 4 b 0, ← wordOf 4 b 1)

theorem pairRow_is {x : Nat × Nat} (h : x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32) : pairRow (putPair x) = ok x := by
  obtain ⟨h1, h2⟩ := h
  have st : Stands (putPair x) 0 (bytes 4 x.1 ++ bytes 4 x.2) := ⟨[], [], by simp [putPair], rfl⟩
  obtain ⟨st1, st2⟩ := st.split
  unfold pairRow
  rw [Stands.wordOf (n := 4) (k := 0) st1 (by simpa using h1), Stands.wordOf (n := 4) (k := 1) (by simpa using st2) (by simpa using h2)]
  rfl

end RowsOfAFile
