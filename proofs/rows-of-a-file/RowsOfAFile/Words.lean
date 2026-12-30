import RowsOfAFile.Memory

/-!
# Words of 4 bytes, as `set32` writes them and `u32_at` reads them

What's worked out of all pieces but those of expressions is asked for by whole words alone: so here a stretch of memory is so many words of 32 bits.
-/

namespace RowsOfAFile

open Out

structure Words where
  len : Nat
  at_ : Nat → Nat

namespace Words

/-- `set32(to, i, v)`, `v` cut to 32 bits. -/
def set (w : Words) (i v : Nat) : Out Words := if i < w.len then ok { w with at_ := fun j => if j = i then v % 2 ^ 32 else w.at_ j } else panics
/-- `u32_at(w, i)`. -/
def get (w : Words) (i : Nat) : Out Nat := if i < w.len then ok (w.at_ i) else panics
/-- Several, one behind the other. -/
def setAll : Words → Nat → List Nat → Out Words
  | w, _, [] => ok w
  | w, i, v :: l => do
    let w ← w.set i v
    w.setAll (i + 1) l

/-- `w` has the words `l` from the `i`-th on. -/
def Has (w : Words) (i : Nat) (l : List Nat) : Prop := i + l.length ≤ w.len ∧ ∀ j v, l[j]? = some v → w.at_ (i + j) = v

/-- Outside of `n` words from the `i`-th on `v` is as `w`. -/
def Same (w v : Words) (i n : Nat) : Prop := v.len = w.len ∧ ∀ j, j < i ∨ i + n ≤ j → v.at_ j = w.at_ j

theorem set_is {w : Words} {i : Nat} (v : Nat) (h : i < w.len) : ∃ w', w.set i v = ok w' ∧ w'.at_ i = v % 2 ^ 32 ∧ Same w w' i 1 := by
  refine ⟨{ w with at_ := fun j => if j = i then v % 2 ^ 32 else w.at_ j }, by rw [set, ite_eq_left h], ite_eq_left rfl, rfl, fun j hj => ?_⟩
  exact ite_eq_right (by omega)

/-- Whatever is written, its lowest 32 bits are there. -/
theorem setAll_cut {w : Words} {i : Nat} {l : List Nat} (h : i + l.length ≤ w.len) : ∃ w', w.setAll i l = ok w' ∧ Has w' i (l.map (· % 2 ^ 32)) ∧ Same w w' i l.length := by
  induction l generalizing w i with
  | nil => exact ⟨w, rfl, ⟨h, by simp⟩, rfl, fun _ _ => rfl⟩
  | cons v l ih =>
    simp only [List.length_cons] at h
    obtain ⟨w1, e1, a1, l1, o1⟩ := set_is (w := w) (i := i) v (by omega)
    obtain ⟨w2, e2, ⟨l2, a2⟩, l3, o2⟩ := ih (w := w1) (i := i + 1) (by omega)
    refine ⟨w2, by rw [setAll, e1]; exact e2, ⟨by simp only [List.map_cons, List.length_cons, List.length_map] at *; omega, fun j x hj => ?_⟩, by omega, fun j hj => ?_⟩
    · cases j with
      | zero => simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; rw [Nat.add_zero, o2 i (.inl (by omega)), a1]
      | succ j =>
        have := a2 j x (by simpa using hj)
        rwa [show i + (j + 1) = i + 1 + j by omega]
    · simp only [List.length_cons] at hj
      rw [o2 j (by omega), o1 j (by omega)]

theorem setAll_is {w : Words} {i : Nat} {l : List Nat} (h : i + l.length ≤ w.len) (b : ∀ v ∈ l, v < 2 ^ 32) : ∃ w', w.setAll i l = ok w' ∧ Has w' i l ∧ Same w w' i l.length := by
  obtain ⟨w', h1, h2, h3⟩ := setAll_cut h
  have : l.map (· % 2 ^ 32) = l := by
    conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left fun v hv => Nat.mod_eq_of_lt (b v hv)
  rw [this] at h2
  exact ⟨w', h1, h2, h3⟩

theorem Has.get {w : Words} {i j v : Nat} {l : List Nat} (h : w.Has i l) (hj : l[j]? = some v) : w.get (i + j) = ok v := by
  have : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [Words.get, ite_eq_left (by have := h.1; omega), h.2 j v hj]

theorem Has.same {w v : Words} {i k n : Nat} {l : List Nat} (h : w.Has i l) (s : Same w v k n) (d : i + l.length ≤ k ∨ k + n ≤ i) : v.Has i l := by
  refine ⟨by rw [s.1]; exact h.1, fun j x hj => ?_⟩
  have : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [s.2 _ (by omega), h.2 j x hj]

theorem Has.append {w : Words} {i : Nat} {a b : List Nat} (h : w.Has i a) (g : w.Has (i + a.length) b) : w.Has i (a ++ b) := by
  refine ⟨by have := g.1; simp only [List.length_append]; omega, fun j v hj => ?_⟩
  by_cases c : j < a.length
  · rw [List.getElem?_append_left c] at hj; exact h.2 j v hj
  · rw [List.getElem?_append_right (by omega)] at hj
    have := g.2 _ v hj
    rwa [show i + a.length + (j - a.length) = i + j by omega] at this

/-- Only the first `n` of them are kept. -/
def cut (w : Words) (n : Nat) : Words := { w with len := min n w.len }

theorem Has.cut {w : Words} {i n : Nat} {l : List Nat} (h : w.Has i l) (hn : i + l.length ≤ n) : (w.cut n).Has i l := ⟨by have := h.1; simp only [Words.cut]; omega, h.2⟩

theorem Same.trans {u v w : Words} {i n : Nat} (h : Same u v i n) (g : Same v w i n) : Same u w i n := ⟨by rw [g.1, h.1], fun j hj => by rw [g.2 j hj, h.2 j hj]⟩
theorem Same.wider {u v : Words} {i n k m : Nat} (h : Same u v i n) (l : k ≤ i) (r : i + n ≤ k + m) : Same u v k m := ⟨h.1, fun j hj => h.2 j (by omega)⟩

end Words

/-- A number of 64 bits as two words. -/
def two (v : Nat) : List Nat := [v % 2 ^ 32, v / 2 ^ 32]

end RowsOfAFile
