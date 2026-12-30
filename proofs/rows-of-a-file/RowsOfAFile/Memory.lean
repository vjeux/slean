import RowsOfAFile.Far

/-!
# The words that are worked out of a piece

They lie in a stretch of bytes, `to` as they're written and `worked` as they're read: words of 2, 4 or 8 bytes, each at a multiple of its length from somewhere.
-/

namespace RowsOfAFile

open Out

theorem stands_iff {b : Bytes} {p : Nat} {x : Bytes} : Stands b p x ↔ p + x.length ≤ b.length ∧ ∀ i, i < x.length → b[p + i]? = x[i]? := by
  constructor
  · intro h
    refine ⟨h.fits, fun i hi => ?_⟩
    obtain ⟨u, v, rfl, rfl⟩ := h
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  · rintro ⟨h1, h2⟩
    have e : (b.drop p).take x.length = x := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < x.length
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, h2 i hi]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    exact ⟨b.take p, (b.drop p).drop x.length, by conv => { rhs; rw [List.append_assoc]; rhs; lhs; rw [← e] }; rw [List.take_append_drop, List.take_append_drop], by simp; omega⟩

/-- `to[p..p + x.len()].copy_from_slice(x)`. -/
def set (to : Bytes) (p : Nat) (x : Bytes) : Out Bytes := if p + x.length ≤ to.length then ok (to.take p ++ x ++ to.drop (p + x.length)) else panics

/-- What's written stands there, and what was elsewhere still does. -/
theorem set_is {to x : Bytes} {p : Nat} (h : p + x.length ≤ to.length) : ∃ to', set to p x = ok to' ∧ to'.length = to.length ∧ Stands to' p x ∧
    ∀ q y, (q + y.length ≤ p ∨ p + x.length ≤ q) → Stands to q y → Stands to' q y := by
  refine ⟨_, by rw [set, ite_eq_left h], by simp; omega, ⟨_, _, rfl, by simp; omega⟩, fun q y d st => ?_⟩
  obtain ⟨h1, h2⟩ := stands_iff.mp st
  refine stands_iff.mpr ⟨by simp; omega, fun i hi => ?_⟩
  rw [← h2 i hi, List.append_assoc]
  rcases d with d | d
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp only [List.length_take]; omega

/-- Words of `n` bytes each, one behind the other from byte `p` on. -/
def setAll (n : Nat) (to : Bytes) (p : Nat) : List Nat → Out Bytes
  | [] => ok to
  | v :: l => do
    let to ← set to p (bytes n v)
    setAll n to (p + n) l

/-- The bytes of such words. -/
def words (n : Nat) (l : List Nat) : Bytes := (l.map (bytes n)).flatten

@[simp] theorem words_nil (n : Nat) : words n [] = [] := rfl
@[simp] theorem words_cons (n v : Nat) (l : List Nat) : words n (v :: l) = bytes n v ++ words n l := rfl
theorem words_append (n : Nat) (a b : List Nat) : words n (a ++ b) = words n a ++ words n b := by simp [words]
@[simp] theorem length_words (n : Nat) (l : List Nat) : (words n l).length = n * l.length := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih, Nat.mul_add, Nat.add_comm]

theorem setAll_is {n : Nat} {l : List Nat} {to : Bytes} {p : Nat} (h : p + n * l.length ≤ to.length) : ∃ to', setAll n to p l = ok to' ∧ to'.length = to.length ∧ Stands to' p (words n l) ∧
    ∀ q y, (q + y.length ≤ p ∨ p + n * l.length ≤ q) → Stands to q y → Stands to' q y := by
  induction l generalizing to p with
  | nil => exact ⟨to, rfl, rfl, .empty (by simpa using h), fun _ _ _ st => st⟩
  | cons v l ih =>
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h ⊢
    obtain ⟨t1, e1, l1, s1, o1⟩ := set_is (to := to) (p := p) (x := bytes n v) (by simp; omega)
    obtain ⟨t2, e2, l2, s2, o2⟩ := ih (to := t1) (p := p + n) (by omega)
    refine ⟨t2, by rw [setAll, e1]; exact e2, by omega, ?_, fun q y d st => ?_⟩
    · obtain ⟨a1, a2⟩ := stands_iff.mp (o2 p (bytes n v) (.inl (by simp)) s1)
      obtain ⟨b1, b2⟩ := stands_iff.mp s2
      refine stands_iff.mpr ⟨by simp only [words_cons, List.length_append, length_words, length_bytes] at *; omega, fun i hi => ?_⟩
      simp only [words_cons]
      simp only [length_bytes, length_words] at *
      by_cases c : i < n
      · rw [List.getElem?_append_left (by simpa using c), a2 i c]
      · rw [List.getElem?_append_right (by simp; omega), length_bytes, ← b2 (i - n) (by simp only [List.length_cons, Nat.mul_add] at hi; omega)]
        congr 1; omega
    · simp only [length_bytes] at o1
      exact o2 q y (by omega) (o1 q y (by omega) st)

theorem setAll_calm {n : Nat} {l : List Nat} {to : Bytes} {p : Nat} (h : p + n * l.length ≤ to.length) : Calm (setAll n to p l) := by
  obtain ⟨t, e, -⟩ := setAll_is h
  rw [e]; nofun

/-- `u32_at(w, k)`, `u64_at(w, k)`: the `k`-th word of `n` bytes. -/
def wordOf (n : Nat) (w : Bytes) (k : Nat) : Out Nat := le <$> cut w (n * k) n
/-- The same where there may be none: `w.get(n * k..n * k + n)`. -/
def wordOf? (n : Nat) (w : Bytes) (k : Nat) : Option Nat := if n * k + n ≤ w.length then some (le ((w.drop (n * k)).take n)) else none

theorem Stands.nth {w : Bytes} {n p i v : Nat} {l : List Nat} (h : Stands w p (words n l)) (hv : l[i]? = some v) : Stands w (p + n * i) (bytes n v) := by
  induction l generalizing p i with
  | nil => simp at hv
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h.split
    cases i with
    | zero => simp at hv; subst hv; simpa using h1
    | succ i =>
      have := ih h2 (by simpa using hv)
      rw [length_bytes] at this
      rwa [show p + n * (i + 1) = p + n + n * i by rw [Nat.mul_add]; omega]

theorem Stands.wordOf {w : Bytes} {n k v : Nat} (h : Stands w (n * k) (bytes n v)) (l : v < 256 ^ n) : wordOf n w k = ok v := by
  have := h.cut
  rw [length_bytes] at this
  rw [RowsOfAFile.wordOf, this, map_ok, le_bytes_of_lt l]

theorem Stands.wordOf? {w : Bytes} {n k v : Nat} (h : Stands w (n * k) (bytes n v)) (l : v < 256 ^ n) : wordOf? n w k = some v := by
  have f := h.fits
  have d := h.drop
  rw [length_bytes] at f d
  rw [RowsOfAFile.wordOf?, ite_eq_left f, d, le_bytes_of_lt l]

theorem wordOf_calm {w : Bytes} {n k : Nat} (h : n * k + n ≤ w.length) : Calm (wordOf n w k) := by rw [wordOf, cut_of h]; nofun

/-- What stands in the first bytes stands there still when only those are kept. -/
theorem Stands.take {w x : Bytes} {p n : Nat} (h : Stands w p x) (l : p + x.length ≤ n) : Stands (w.take n) p x := by
  obtain ⟨h1, h2⟩ := stands_iff.mp h
  refine stands_iff.mpr ⟨by simp; omega, fun i hi => ?_⟩
  rw [List.getElem?_take_of_lt (by omega), h2 i hi]

/-- And behind the first `q` bytes, where they're cut off. -/
theorem Stands.behind {w x : Bytes} {p q : Nat} (h : Stands w p x) (l : q ≤ p) : Stands (w.drop q) (p - q) x := by
  obtain ⟨h1, h2⟩ := stands_iff.mp h
  refine stands_iff.mpr ⟨by simp; omega, fun i hi => ?_⟩
  rw [List.getElem?_drop, ← h2 i hi]
  congr 1; omega

end RowsOfAFile
