import RowsOfAFile.Memory

/-!
# A number of a row, as it's said there

`Said` of `write.rs`; `Numbers` of `rows.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## As it's written -/

/-- `Said`: a number of 16 bits, or a far one. -/
inductive Said where
  | here (v : Nat)
  | far (v : Nat)

namespace Said

/-- `Said::plain`. -/
def plain (v : Nat) : Said := if v < 2 ^ 16 then .here v else .far v
/-- `Said::before`. -/
def before (row part : Nat) : Said := if row - part - 1 < 2 ^ 16 then .here (row - part - 1) else .far part

/-- `Said::class`. -/
def class_ : Said → Nat
  | here v => if v = 0 then 0 else if v ≤ 0xFF then 1 else 2
  | far _ => 3

/-- `Said::put`, where the piece has the far numbers `all`. -/
def put (all : List Nat) : Said → Bytes
  | here v => if v = 0 then [] else if v ≤ 0xFF then bytes 1 v else bytes 2 v
  | far v => bytes (width all.length) (place all v)

/-- `Said::gather`. -/
def gather : Said → List Nat
  | here _ => []
  | far v => [v]

/-- What it says when it's one of 16 bits. -/
def Small : Said → Prop
  | here v => v < 2 ^ 16
  | far _ => True

theorem small_plain (v : Nat) : (plain v).Small := by
  unfold plain; split
  · assumption
  · trivial
theorem small_before (r p : Nat) : (before r p).Small := by
  unfold before; split
  · assumption
  · trivial

theorem class_lt (s : Said) : s.class_ < 4 := by
  cases s with
  | here v => simp only [class_]; split <;> (try split) <;> omega
  | far v => exact (by decide : 3 < 4)

end Said

/-- `[0, 1, 2, width][how]`: how many bytes a number has. -/
def long4 (width how : Nat) : Nat := [0, 1, 2, width].getD how 0

theorem Said.length_put (all : List Nat) (s : Said) : (s.put all).length = long4 (width all.length) s.class_ := by
  cases s with
  | here v =>
    simp only [put, class_, long4]
    split
    · rfl
    · split <;> simp
  | far v => simp [put, class_, long4]

/-! ## As it's read -/

/-- `LOWEST[n & 3]`. -/
def lowest (n : Nat) : Nat := [0, 0xFF, 0xFFFF, 0xFFFFFF].getD (n &&& 3) 0

/-- `Numbers::bytes`: the next `n` bytes of the word, and what's left of it. -/
def nextBytes (word n : Nat) : Nat × Nat := (word &&& lowest n, word >>> (8 * n))

theorem nextBytes_is {w n : Nat} (h : n ≤ 3) : nextBytes w n = (w % 256 ^ n, w / 256 ^ n) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have e : lowest n = 2 ^ (8 * n) - 1 := by rcases this with rfl | rfl | rfl | rfl <;> decide
  rw [nextBytes, e, and_low, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem nextBytes_of {w n : Nat} {x y : Bytes} (h : Begins w (x ++ y)) (n3 : n ≤ 3) (e : x.length = n) : (nextBytes w n).1 = le x ∧ Begins (nextBytes w n).2 y := by
  subst e
  rw [nextBytes_is n3]
  exact h.split

/-- `Numbers::<4>::far32`: the far numbers lie behind one word that says nothing. -/
def far32At (f : Bytes) (width w : Nat) : Option Nat × Nat :=
  let (k, w) := nextBytes w width
  (wordOf? 4 f (k + 1), w)

/-- `Numbers::<4>::next32`. -/
def next32 (f : Bytes) (width how w : Nat) : Option Nat × Nat :=
  if how = 3 then far32At f width w else
  let (v, w) := nextBytes w how
  (some (v % 2 ^ 32), w)

/-- `Numbers::<4>::before`. -/
def nextBefore (f : Bytes) (width how id w : Nat) : Option Nat × Nat :=
  let (v, w) := nextBytes w (long4 width (how &&& 3))
  let k := if how = 3 then v + 1 else 0
  ((wordOf? 4 f k).map fun far => if how = 3 then far else (id + 2 ^ 32 - (v % 2 ^ 32 + 1)) % 2 ^ 32, w)

/-- `f` has the far numbers `all`, each a word of 4 bytes, behind one more word. -/
structure HasFar (f : Bytes) (all : List Nat) : Prop where
  one : 4 ≤ f.length
  has : ∀ k v, all[k]? = some v → wordOf? 4 f (k + 1) = some v

theorem HasFar.of {f : Bytes} {all : List Nat} (h : Stands f 4 (words 4 all)) (b : ∀ x ∈ all, x < 2 ^ 32) : HasFar f all := by
  refine ⟨by have := h.fits; omega, fun k v hv => ?_⟩
  have := h.nth hv
  rw [show 4 + 4 * k = 4 * (k + 1) by omega] at this
  exact this.wordOf? (b v (List.mem_of_getElem? hv))

theorem place_lt {all : List Nat} {v : Nat} (h : v ∈ all) (l : all.length ≤ 2 ^ 24) : place all v < 256 ^ width all.length := by
  have := (place_is h).1
  have := (width_is all.length).2.2 l
  omega

/-- **A far number's place gives the number.** -/
theorem far32At_is {f : Bytes} {all : List Nat} {v w : Nat} {y : Bytes} (hf : HasFar f all) (h : v ∈ all) (l : all.length ≤ 2 ^ 24) (b : Begins w (bytes (width all.length) (place all v) ++ y)) :
    (far32At f (width all.length) w).1 = some v ∧ Begins (far32At f (width all.length) w).2 y := by
  obtain ⟨h1, h2⟩ := nextBytes_of b (width_is _).2.1 (length_bytes _ _)
  rw [le_bytes_of_lt (place_lt h l)] at h1
  refine ⟨?_, h2⟩
  simp only [far32At]
  rw [h1]
  exact hf.has _ _ (place_is h).2

/-- **A number that was said as it is is read as that.** -/
theorem next32_is {f : Bytes} {all : List Nat} {v w : Nat} {y : Bytes} (hf : HasFar f all) (h : ∀ x ∈ (Said.plain v).gather, x ∈ all) (l : all.length ≤ 2 ^ 24) (b : Begins w ((Said.plain v).put all ++ y)) :
    (next32 f (width all.length) (Said.plain v).class_ w).1 = some v ∧ Begins (next32 f (width all.length) (Said.plain v).class_ w).2 y := by
  unfold Said.plain at h b ⊢
  split at h
  · next lt =>
    rw [ite_eq_left lt] at b ⊢
    simp only [Said.put, Said.class_] at b ⊢
    unfold next32
    by_cases h0 : v = 0
    · subst h0
      simp only [↓reduceIte] at b ⊢
      obtain ⟨h1, h2⟩ := nextBytes_of (n := 0) b (by decide) rfl
      exact ⟨by simp [h1, le], by simpa using h2⟩
    · rw [ite_eq_right h0] at b ⊢
      by_cases h1 : v ≤ 0xFF
      · rw [ite_eq_left h1] at b ⊢
        obtain ⟨h2, h3⟩ := nextBytes_of b (by decide) (length_bytes 1 v)
        rw [le_bytes_of_lt (by omega)] at h2
        rw [ite_eq_right (by decide)]
        exact ⟨by dsimp only; rw [h2, Nat.mod_eq_of_lt (by omega)], h3⟩
      · rw [ite_eq_right h1] at b ⊢
        obtain ⟨h2, h3⟩ := nextBytes_of b (by decide) (length_bytes 2 v)
        rw [le_bytes_of_lt (by omega)] at h2
        rw [ite_eq_right (by decide)]
        exact ⟨by dsimp only; rw [h2, Nat.mod_eq_of_lt (by omega)], h3⟩
  · next ge =>
    rw [ite_eq_right ge] at b ⊢
    exact far32At_is hf (h v (by simp [Said.gather])) l b

/-- **And a part that was said as how far it's before the row, or as a far number, is that part.** -/
theorem nextBefore_is {f : Bytes} {all : List Nat} {r p w : Nat} {y : Bytes} (hf : HasFar f all) (hp : p < r) (hr : r < 2 ^ 32) (h : ∀ x ∈ (Said.before r p).gather, x ∈ all) (l : all.length ≤ 2 ^ 24)
    (b : Begins w ((Said.before r p).put all ++ y)) :
    (nextBefore f (width all.length) (Said.before r p).class_ r w).1 = some p ∧ Begins (nextBefore f (width all.length) (Said.before r p).class_ r w).2 y := by
  have zero : ∃ x, wordOf? 4 f 0 = some x := ⟨_, by rw [wordOf?, ite_eq_left (by have := hf.one; omega)]⟩
  obtain ⟨x0, hx0⟩ := zero
  unfold Said.before at h b ⊢
  split at h
  · next lt =>
    rw [ite_eq_left lt] at b ⊢
    have key : ∀ n (x : Bytes), n ≤ 2 → x.length = n → le x = r - p - 1 → Begins w (x ++ y) → (nextBefore f (width all.length) n r w).1 = some p ∧ Begins (nextBefore f (width all.length) n r w).2 y := by
      intro n x n2 e1 e2 b
      have h4 : long4 (width all.length) (n &&& 3) = n := by
        have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      unfold nextBefore
      rw [h4]
      obtain ⟨h2, h3⟩ := nextBytes_of b (by omega) e1
      refine ⟨?_, h3⟩
      dsimp only
      rw [h2, e2, ite_eq_right (by omega), hx0]
      simp only [Option.map_some, Option.some.injEq]
      rw [ite_eq_right (by omega)]
      omega
    simp only [Said.put, Said.class_] at b ⊢
    by_cases h0 : r - p - 1 = 0
    · rw [ite_eq_left h0] at b ⊢
      exact key 0 [] (by decide) rfl h0.symm b
    · rw [ite_eq_right h0] at b ⊢
      by_cases h1 : r - p - 1 ≤ 0xFF
      · rw [ite_eq_left h1] at b ⊢
        exact key 1 _ (by decide) (by simp) (le_bytes_of_lt (by omega)) b
      · rw [ite_eq_right h1] at b ⊢
        exact key 2 _ (by decide) (by simp) (le_bytes_of_lt (by omega)) b
  · next ge =>
    rw [ite_eq_right ge] at b ⊢
    have m := h p (by simp [Said.gather])
    have h4 : long4 (width all.length) (3 &&& 3) = width all.length := rfl
    simp only [Said.class_, Said.put, nextBefore] at b ⊢
    rw [h4]
    obtain ⟨h2, h3⟩ := nextBytes_of b (width_is _).2.1 (length_bytes _ _)
    rw [le_bytes_of_lt (place_lt m l)] at h2
    refine ⟨?_, h3⟩
    simp only [↓reduceIte, h2, hf.has _ _ (place_is m).2, Option.map_some]

end RowsOfAFile
