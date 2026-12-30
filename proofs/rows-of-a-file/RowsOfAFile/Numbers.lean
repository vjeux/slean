import RowsOfAFile.Bytes

/-!
# The numbers of a piece, one after the other

`put_number`, `number`, `folded` and `unfolded` of `layout.rs`; `Read` of `rows.rs`, but for the far numbers.
-/

namespace RowsOfAFile

open Out

/-! ## As they're written, and as they're read byte by byte -/

/-- `put_number`. -/
def putNumber (v : Nat) : Bytes :=
  if v < 128 then [UInt8.ofNat v] else UInt8.ofNat (v % 256 ||| 0x80) :: putNumber (v / 128)
termination_by v

/-- The loop of `number`, with `n` turns left. -/
def numberFrom (b : Bytes) : (n shift v p : Nat) → Out (Nat × Nat)
  | 0, _, _, _ => no
  | n + 1, shift, v, p => do
    let byte ← of b[p]?
    if shift = 63 ∧ byte.toNat > 1 then no else
    let v := v ||| (byte.toNat &&& 0x7F) <<< shift
    if byte.toNat < 0x80 then ok (v, p + 1) else numberFrom b n (shift + 7) v (p + 1)

/-- `number`: the number, and where it ends. (`shift` goes from 0 to 63 by sevens.) -/
def number (b : Bytes) (p : Nat) : Out (Nat × Nat) := numberFrom b 10 0 0 p

/-- What such bytes say: seven bits each, the lowest first. -/
def val : Bytes → Nat
  | [] => 0
  | x :: b => x.toNat % 128 + 128 * val b

/-- Each has its top bit but the last one. -/
def Grouped : Bytes → Prop
  | [] => False
  | [x] => x.toNat < 128
  | x :: y :: b => 128 ≤ x.toNat ∧ Grouped (y :: b)

theorem val_zeros (n : Nat) : val (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

theorem le_zeros (n : Nat) : le (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, le, ih]

theorem val_append_zeros (x : Bytes) (n : Nat) : val (x ++ List.replicate n 0) = val x := by
  induction x with
  | nil => simpa [val] using val_zeros n
  | cons a x ih => simp [val, ih]

theorem le_append_zeros (x : Bytes) (n : Nat) : le (x ++ List.replicate n 0) = le x := by
  induction x with
  | nil => simpa [le] using le_zeros n
  | cons a x ih => simp [le, ih]

theorem or_shift {v l s : Nat} (h : v < 2 ^ s) : v ||| l <<< s = v + l * 2 ^ s := by
  rw [Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm l, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem byte_and (c : UInt8) : c.toNat &&& 0x7F = c.toNat % 128 := Nat.and_two_pow_sub_one_eq_mod _ 7

theorem val_lt (x : Bytes) : val x < 128 ^ x.length := by
  induction x with
  | nil => decide
  | cons a x ih => simp only [val, List.length_cons, Nat.pow_succ]; omega

/-- Bytes that say a number are read as that, wherever they stand. -/
theorem numberFrom_is {b x : Bytes} {p n s v : Nat} (h : Stands b p x) (g : Grouped x) (l : x.length ≤ n) (hs : s + 7 * n = 70) (hv : v < 2 ^ s) (top : v + val x * 2 ^ s < 2 ^ 64) :
    numberFrom b n s v p = ok (v + val x * 2 ^ s, p + x.length) := by
  induction x generalizing p n s v with
  | nil => exact g.elim
  | cons c x ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      have first : b[p]? = some c := by obtain ⟨u, w, rfl, rfl⟩ := h; simp
      have hc := c.toNat_lt
      rw [numberFrom, first]
      simp only [of_some, ok_then]
      have pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have small : ¬ (s = 63 ∧ c.toNat > 1) := by
        rintro ⟨rfl, h1⟩
        have n0 : n = 0 := by omega
        subst n0
        have : x = [] := by cases x with | nil => rfl | cons => simp at l
        subst this
        simp only [Grouped] at g
        simp only [val] at top
        omega
      rw [ite_eq_right small, byte_and, or_shift hv]
      simp only [val] at top ⊢
      have e : (c.toNat % 128 + 128 * val x) * 2 ^ s = c.toNat % 128 * 2 ^ s + val x * 2 ^ (s + 7) := by
        rw [Nat.pow_add, Nat.add_mul, Nat.mul_comm 128 (val x), Nat.mul_assoc, Nat.mul_comm (2 ^ s) (2 ^ 7)]
      rw [e] at top ⊢
      cases x with
      | nil =>
        have lt : c.toNat < 0x80 := g
        rw [ite_eq_left lt]
        simp [val]
      | cons d x =>
        have ge : ¬ c.toNat < 0x80 := by have := g.1; omega
        rw [ite_eq_right ge]
        have st : Stands b (p + 1) (d :: x) := (Stands.split (x := [c]) (y := d :: x) h).2
        have hv' : v + c.toNat % 128 * 2 ^ s < 2 ^ (s + 7) := by
          have : c.toNat % 128 * 2 ^ s ≤ 127 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.pow_add]; omega
        rw [ih st g.2 (by simpa using l) (by omega) hv' (by omega)]
        simp only [List.length_cons]
        congr 2 <;> omega

theorem number_is {b x : Bytes} {p : Nat} (h : Stands b p x) (g : Grouped x) (l : x.length ≤ 10) (top : val x < 2 ^ 64) : number b p = ok (val x, p + x.length) := by
  have := numberFrom_is (n := 10) (s := 0) (v := 0) h g l rfl (by decide) (by simpa using top)
  simpa [number] using this

/-! ## Eight bytes at once -/

theorem and_split {k a m x y : Nat} (ha : a < 2 ^ k) (hm : m < 2 ^ k) : (a + 2 ^ k * x) &&& (m + 2 ^ k * y) = (a &&& m) + 2 ^ k * (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ham : a &&& m < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm m, Nat.add_comm (a &&& m), Nat.testBit_two_pow_mul_add x ha, Nat.testBit_two_pow_mul_add y hm, Nat.testBit_two_pow_mul_add _ ham]
  split <;> simp [Nat.testBit_and]

theorem or_split {k a m x y : Nat} (ha : a < 2 ^ k) (hm : m < 2 ^ k) : (a + 2 ^ k * x) ||| (m + 2 ^ k * y) = (a ||| m) + 2 ^ k * (x ||| y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ham : a ||| m < 2 ^ k := Nat.or_lt_two_pow ha hm
  rw [Nat.testBit_or, Nat.add_comm a, Nat.add_comm m, Nat.add_comm (a ||| m), Nat.testBit_two_pow_mul_add x ha, Nat.testBit_two_pow_mul_add y hm, Nat.testBit_two_pow_mul_add _ ham]
  split <;> simp [Nat.testBit_or]

/-- Those of two words that lie side by side: `|` is `+`. -/
theorem or_beside {k a x : Nat} (ha : a < 2 ^ k) : a ||| 2 ^ k * x = a + 2 ^ k * x := by
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

theorem and_low (a k : Nat) : a &&& (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod _ _

/-- The last three lines of `Read::number`: of eight bytes the lower seven bits each, close together. -/
def squeeze (v : Nat) : Nat :=
  let v := v &&& 0x007F007F007F007F ||| v >>> 1 &&& 0x3F803F803F803F80
  let v := v &&& 0x00003FFF00003FFF ||| v >>> 2 &&& 0x0FFFC0000FFFC000
  v &&& 0x0FFFFFFF ||| v >>> 4 &&& 0x00FFFFFFF0000000

theorem shift_and (v m k : Nat) (h : m = (m <<< k) >>> k) : v >>> k &&& m = (v &&& m <<< k) >>> k := by
  rw [Nat.shiftRight_and_distrib, ← h]

theorem squeeze_is (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) :
    squeeze (a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * (a3 + 2 ^ 8 * (a4 + 2 ^ 8 * (a5 + 2 ^ 8 * (a6 + 2 ^ 8 * a7))))))) =
      a0 % 128 + 128 * (a1 % 128 + 128 * (a2 % 128 + 128 * (a3 % 128 + 128 * (a4 % 128 + 128 * (a5 % 128 + 128 * (a6 % 128 + 128 * (a7 % 128))))))) := by
  have low : ∀ a, a &&& 127 = a % 128 := fun a => and_low a 7
  have m0 := Nat.mod_lt a0 (y := 128) (by decide); have m1 := Nat.mod_lt a1 (y := 128) (by decide)
  have m2 := Nat.mod_lt a2 (y := 128) (by decide); have m3 := Nat.mod_lt a3 (y := 128) (by decide)
  have m4 := Nat.mod_lt a4 (y := 128) (by decide); have m5 := Nat.mod_lt a5 (y := 128) (by decide)
  have m6 := Nat.mod_lt a6 (y := 128) (by decide); have m7 := Nat.mod_lt a7 (y := 128) (by decide)
  unfold squeeze
  dsimp only
  -- the first step: pairs of seven bits
  rw [shift_and _ 0x3F803F803F803F80 1 (by decide)]
  rw [show (0x3F803F803F803F80 : Nat) <<< 1 = 0 + 2 ^ 8 * (127 + 2 ^ 8 * (0 + 2 ^ 8 * (127 + 2 ^ 8 * (0 + 2 ^ 8 * (127 + 2 ^ 8 * (0 + 2 ^ 8 * 127)))))) by decide]
  rw [show (0x007F007F007F007F : Nat) = 127 + 2 ^ 8 * (0 + 2 ^ 8 * (127 + 2 ^ 8 * (0 + 2 ^ 8 * (127 + 2 ^ 8 * (0 + 2 ^ 8 * (127 + 2 ^ 8 * 0)))))) by decide]
  rw [and_split h0 (by decide), and_split h1 (by decide), and_split h2 (by decide), and_split h3 (by decide), and_split h4 (by decide), and_split h5 (by decide), and_split h6 (by decide)]
  rw [and_split h0 (by decide), and_split h1 (by decide), and_split h2 (by decide), and_split h3 (by decide), and_split h4 (by decide), and_split h5 (by decide), and_split h6 (by decide)]
  simp only [low, Nat.and_zero]
  generalize a0 % 128 = l0 at *; generalize a1 % 128 = l1 at *; generalize a2 % 128 = l2 at *; generalize a3 % 128 = l3 at *
  generalize a4 % 128 = l4 at *; generalize a5 % 128 = l5 at *; generalize a6 % 128 = l6 at *; generalize a7 % 128 = l7 at *
  have s1 : (l0 + 2 ^ 8 * (0 + 2 ^ 8 * (l2 + 2 ^ 8 * (0 + 2 ^ 8 * (l4 + 2 ^ 8 * (0 + 2 ^ 8 * (l6 + 2 ^ 8 * 0))))))) ||| (0 + 2 ^ 8 * (l1 + 2 ^ 8 * (0 + 2 ^ 8 * (l3 + 2 ^ 8 * (0 + 2 ^ 8 * (l5 + 2 ^ 8 * (0 + 2 ^ 8 * l7))))))) >>> 1 =
      (l0 + 2 ^ 7 * l1) + 2 ^ 16 * ((l2 + 2 ^ 7 * l3) + 2 ^ 16 * ((l4 + 2 ^ 7 * l5) + 2 ^ 16 * (l6 + 2 ^ 7 * l7))) := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [show (0 + 2 ^ 8 * (l1 + 2 ^ 8 * (0 + 2 ^ 8 * (l3 + 2 ^ 8 * (0 + 2 ^ 8 * (l5 + 2 ^ 8 * (0 + 2 ^ 8 * l7))))))) / 2 ^ 1 = 2 ^ 7 * l1 + 2 ^ 16 * (2 ^ 7 * l3 + 2 ^ 16 * (2 ^ 7 * l5 + 2 ^ 16 * (2 ^ 7 * l7))) by omega]
    rw [show l0 + 2 ^ 8 * (0 + 2 ^ 8 * (l2 + 2 ^ 8 * (0 + 2 ^ 8 * (l4 + 2 ^ 8 * (0 + 2 ^ 8 * (l6 + 2 ^ 8 * 0)))))) = l0 + 2 ^ 16 * (l2 + 2 ^ 16 * (l4 + 2 ^ 16 * l6)) by omega]
    rw [or_split (by omega) (by omega), or_split (by omega) (by omega), or_split (by omega) (by omega)]
    rw [or_beside (by omega), or_beside (by omega), or_beside (by omega), or_beside (by omega)]
  rw [s1]
  -- the second: pairs of fourteen
  have hp0 : l0 + 2 ^ 7 * l1 < 2 ^ 14 := by omega
  have hp1 : l2 + 2 ^ 7 * l3 < 2 ^ 14 := by omega
  have hp2 : l4 + 2 ^ 7 * l5 < 2 ^ 14 := by omega
  have hp3 : l6 + 2 ^ 7 * l7 < 2 ^ 14 := by omega
  rw [show l0 + 128 * (l1 + 128 * (l2 + 128 * (l3 + 128 * (l4 + 128 * (l5 + 128 * (l6 + 128 * l7)))))) =
    (l0 + 2 ^ 7 * l1) + 2 ^ 14 * (l2 + 2 ^ 7 * l3) + 2 ^ 28 * ((l4 + 2 ^ 7 * l5) + 2 ^ 14 * (l6 + 2 ^ 7 * l7)) by omega]
  generalize l0 + 2 ^ 7 * l1 = p0 at *; generalize l2 + 2 ^ 7 * l3 = p1 at *; generalize l4 + 2 ^ 7 * l5 = p2 at *; generalize l6 + 2 ^ 7 * l7 = p3 at *
  rw [shift_and _ 0x0FFFC0000FFFC000 2 (by decide)]
  rw [show (0x0FFFC0000FFFC000 : Nat) <<< 2 = 0 + 2 ^ 16 * ((2 ^ 14 - 1) + 2 ^ 16 * (0 + 2 ^ 16 * (2 ^ 14 - 1))) by decide]
  rw [show (0x00003FFF00003FFF : Nat) = (2 ^ 14 - 1) + 2 ^ 16 * (0 + 2 ^ 16 * ((2 ^ 14 - 1) + 2 ^ 16 * 0)) by decide]
  rw [and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide)]
  rw [and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide)]
  simp only [and_low, Nat.and_zero]
  rw [Nat.mod_eq_of_lt hp0, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hp3]
  rw [Nat.shiftRight_eq_div_pow, show (0 + 2 ^ 16 * (p1 + 2 ^ 16 * (0 + 2 ^ 16 * p3))) / 2 ^ 2 = 2 ^ 14 * p1 + 2 ^ 32 * (2 ^ 14 * p3) by omega]
  rw [show p0 + 2 ^ 16 * (0 + 2 ^ 16 * (p2 + 2 ^ 16 * 0)) = p0 + 2 ^ 32 * p2 by omega]
  rw [or_split (by omega) (by omega), or_beside (by omega), or_beside (by omega)]
  -- the third
  have hq0 : p0 + 2 ^ 14 * p1 < 2 ^ 28 := by omega
  have hq1 : p2 + 2 ^ 14 * p3 < 2 ^ 28 := by omega
  generalize p0 + 2 ^ 14 * p1 = q0 at *; generalize p2 + 2 ^ 14 * p3 = q1 at *
  rw [shift_and _ 0x00FFFFFFF0000000 4 (by decide)]
  rw [show (0x00FFFFFFF0000000 : Nat) <<< 4 = 0 + 2 ^ 32 * (2 ^ 28 - 1) by decide]
  rw [show (0x0FFFFFFF : Nat) = (2 ^ 28 - 1) + 2 ^ 32 * 0 by decide]
  rw [and_split (by omega) (by decide), and_split (by omega) (by decide)]
  simp only [and_low, Nat.and_zero]
  rw [Nat.mod_eq_of_lt hq0, Nat.mod_eq_of_lt hq1]
  rw [Nat.shiftRight_eq_div_pow, show (0 + 2 ^ 32 * q1) / 2 ^ 4 = 2 ^ 28 * q1 by omega, show q0 + 2 ^ 32 * 0 = q0 by omega, or_beside (by omega)]

/-- `trailing_zeros` of 64 bits. -/
def trailingZeros (v : Nat) : Nat := go 64 v
where go : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v % 2 = 1 then 0 else 1 + go n (v / 2)

theorem trailingZeros_go {n k m : Nat} (h : k < n) : trailingZeros.go n (2 ^ k * (2 * m + 1)) = k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp only [trailingZeros.go]; rw [ite_eq_left (by omega)]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [trailingZeros.go]
      rw [Nat.pow_succ, Nat.mul_right_comm, ite_eq_right (by omega), Nat.mul_div_cancel _ (by decide), ih (by omega)]
      omega

/-- `!v` of 64 bits. -/
def not64 (v : Nat) : Nat := 2 ^ 64 - 1 - v

/-- `Read::number`: the next number, and where it ends. -/
def readNumber (b : Bytes) (p : Nat) : Out (Nat × Nat) := do
  let word ← le <$> get b p 8
  let last := not64 word &&& 0x8080808080808080
  if last = 0 then number b p else
  let bits := trailingZeros last
  ok (squeeze (word &&& (2 ^ 64 - 1) >>> (63 - bits)), p + (bits + 1) / 8)

/-- The first of the bytes that's below 128, and those before it. -/
theorem first_small (x : Bytes) : (∃ y c z, x = y ++ c :: z ∧ (∀ d ∈ y, 128 ≤ d.toNat) ∧ c.toNat < 128) ∨ ∀ d ∈ x, 128 ≤ d.toNat := by
  induction x with
  | nil => right; simp
  | cons a x ih =>
    by_cases h : a.toNat < 128
    · exact .inl ⟨[], a, x, rfl, by simp, h⟩
    · rcases ih with ⟨y, c, z, rfl, h1, h2⟩ | h1
      · exact .inl ⟨a :: y, c, z, rfl, by simpa using ⟨by omega, h1⟩, h2⟩
      · exact .inr (by simpa using ⟨by omega, h1⟩)

theorem top (c : UInt8) : (255 - c.toNat) &&& 128 = (if c.toNat < 128 then (128 : UInt8) else 0).toNat := by
  have := c.toNat_lt
  rw [show 255 - c.toNat = (255 - c.toNat) % 128 + 2 ^ 7 * ((255 - c.toNat) / 128) by omega, show (128 : Nat) = 0 + 2 ^ 7 * 1 from rfl, and_split (by omega) (by decide), show (1 : Nat) = 2 ^ 1 - 1 from rfl, and_low]
  split
  · rw [show ((128 : UInt8).toNat) = 128 from rfl]; simp only [Nat.and_zero]; omega
  · rw [show ((0 : UInt8).toNat) = 0 from rfl]; simp only [Nat.and_zero]; omega

/-- Of each byte the top bit, turned round. -/
theorem tops (x : Bytes) (h : x.length = 8) : not64 (le x) &&& 0x8080808080808080 = le (x.map fun c => if c.toNat < 128 then 128 else 0) := by
  match x, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt
    have := a4.toNat_lt; have := a5.toNat_lt; have := a6.toNat_lt; have := a7.toNat_lt
    simp only [List.map_cons, List.map_nil, le, not64, ← top]
    rw [show 2 ^ 64 - 1 - (a0.toNat + 256 * (a1.toNat + 256 * (a2.toNat + 256 * (a3.toNat + 256 * (a4.toNat + 256 * (a5.toNat + 256 * (a6.toNat + 256 * (a7.toNat + 256 * 0)))))))) =
      (255 - a0.toNat) + 2 ^ 8 * ((255 - a1.toNat) + 2 ^ 8 * ((255 - a2.toNat) + 2 ^ 8 * ((255 - a3.toNat) + 2 ^ 8 * ((255 - a4.toNat) + 2 ^ 8 * ((255 - a5.toNat) + 2 ^ 8 * ((255 - a6.toNat) + 2 ^ 8 * (255 - a7.toNat))))))) by omega]
    rw [show (0x8080808080808080 : Nat) = 128 + 2 ^ 8 * (128 + 2 ^ 8 * (128 + 2 ^ 8 * (128 + 2 ^ 8 * (128 + 2 ^ 8 * (128 + 2 ^ 8 * (128 + 2 ^ 8 * 128)))))) by decide]
    rw [and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide), and_split (by omega) (by decide)]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.reducePow]

theorem le_map_zero (x : Bytes) (h : ∀ d ∈ x, 128 ≤ d.toNat) : le (x.map fun c => if c.toNat < 128 then 128 else 0) = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, le, ih h.2]
    rw [ite_eq_right (by omega)]; rfl

theorem grouped_snoc {y : Bytes} {c : UInt8} (h : ∀ d ∈ y, 128 ≤ d.toNat) (hc : c.toNat < 128) : Grouped (y ++ [c]) := by
  induction y with
  | nil => exact hc
  | cons a y ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    cases y with
    | nil => exact ⟨h.1, hc⟩
    | cons d y => exact ⟨h.1, ih h.2⟩

theorem squeeze_bytes (x : Bytes) (h : x.length = 8) : squeeze (le x) = val x := by
  match x, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    have := squeeze_is a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat a5.toNat a6.toNat a7.toNat a0.toNat_lt a1.toNat_lt a2.toNat_lt a3.toNat_lt a4.toNat_lt a5.toNat_lt a6.toNat_lt
    simpa [le, val] using this

/-- **All at once is as one by one:** `Read::number` gives what `number` gives, for all bytes there can be, as long as there are eight from there on. -/
theorem readNumber_is (b : Bytes) (p : Nat) : readNumber b p = if p + 8 ≤ b.length then number b p else no := by
  unfold readNumber
  by_cases h : p + 8 ≤ b.length
  · rw [ite_eq_left h, get_of h]
    simp only [map_ok, ok_then]
    have len : ((b.drop p).take 8).length = 8 := by simp; omega
    have st : Stands b p ((b.drop p).take 8) := ⟨b.take p, (b.drop p).drop 8, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop], by simp; omega⟩
    generalize (b.drop p).take 8 = x at *
    rw [tops x len]
    rcases first_small x with ⟨y, c, z, rfl, h1, h2⟩ | h1
    · -- the number ends within the eight
      simp only [List.length_append, List.length_cons] at len
      have key : le ((y ++ c :: z).map fun c => if c.toNat < 128 then 128 else 0) = 2 ^ (8 * y.length + 7) * (2 * le (z.map fun c => if c.toNat < 128 then 128 else 0) + 1) := by
        rw [List.map_append, le_append, le_map_zero y h1, List.map_cons, le, ite_eq_left h2, List.length_map, show (128 : UInt8).toNat = 128 from rfl, Nat.pow_add, Nat.pow_mul]
        generalize le (z.map _) = r
        rw [show (2 ^ 8) ^ y.length = 256 ^ y.length from rfl]
        rw [Nat.zero_add, Nat.mul_assoc]; congr 1; omega
      have pos : 0 < 2 ^ (8 * y.length + 7) := Nat.pow_pos (by decide)
      rw [key]
      have ne : 2 ^ (8 * y.length + 7) * (2 * le (z.map fun c => if c.toNat < 128 then 128 else 0) + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      rw [ite_eq_right ne]
      simp only [trailingZeros]
      rw [trailingZeros_go (by omega)]
      have mask : (2 ^ 64 - 1) >>> (63 - (8 * y.length + 7)) = 2 ^ (8 * (y.length + 1)) - 1 := by
        have : y.length = 0 ∨ y.length = 1 ∨ y.length = 2 ∨ y.length = 3 ∨ y.length = 4 ∨ y.length = 5 ∨ y.length = 6 ∨ y.length = 7 := by omega
        rcases this with e | e | e | e | e | e | e | e <;> rw [e] <;> decide
      rw [mask, and_low, Nat.pow_mul, show (2 ^ 8) ^ (y.length + 1) = 256 ^ (y.length + 1) from rfl, ← le_take]
      have tk : (y ++ c :: z).take (y.length + 1) = y ++ [c] := by rw [List.take_append, List.take_of_length_le (by omega)]; simp
      rw [tk, ← le_append_zeros (y ++ [c]) (7 - y.length), squeeze_bytes _ (by simp; omega), val_append_zeros]
      have g := grouped_snoc h1 h2
      have st' : Stands b p (y ++ [c]) := (Stands.split (x := y ++ [c]) (y := z) (by simpa using st)).1
      have lt := val_lt (y ++ [c])
      rw [number_is st' g (by simp; omega) (Nat.lt_of_lt_of_le lt ?_)]
      · simp only [List.length_append, List.length_cons, List.length_nil]
        congr 2; omega
      · rw [show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by simp; omega)
    · rw [le_map_zero x h1, ite_eq_left rfl]
  · rw [ite_eq_right h, show get b p 8 = no by simp [get, h]]
    simp

/-! ## What was written is what's read -/

theorem putNumber_grouped (v : Nat) : Grouped (putNumber v) ∧ val (putNumber v) = v ∧ 128 ^ (putNumber v).length ≤ 128 * max v 1 := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    unfold putNumber
    split
    · next h =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [Grouped, ofNat_is]; omega
      · simp only [val, ofNat_is]; omega
      · simp only [List.length_singleton]; omega
    · next h =>
      obtain ⟨h1, h2, h3⟩ := ih (v / 128) (by omega)
      have o : v % 256 ||| 0x80 = 128 + v % 128 := by
        rw [show (0x80 : Nat) = 0 + 2 ^ 7 * 1 from rfl, show v % 256 = v % 128 + 2 ^ 7 * (v / 128 % 2) by omega, or_split (by omega) (by decide)]
        have : v / 128 % 2 = 0 ∨ v / 128 % 2 = 1 := by omega
        rcases this with e | e <;> rw [e] <;> simp <;> omega
      have t : (UInt8.ofNat (v % 256 ||| 0x80)).toNat = 128 + v % 128 := by rw [ofNat_is, o]; omega
      refine ⟨?_, ?_, ?_⟩
      · cases p : putNumber (v / 128) with
        | nil => rw [p] at h1; exact h1.elim
        | cons d x => rw [p] at h1; exact ⟨by omega, h1⟩
      · simp only [val, h2, t]; omega
      · simp only [List.length_cons, Nat.pow_succ]; omega

theorem putNumber_ne (v : Nat) : putNumber v ≠ [] := by
  intro h
  have := (putNumber_grouped v).1
  rw [h] at this; exact this

theorem putNumber_length {v : Nat} (h : v < 2 ^ 64) : 1 ≤ (putNumber v).length ∧ (putNumber v).length ≤ 10 := by
  constructor
  · exact List.length_pos_iff.mpr (putNumber_ne v)
  · have := (putNumber_grouped v).2.2
    have h : 128 * max v 1 < 128 ^ 11 := by
      have : max v 1 < 2 ^ 64 := by omega
      omega
    have := (Nat.pow_lt_pow_iff_right (a := 128) (by decide)).mp (Nat.lt_of_le_of_lt this h)
    omega

/-- **What `put_number` wrote is what `Read::number` reads,** and it goes on behind it. -/
theorem readNumber_put {b : Bytes} {p v : Nat} (h : Stands b p (putNumber v)) (hv : v < 2 ^ 64) (l : p + 8 ≤ b.length) : readNumber b p = ok (v, p + (putNumber v).length) := by
  obtain ⟨g, e, -⟩ := putNumber_grouped v
  rw [readNumber_is, ite_eq_left l, number_is h g (putNumber_length hv).2 (by rw [e]; exact hv), e]

/-- `Read::count`: as a number, but one of no more than there are bytes. -/
def readCount (b : Bytes) (p : Nat) : Out (Nat × Nat) := do
  let (n, p) ← readNumber b p
  if n ≤ b.length then ok (n, p) else no

theorem readCount_put {b : Bytes} {p v : Nat} (h : Stands b p (putNumber v)) (hv : v < 2 ^ 64) (n : v ≤ b.length) (l : p + 8 ≤ b.length) : readCount b p = ok (v, p + (putNumber v).length) := by
  simp [readCount, readNumber_put h hv l, n]

theorem numberFrom_calm (b : Bytes) (n s v p : Nat) : Calm (numberFrom b n s v p) := by
  induction n generalizing s v p with
  | zero => exact calm_no
  | succ n ih =>
    refine calm_then (calm_of _) fun c _ => ?_
    dsimp only
    split
    · exact calm_no
    · split
      · exact calm_ok _
      · exact ih _ _ _

theorem numberFrom_ok {b : Bytes} {n s v p w q : Nat} (h : numberFrom b n s v p = ok (w, q)) (hs : s + 7 * n = 70) (hv : v < 2 ^ s) : w < 2 ^ 64 ∧ p < q ∧ q ≤ b.length := by
  induction n generalizing s v p with
  | zero => cases h
  | succ n ih =>
    rw [numberFrom] at h
    obtain ⟨c, hc, h⟩ := then_ok.mp h
    have here : p < b.length := by
      cases g : b[p]? with
      | none => rw [g] at hc; cases hc
      | some => exact (List.getElem?_eq_some_iff.mp g).1
    dsimp only at h
    split at h
    · cases h
    · next small =>
      rw [byte_and, or_shift hv] at h
      have lt := c.toNat_lt
      have big : v + c.toNat % 128 * 2 ^ s < 2 ^ (s + 7) := by
        have : c.toNat % 128 * 2 ^ s ≤ 127 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.pow_add]; omega
      split at h
      · cases h
        refine ⟨?_, by omega, by omega⟩
        by_cases e : s = 63
        · subst e; omega
        · exact Nat.lt_of_lt_of_le big (Nat.pow_le_pow_right (by decide) (by omega))
      · obtain ⟨h1, h2, h3⟩ := ih h (by omega) big
        exact ⟨h1, by omega, h3⟩

theorem readNumber_calm (b : Bytes) (p : Nat) : Calm (readNumber b p) := by
  rw [readNumber_is]; split
  · exact numberFrom_calm _ _ _ _ _
  · exact calm_no

theorem readNumber_ok {b : Bytes} {p v q : Nat} (h : readNumber b p = ok (v, q)) : v < 2 ^ 64 ∧ p < q ∧ q ≤ b.length := by
  rw [readNumber_is] at h; split at h
  · exact numberFrom_ok h rfl (by decide)
  · cases h

theorem readCount_calm (b : Bytes) (p : Nat) : Calm (readCount b p) := by
  refine calm_then (readNumber_calm b p) fun a _ => ?_
  dsimp only; split <;> nofun

theorem readCount_ok {b : Bytes} {p v q : Nat} (h : readCount b p = ok (v, q)) : v ≤ b.length ∧ p < q ∧ q ≤ b.length := by
  obtain ⟨⟨n, r⟩, h1, h2⟩ := then_ok.mp h
  have := readNumber_ok h1
  dsimp only at h2; split at h2
  · cases h2; exact ⟨by assumption, this.2.1, this.2.2⟩
  · cases h2

/-! ## Differences -/

/-- `folded`, of the 64 bits of an `i64`: `v >> 63` is an arithmetic shift. -/
def folded (v : BitVec 64) : BitVec 64 := v <<< 1 ^^^ v.sshiftRight 63
/-- `unfolded`. -/
def unfolded (v : BitVec 64) : BitVec 64 := v >>> 1 ^^^ -(v &&& 1)

theorem unfolded_folded (v : BitVec 64) : unfolded (folded v) = v := by
  unfold unfolded folded
  cases h : v.msb with
  | false =>
    have s : v.sshiftRight 63 = 0#64 := by
      rw [BitVec.sshiftRight_eq_of_msb_false h]
      apply BitVec.eq_of_toNat_eq
      have := BitVec.msb_eq_false_iff_two_mul_lt.mp h
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    have := BitVec.msb_eq_false_iff_two_mul_lt.mp h
    rw [s, BitVec.xor_zero]
    have e : v <<< 1 &&& 1 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      omega
    rw [e, BitVec.neg_zero, BitVec.xor_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  | true =>
    have last : v[63] = true := by simpa [BitVec.msb_eq_getLsbD_last] using h
    have s : v.sshiftRight 63 = BitVec.allOnes 64 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
      split
      · have : 63 + i = 63 := by omega
        simp only [this, last]
      · exact h
    rw [s, BitVec.xor_allOnes]
    have e : ~~~(v <<< 1) &&& 1 = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
      omega
    rw [e, show (-1#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    by_cases h63 : i = 63
    · subst h63; rw [last]; simp
    · have : 1 + i < 64 := by omega
      simp [this]

end RowsOfAFile
