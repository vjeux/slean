import BigNumbers.Powers
import Init.Data.Nat.Sqrt.Lemmas

/-!
# The square root

P. Zimmermann's "Karatsuba Square Root" (INRIA research report 3805, 1999), which GMP has: the root and what's left of the upper half give the lower half
of the root by one division, and one correction. `rootStep` is that step on numbers. `rootInPlace` is it as the code makes it in the room of the number
itself, with what's above the limbs counted, and `root` the whole. `add_to` and `sub_from` add and take away as `Sums` says; `divide` is taken here for the
quotient and the remainder: it's the division in place, whose `divideInPlace_right` (`Quotients`) says so, with the quotient copied out of the room above
the remainder; `mul::product_into` is taken for the square, and Rust's `isqrt` for the root of a word or of two.

| here | in the code | as read |
|---|---|---|
| `sqrtMag` | `engines/slean-base/src/mag/sqrt.rs` `sqrt_mag_into` | `35ee82d6` |
| `sqrtMag` | `engines/slean-base/src/mag/sqrt.rs` `sqrt_mag` | `e944f08d` |
| `root`, `rootInPlace`, `one_first` | `engines/slean-base/src/mag/sqrt.rs` `root` | `469536fc` |
| `p / 2` | `engines/slean-base/src/mag/sqrt.rs` `halve` | `465d8ff5` |
| `/`, `%` | `engines/slean-base/src/mag/sqrt.rs` `divide` | `f09e59d1` |
-/

namespace BigNumbers

/-- `s` is the square root of `m`, and `r` what's left. -/
def IsRoot (m s r : Nat) : Prop := m = s * s + r ∧ r ≤ 2 * s

theorem IsRoot.right {m s r : Nat} (h : IsRoot m s r) : s = Nat.sqrt m := by
  obtain ⟨e, le⟩ := h
  have h1 := Nat.sqrt_le m
  have h2 := Nat.lt_succ_sqrt m
  have low : s * s ≤ m := by omega
  have high : m < (s + 1) * (s + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega
  generalize Nat.sqrt m = t at *
  have a : ¬ s < t := fun lt => by
    have := Nat.mul_le_mul (show s + 1 ≤ t from lt) (show s + 1 ≤ t from lt)
    omega
  have b : ¬ t < s := fun lt => by
    have := Nat.mul_le_mul (show t + 1 ≤ s from lt) (show t + 1 ≤ s from lt)
    simp only [Nat.succ_eq_add_one] at h2
    omega
  omega

/-- One step: of `m = (hi·B + a1)·B + a0`, from the root and the rest of `hi`. -/
def rootStep (B s1 r1 a1 a0 : Nat) : Nat × Nat :=
  let q := (r1 * B + a1) / (2 * s1)
  let u := (r1 * B + a1) % (2 * s1)
  let s := s1 * B + q
  let x := u * B + a0
  if q * q ≤ x then (s, x - q * q) else (s - 1, x + (2 * s - 1) - q * q)

/-- **The step is right,** where the upper half's root is at least half of `B`. -/
theorem rootStep_right {B hi s1 r1 a1 a0 : Nat} (h : IsRoot hi s1 r1) (big : B ≤ 2 * s1) (h1 : a1 < B) (h0 : a0 < B) :
    IsRoot ((hi * B + a1) * B + a0) (rootStep B s1 r1 a1 a0).1 (rootStep B s1 r1 a1 a0).2 := by
  obtain ⟨e, le⟩ := h
  have hB : 0 < B := by omega
  have hs : 0 < 2 * s1 := by omega
  have d := Nat.div_add_mod (r1 * B + a1) (2 * s1)
  have l := Nat.mod_lt (r1 * B + a1) hs
  -- the lower half of the root is at most `B`
  have hq : (r1 * B + a1) / (2 * s1) ≤ B := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hs]
    have : r1 * B ≤ 2 * s1 * B := Nat.mul_le_mul_right _ le
    have : B.succ * (2 * s1) = 2 * s1 * B + 2 * s1 := by rw [Nat.succ_mul, Nat.mul_comm]
    omega
  simp only [rootStep]
  generalize (r1 * B + a1) / (2 * s1) = q at *
  generalize (r1 * B + a1) % (2 * s1) = u at *
  have whole : (hi * B + a1) * B + a0 + q * q = (s1 * B + q) * (s1 * B + q) + (u * B + a0) := by
    have : (hi * B + a1) * B = s1 * s1 * B * B + (r1 * B + a1) * B := by rw [e]; grind
    rw [this, ← d]
    grind
  have u_le : u * B + a0 ≤ 2 * s1 * B := by
    have : (u + 1) * B ≤ 2 * s1 * B := Nat.mul_le_mul_right _ l
    rw [Nat.succ_mul] at this
    omega
  have twice : 2 * (s1 * B + q) = 2 * s1 * B + 2 * q := by grind
  split
  · exact ⟨by simp only; omega, by simp only; omega⟩
  · rename_i less
    -- one too many
    have q_pos : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro z; subst z; omega
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have sq : p * p ≤ 2 * s1 * B := Nat.mul_le_mul (by omega) (by omega)
    have e1 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by grind
    have e2 : (s1 * B + (p + 1)) * (s1 * B + (p + 1)) = (s1 * B + p) * (s1 * B + p) + 2 * (s1 * B + p) + 1 := by grind
    have e3 : s1 * B + (p + 1) - 1 = s1 * B + p := by omega
    simp only [e3]
    exact ⟨by omega, by omega⟩

/-! ## In the number's own room -/

/-- A division by `s1` and then by 2 is one by `2·s1`: the remainder has `s1` more where the quotient was odd. -/
theorem halves (x s1 : Nat) : x / (2 * s1) = x / s1 / 2 ∧ x % (2 * s1) = x % s1 + (if x / s1 % 2 = 1 then s1 else 0) := by
  have q : x / (2 * s1) = x / s1 / 2 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
  refine ⟨q, ?_⟩
  have d1 := Nat.div_add_mod x s1
  have d2 := Nat.div_add_mod x (2 * s1)
  rw [q] at d2
  generalize x / s1 = p at *
  generalize x % s1 = r at *
  have : 2 * s1 * (p / 2) = s1 * (2 * (p / 2)) := by grind
  split
  · have e : p = 2 * (p / 2) + 1 := by omega
    generalize p / 2 = h at *
    subst e
    rw [Nat.mul_succ] at d1
    omega
  · have e : p = 2 * (p / 2) := by omega
    rw [← e] at this
    omega

/-- A number in room for those below `N`, with what's above it counted, below 0 as well. -/
structure Room where
  above : Int
  low : Nat

def Room.value (N : Nat) (x : Room) : Int := x.above * N + x.low

/-- `sub_from`, and its borrow taken from the count. -/
def Room.sub (N : Nat) (x : Room) (y : Nat) : Room := if y ≤ x.low then ⟨x.above, x.low - y⟩ else ⟨x.above - 1, x.low + N - y⟩
/-- `add_to`, and its carry added to the count. -/
def Room.add (N : Nat) (x : Room) (y : Nat) : Room := if x.low + y < N then ⟨x.above, x.low + y⟩ else ⟨x.above + 1, x.low + y - N⟩

theorem Room.sub_value {N : Nat} {x : Room} {y : Nat} (hx : x.low < N) (hy : y ≤ N) : (x.sub N y).value N = x.value N - y ∧ (x.sub N y).low < N := by
  simp only [Room.sub, Room.value]
  split
  · exact ⟨by simp only; omega, by simp only; omega⟩
  · refine ⟨?_, by simp only; omega⟩
    simp only [Int.sub_mul, Int.one_mul]
    omega

theorem Room.add_value {N : Nat} {x : Room} {y : Nat} (hx : x.low < N) (hy : y ≤ N) : (x.add N y).value N = x.value N + y ∧ (x.add N y).low < N := by
  simp only [Room.add, Room.value]
  split
  · exact ⟨by simp only; omega, by simp only; omega⟩
  · refine ⟨?_, by simp only; omega⟩
    simp only [Int.add_mul, Int.one_mul]
    omega

/-- What the count and the limbs say of a number that isn't below 0 and below `2·N`: its limbs, and whether there's a 1 above. -/
theorem Room.right {N : Nat} {x : Room} {r : Nat} (hx : x.low < N) (h : x.value N = r) (lt : r < 2 * N) : x.low = r % N ∧ (0 < x.above ↔ N ≤ r) := by
  simp only [Room.value] at h
  have a : x.above = 0 ∨ x.above = 1 := by
    have h1 : 0 ≤ x.above := by
      apply Decidable.byContradiction
      intro n
      have : x.above * N ≤ -1 * N := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have h2 : x.above < 2 := by
      apply Decidable.byContradiction
      intro n
      have : 2 * (N : Int) ≤ x.above * N := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    omega
  rcases a with a | a
  · rw [a] at h
    have : r = x.low := by omega
    rw [this, Nat.mod_eq_of_lt hx]
    exact ⟨rfl, by omega⟩
  · rw [a] at h
    have : r = x.low + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    exact ⟨rfl, by omega⟩

/-- `root`'s step as the code makes it, for `N = B·β^h`, room for the root and for the lower half of the number: `one` and `r1` are the upper root's rest,
its limbs and what's above them. The root, and the rest. -/
def rootInPlace (B N s1 r1 a1 a0 : Nat) : Nat × Room :=
  let p := (r1 * B + a1) / s1
  let q := p / 2
  let u := (r1 * B + a1) % s1 + (if p % 2 = 1 then s1 else 0)
  -- (`u·B` can be above the room)
  let x : Room := ⟨((u * B + a0) / N : Nat), (u * B + a0) % N⟩
  let x := if q = B then (x.sub N 0).sub N (B * B) else x.sub N (q * q)
  if q ≠ B ∧ 0 ≤ x.above then (s1 * B + q, x) else
    let s := s1 * B + q - 1
    (s, ((x.add N s).add N s).add N 1)

/-- **What's computed in place is the step.** -/
theorem rootInPlace_right {B N hi s1 r1 a1 a0 : Nat} (h : IsRoot hi s1 r1) (big : B ≤ 2 * s1) (h1 : a1 < B) (h0 : a0 < B)
    (room : (s1 + 1) * B ≤ N) (squares : B * B ≤ N) :
    let m := (hi * B + a1) * B + a0
    let x := rootInPlace B N s1 r1 a1 a0
    x.1 = Nat.sqrt m ∧ x.2.low = (m - x.1 * x.1) % N ∧ (0 < x.2.above ↔ N ≤ m - x.1 * x.1) := by
  have step := rootStep_right h big h1 h0
  have hB : 0 < B := by omega
  have hN : 0 < N := Nat.lt_of_lt_of_le (Nat.mul_pos hB hB) squares
  obtain ⟨eq, er⟩ := halves (r1 * B + a1) s1
  -- the root has room, and so has what's left, but for one bit
  have hq : (r1 * B + a1) / (2 * s1) ≤ B := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : r1 * B ≤ 2 * s1 * B := Nat.mul_le_mul_right _ h.2
    have : B.succ * (2 * s1) = 2 * s1 * B + 2 * s1 := by rw [Nat.succ_mul, Nat.mul_comm]
    omega
  have fits : s1 * B + (r1 * B + a1) / (2 * s1) ≤ N := by rw [Nat.succ_mul] at room; omega
  have finish {s : Nat} {x : Room} {r : Nat} (is : IsRoot ((hi * B + a1) * B + a0) s r) (hx : x.low < N) (v : x.value N = r) (lt : s < N) :
      s = Nat.sqrt ((hi * B + a1) * B + a0) ∧ x.low = ((hi * B + a1) * B + a0 - s * s) % N ∧ (0 < x.above ↔ N ≤ (hi * B + a1) * B + a0 - s * s) := by
    have e : (hi * B + a1) * B + a0 - s * s = r := by have := is.1; omega
    rw [e]
    have := is.2
    exact ⟨is.right, Room.right hx v (by omega)⟩
  -- a lower half that is `B` leaves less than its square
  have limit : (r1 * B + a1) / (2 * s1) = B → (r1 * B + a1) % (2 * s1) * B + a0 < B * B := by
    intro e
    have d := Nat.div_add_mod (r1 * B + a1) (2 * s1)
    rw [e] at d
    have := Nat.mul_le_mul_right B h.2
    have small : (r1 * B + a1) % (2 * s1) + 1 ≤ B := by omega
    have := Nat.mul_le_mul_right B small
    rw [Nat.succ_mul] at this
    omega
  simp only [rootStep] at step
  simp only [rootInPlace, ← eq, ← er]
  generalize (r1 * B + a1) / (2 * s1) = q at *
  generalize (r1 * B + a1) % (2 * s1) = u at *
  have start : (Room.value N ⟨((u * B + a0) / N : Nat), (u * B + a0) % N⟩ : Int) = (u * B + a0 : Nat) := by
    have := Nat.div_add_mod (u * B + a0) N
    simp only [Room.value]
    have e : (((u * B + a0) / N : Nat) : Int) * N = (N * ((u * B + a0) / N) : Nat) := by push_cast; grind
    rw [e]
    exact_mod_cast this
  have low : (u * B + a0) % N < N := Nat.mod_lt _ hN
  generalize hr : (⟨((u * B + a0) / N : Nat), (u * B + a0) % N⟩ : Room) = x at *
  have lx : x.low < N := by rw [← hr]; exact low
  generalize u * B + a0 = y at *
  have sq : q * q ≤ N := Nat.le_trans (Nat.mul_le_mul hq hq) squares
  -- without the square
  have less : ∃ z : Room, (if q = B then (x.sub N 0).sub N (B * B) else x.sub N (q * q)) = z ∧ z.value N = y - (q * q : Nat) ∧ z.low < N := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i e
      obtain ⟨v, l⟩ := x.sub_value (y := 0) lx (by omega)
      obtain ⟨v', l'⟩ := Room.sub_value l squares
      exact ⟨by rw [v', v, start, e]; omega, l'⟩
    · obtain ⟨v, l⟩ := x.sub_value lx sq
      exact ⟨by rw [v, start], l⟩
  obtain ⟨z, ez, vz, lz⟩ := less
  rw [ez]
  -- the count says whether that's below 0
  have sign : 0 ≤ z.above ↔ q * q ≤ y := by
    simp only [Room.value] at vz
    constructor
    · intro h
      have : 0 ≤ z.above * (N : Int) := Int.mul_nonneg h (by omega)
      omega
    · intro h
      apply Decidable.byContradiction
      intro n
      have : z.above * (N : Int) ≤ -1 * N := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  by_cases c : q * q ≤ y
  · have nB : q ≠ B := by
      intro e
      have := limit e
      rw [e] at c
      omega
    simp only [c, ite_true] at step
    simp only [ne_eq, nB, not_false_eq_true, sign.2 c, and_self, ite_true]
    exact finish step lz (by rw [vz]; omega) (by rw [Nat.succ_mul] at room; omega)
  · have neg : ¬ (q ≠ B ∧ 0 ≤ z.above) := fun h => c (sign.1 h.2)
    simp only [c, ite_false] at step
    simp only [neg, ite_false]
    have q0 : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro e; subst e; simp at c
    -- (one less makes up for it)
    have enough : q * q ≤ y + (2 * (s1 * B + q) - 1) := by
      obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      have e1 : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by grind
      have e2 : p * p ≤ 2 * s1 * B := Nat.mul_le_mul (by omega) (by omega)
      have e3 : 2 * (s1 * B + (p + 1)) = 2 * s1 * B + 2 * p + 2 := by grind
      omega
    generalize hs : s1 * B + q = s at *
    obtain ⟨v1, l1⟩ := z.add_value (y := s - 1) lz (by omega)
    obtain ⟨v2, l2⟩ := Room.add_value (y := s - 1) l1 (by omega)
    obtain ⟨v3, l3⟩ := Room.add_value (y := 1) l2 (by omega)
    exact finish step l3 (by rw [v3, v2, v1, vz]; omega) (by omega)

/-- Where the upper half's rest has a bit above its limbs, `s1` is taken off once before the division: the quotient has `B` less, and the remainder is
the same. -/
theorem one_first {r1 B a1 s1 : Nat} (h : s1 ≤ r1) (hs : 0 < s1) :
    (r1 * B + a1) / s1 = B + ((r1 - s1) * B + a1) / s1 ∧ (r1 * B + a1) % s1 = ((r1 - s1) * B + a1) % s1 := by
  have e : r1 * B + a1 = (r1 - s1) * B + a1 + s1 * B := by
    obtain ⟨d, rfl⟩ : ∃ d, r1 = s1 + d := ⟨r1 - s1, by omega⟩
    rw [Nat.add_sub_cancel_left]
    grind
  rw [e, Nat.add_mul_div_left _ _ hs, Nat.add_mul_mod_self_left, Nat.add_comm]
  exact ⟨rfl, rfl⟩

theorem isRoot_sqrt (m : Nat) : IsRoot m (Nat.sqrt m) (m - Nat.sqrt m * Nat.sqrt m) := by
  have h1 := Nat.sqrt_le m
  have h2 := Nat.lt_succ_sqrt m
  rw [Nat.succ_mul, Nat.mul_succ] at h2
  exact ⟨by omega, by omega⟩

/-- `root`, for a root of `n` limbs. (That of two limbs is Rust's own `isqrt`.) -/
def root (w n m : Nat) : Nat × Room :=
  let N := 2 ^ (w * n)
  if n ≤ 1 then (Nat.sqrt m, ⟨((m - Nat.sqrt m * Nat.sqrt m) / N : Nat), (m - Nat.sqrt m * Nat.sqrt m) % N⟩) else
  let l := n / 2
  let B := 2 ^ (w * l)
  let x := root w (n - l) (m / B / B)
  let r1 := (if 0 < x.2.above then 2 ^ (w * (n - l)) else 0) + x.2.low
  rootInPlace B N x.1 r1 (m / B % B) (m % B)
termination_by n
decreasing_by omega

/-- **`root` is the square root,** and leaves what's left of the number, for one that has one of its top two bits. -/
theorem root_right {w n m : Nat} (hw : 0 < w) (hn : 0 < n) (top : 2 ^ (2 * (w * n)) ≤ 4 * m) (lt : m < 2 ^ (2 * (w * n))) :
    (root w n m).1 = Nat.sqrt m ∧ (root w n m).2.low = (m - Nat.sqrt m * Nat.sqrt m) % 2 ^ (w * n)
      ∧ (0 < (root w n m).2.above ↔ 2 ^ (w * n) ≤ m - Nat.sqrt m * Nat.sqrt m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rw [root]
    split
    · refine ⟨rfl, rfl, ?_⟩
      have pos : 0 < 2 ^ (w * n) := Nat.two_pow_pos _
      simp only [Int.natCast_pos]
      rw [Nat.div_pos_iff]
      omega
    · rename_i more
      -- the two halves
      have hl : 0 < n / 2 := by omega
      have half : w * n = w * (n - n / 2) + w * (n / 2) := by rw [← Nat.mul_add]; congr 1; omega
      have le : w * (n / 2) ≤ w * (n - n / 2) := Nat.mul_le_mul_left _ (by omega)
      generalize hh : n - n / 2 = h at *
      generalize hl' : n / 2 = l at *
      simp only
      have hB : 0 < 2 ^ (w * l) := Nat.two_pow_pos _
      have eN : 2 ^ (w * n) = 2 ^ (w * h) * 2 ^ (w * l) := by rw [half, Nat.pow_add]
      have eH : 2 ^ (2 * (w * h)) = 2 ^ (w * h) * 2 ^ (w * h) := by rw [Nat.two_mul, Nat.pow_add]
      have eM : 2 ^ (2 * (w * n)) = 2 ^ (2 * (w * h)) * 2 ^ (w * l) * 2 ^ (w * l) := by
        rw [half, show 2 * (w * h + w * l) = 2 * (w * h) + w * l + w * l by omega, Nat.pow_add, Nat.pow_add]
      have bl : 2 ^ (w * l) ≤ 2 ^ (w * h) := Nat.pow_le_pow_right (by decide) le
      have even : 2 ^ (2 * (w * h)) = 4 * 2 ^ (2 * (w * h) - 2) := by
        rw [show 2 * (w * h) = 2 * (w * h) - 2 + 2 by have := Nat.mul_pos hw (show 0 < h by omega); omega, Nat.pow_add]
        simp [Nat.mul_comm]
      have d1 := Nat.div_add_mod m (2 ^ (w * l))
      have d2 := Nat.div_add_mod (m / 2 ^ (w * l)) (2 ^ (w * l))
      have l1 := Nat.mod_lt (m / 2 ^ (w * l)) hB
      have l0 := Nat.mod_lt m hB
      -- the upper half has one of its top two bits, too
      have hi_lt : m / 2 ^ (w * l) / 2 ^ (w * l) < 2 ^ (2 * (w * h)) := by
        rw [Nat.div_lt_iff_lt_mul hB, Nat.div_lt_iff_lt_mul hB, ← eM]; exact lt
      have hi_top : 2 ^ (2 * (w * h)) ≤ 4 * (m / 2 ^ (w * l) / 2 ^ (w * l)) := by
        rw [even]
        apply Nat.mul_le_mul_left
        rw [Nat.le_div_iff_mul_le hB, Nat.le_div_iff_mul_le hB]
        rw [eM, even] at top
        have e : 4 * 2 ^ (2 * (w * h) - 2) * 2 ^ (w * l) * 2 ^ (w * l) = 4 * (2 ^ (2 * (w * h) - 2) * 2 ^ (w * l) * 2 ^ (w * l)) := by grind
        rw [e] at top
        omega
      obtain ⟨e1, e2, e3⟩ := ih h (by omega) (by omega) hi_top hi_lt
      rw [hh]
      generalize root w h (m / 2 ^ (w * l) / 2 ^ (w * l)) = x at *
      have is := isRoot_sqrt (m / 2 ^ (w * l) / 2 ^ (w * l))
      rw [e1]
      generalize hs : Nat.sqrt (m / 2 ^ (w * l) / 2 ^ (w * l)) = s1 at *
      generalize hr : m / 2 ^ (w * l) / 2 ^ (w * l) - s1 * s1 = r1 at *
      have s1_lt : s1 < 2 ^ (w * h) := by
        apply Nat.lt_of_not_le
        intro ge
        have := Nat.mul_le_mul ge ge
        rw [← eH] at this
        have := is.1
        omega
      have s1_big : 2 ^ (w * h) ≤ 2 * s1 := by
        apply Nat.le_of_not_lt
        intro less
        have a : (2 * s1 + 1) * (2 * s1 + 1) ≤ 2 ^ (w * h) * 2 ^ (w * h) := Nat.mul_le_mul less less
        have b : 2 * s1 + 2 ≤ 2 ^ (w * h) := by
          have : 2 ^ (w * h) = 2 * 2 ^ (w * h - 1) := by
            rw [← Nat.pow_succ']; congr 1
            have := Nat.mul_pos hw (show 0 < h by omega)
            omega
          omega
        have c : (2 * s1 + 2) * (2 * s1 + 2) ≤ 2 ^ (w * h) * 2 ^ (w * h) := Nat.mul_le_mul b b
        have d : (2 * s1 + 2) * (2 * s1 + 2) = 4 * (s1 * s1) + 8 * s1 + 4 := by grind
        rw [← eH] at c
        have := is.1
        have := is.2
        omega
      -- its rest, by its limbs and the bit above them
      have rest : (if 0 < x.2.above then 2 ^ (w * h) else 0) + x.2.low = r1 := by
        have r_lt : r1 < 2 * 2 ^ (w * h) := by have := is.2; omega
        by_cases c : 2 ^ (w * h) ≤ r1
        · rw [ite_eq_left (e3.2 c), e2, Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [ite_eq_right (fun h => c (e3.1 h)), e2, Nat.mod_eq_of_lt (by omega)]
          omega
      rw [rest]
      have whole : (m / 2 ^ (w * l) / 2 ^ (w * l) * 2 ^ (w * l) + m / 2 ^ (w * l) % 2 ^ (w * l)) * 2 ^ (w * l) + m % 2 ^ (w * l) = m := by
        have : m / 2 ^ (w * l) / 2 ^ (w * l) * 2 ^ (w * l) + m / 2 ^ (w * l) % 2 ^ (w * l) = m / 2 ^ (w * l) := by rw [Nat.mul_comm]; exact d2
        rw [this, Nat.mul_comm]
        exact d1
      have right := rootInPlace_right (N := 2 ^ (w * n)) is (Nat.le_trans bl s1_big) l1 l0
        (by rw [eN]; exact Nat.mul_le_mul_right _ s1_lt) (by rw [eN]; exact Nat.mul_le_mul_right _ bl)
      simp only [whole] at right
      obtain ⟨a, b, c⟩ := right
      rw [a] at b c
      exact ⟨a, b, c⟩

/-- `sqrt_mag`, for a number of `len` limbs: Rust's own `isqrt` for two; else the root of `4^c` times the number, which has one of the top two bits of
an even number of limbs, without its lowest `c` bits. -/
def sqrtMag (w len bits a : Nat) : Nat :=
  if len ≤ 2 then Nat.sqrt a else
  let n := (len + 1) / 2
  let c := (2 * (w * n) - bits) / 2
  (root w n (a <<< (2 * c))).1 >>> c

/-- The root of `4^c·a` is that of `a` times `2^c`, and what's below that. -/
theorem sqrt_shift (a c : Nat) : Nat.sqrt (a * 2 ^ (2 * c)) / 2 ^ c = Nat.sqrt a := by
  have hc : 0 < 2 ^ c := Nat.two_pow_pos _
  have e : 2 ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [Nat.two_mul, Nat.pow_add]
  rw [e]
  have h1 := Nat.sqrt_le (a * (2 ^ c * 2 ^ c))
  have h2 := Nat.lt_succ_sqrt (a * (2 ^ c * 2 ^ c))
  generalize Nat.sqrt (a * (2 ^ c * 2 ^ c)) = s at *
  generalize 2 ^ c = C at *
  have d := Nat.div_add_mod s C
  have l := Nat.mod_lt s hc
  generalize s / C = t at *
  generalize s % C = r at *
  apply IsRoot.right (r := a - t * t)
  have low : t * t ≤ a := by
    refine Nat.le_of_mul_le_mul_right (c := C * C) ?_ (Nat.mul_pos hc hc)
    have : C * t * (C * t) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have : t * t * (C * C) = C * t * (C * t) := by grind
    omega
  have high : a < (t + 1) * (t + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := C * C)
    have up : s + 1 ≤ C * (t + 1) := by rw [Nat.mul_succ]; omega
    have := Nat.mul_le_mul up up
    have : (t + 1) * (t + 1) * (C * C) = C * (t + 1) * (C * (t + 1)) := by grind
    simp only [Nat.succ_eq_add_one] at h2
    omega
  rw [Nat.succ_mul, Nat.mul_succ] at high
  exact ⟨by omega, by omega⟩

/-- **`sqrt_mag` is `Nat.sqrt`.** -/
theorem sqrtMag_right {w len bits a : Nat} (hw : 0 < w) (hb : 2 ^ (bits - 1) ≤ a) (hb' : a < 2 ^ bits) (h1 : 0 < bits)
    (hl : bits ≤ w * len) : sqrtMag w len bits a = Nat.sqrt a := by
  rw [sqrtMag]
  split
  · rfl
  · rename_i more
    simp only
    have hn : 0 < (len + 1) / 2 := by omega
    have fits : bits ≤ 2 * (w * ((len + 1) / 2)) := by
      have : w * len ≤ w * (2 * ((len + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
      have : w * (2 * ((len + 1) / 2)) = 2 * (w * ((len + 1) / 2)) := by grind
      omega
    generalize hc : (2 * (w * ((len + 1) / 2)) - bits) / 2 = c
    generalize (len + 1) / 2 = n at *
    have near : bits + 2 * c ≤ 2 * (w * n) ∧ 2 * (w * n) ≤ bits + 2 * c + 1 := by omega
    have up : a <<< (2 * c) < 2 ^ (2 * (w * n)) := by
      rw [Nat.shiftLeft_eq]
      have : a * 2 ^ (2 * c) < 2 ^ bits * 2 ^ (2 * c) := Nat.mul_lt_mul_of_pos_right hb' (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) near.1)
    have top : 2 ^ (2 * (w * n)) ≤ 4 * a <<< (2 * c) := by
      rw [Nat.shiftLeft_eq]
      have h : 2 ^ (bits - 1) * 2 ^ (2 * c) ≤ a * 2 ^ (2 * c) := Nat.mul_le_mul_right _ hb
      have h' : 2 ^ (2 * (w * n)) ≤ 2 ^ (bits - 1 + 2 * c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_add, Nat.pow_add] at h'
      have : 2 ^ (bits - 1) * 2 ^ (2 * c) * 2 ^ 2 = 4 * (2 ^ (bits - 1) * 2 ^ (2 * c)) := by grind
      have : 4 * a * 2 ^ (2 * c) = 4 * (a * 2 ^ (2 * c)) := by grind
      omega
    rw [(root_right hw hn (by simpa [Nat.shiftLeft_eq, Nat.mul_assoc] using top) up).1, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, sqrt_shift]

end BigNumbers
