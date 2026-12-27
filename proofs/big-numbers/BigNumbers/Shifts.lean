import BigNumbers.Limbs

/-!
# Shifts, single bits, the operations bit by bit, and the order

| here | in the code | as read |
|---|---|---|
| `shl` | `engines/slean-base/src/mag.rs` `shl_into` | `d8841f38` |
| `shr` | `engines/slean-base/src/mag.rs` `shr_into` | `dc8bb931` |
| `shlMag` | `engines/slean-base/src/mag.rs` `shl_mag_into` | `770b8f95` |
| `shlMag` | `engines/slean-base/src/mag.rs` `shl_mag` | `75587490` |
| `shlMag_length` | `engines/slean-base/src/mag.rs` `shl_room` | `ade9c1ff` |
| `shrMag` | `engines/slean-base/src/mag.rs` `shr_mag_into` | `05ebecf6` |
| `shrMag` | `engines/slean-base/src/mag.rs` `shr_mag` | `7bf39c14` |
| `bit` | `engines/slean-base/src/mag.rs` `bit` | `7bcfdab9` |
| `andMag` | `engines/slean-base/src/mag.rs` `and_mag_into` | `fc3ed5e4` |
| `andMag` | `engines/slean-base/src/mag.rs` `and_mag` | `ab619f70` |
| `ofBoth` | `engines/slean-base/src/mag.rs` `of_both` | `2b390f4b` |
| `orMag` | `engines/slean-base/src/mag.rs` `or_mag_into` | `ca41297b` |
| `orMag` | `engines/slean-base/src/mag.rs` `or_mag` | `2da9d48c` |
| `xorMag` | `engines/slean-base/src/mag.rs` `xor_mag_into` | `802a6fcd` |
| `xorMag` | `engines/slean-base/src/mag.rs` `xor_mag` | `ff2d24b9` |
| `cmpMag` | `engines/slean-base/src/mag.rs` `cmp_mag` | `74e71fd7` |
-/

namespace BigNumbers

/-- What a limb gets from two: the high bits of one and the low bits of the other, which don't meet. -/
theorem or_eq_add {a b k : Nat} (h : b < 2 ^ k) : 2 ^ k * a ||| b = 2 ^ k * a + b := (Nat.two_pow_add_eq_or_of_lt h a).symm

/-! ## To the left -/

/-- `shl_into`'s loop for a `k` above 0: `x << k | below >> (w - k)`, where `below` is the limb below `x`; and what goes above the last one. (The lowest
limb has none below it, for which 0 stands here.) -/
def shlFrom (w k : Nat) : Nat → List Nat → List Nat × Nat
  | below, [] => ([], below >>> (w - k))
  | below, x :: xs =>
    let rest := shlFrom w k x xs
    (((x <<< k) % 2 ^ w ||| below >>> (w - k)) :: rest.1, rest.2)

/-- `shl_into`. -/
def shl (w k : Nat) (xs : List Nat) : List Nat × Nat := if k = 0 then (xs, 0) else shlFrom w k 0 xs

theorem shl_step {w k x below : Nat} (hk : k ≤ w) (hb : below < 2 ^ w) :
    (x <<< k) % 2 ^ w ||| below >>> (w - k) = (x * 2 ^ k) % 2 ^ w + below / 2 ^ (w - k)
      ∧ x * 2 ^ k = (x * 2 ^ k) % 2 ^ w + 2 ^ w * (x / 2 ^ (w - k)) := by
  have e : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by rw [← Nat.pow_add]; congr 1; omega
  have low : x * 2 ^ k % 2 ^ w = 2 ^ k * (x % 2 ^ (w - k)) := by
    rw [e, Nat.mul_comm x, Nat.mul_mod_mul_left]
  have small : below / 2 ^ (w - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← e]; exact hb
  constructor
  · rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, low, or_eq_add small]
  · rw [low, e, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mul_comm]

theorem shlFrom_right {w k : Nat} (hk : k ≤ w) {xs : List Nat} {below : Nat} (hx : Limbs (2 ^ w) xs) (hb : below < 2 ^ w) :
    value (2 ^ w) (shlFrom w k below xs).1 + (2 ^ w) ^ xs.length * (shlFrom w k below xs).2 = value (2 ^ w) xs * 2 ^ k + below / 2 ^ (w - k)
      ∧ (shlFrom w k below xs).1.length = xs.length ∧ Limbs (2 ^ w) (shlFrom w k below xs).1 ∧ (shlFrom w k below xs).2 < 2 ^ k := by
  have small {b : Nat} (hb : b < 2 ^ w) : b / 2 ^ (w - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hk]; exact hb
  induction xs generalizing below with
  | nil => simp [shlFrom, value, Limbs.nil, Nat.shiftRight_eq_div_pow, small hb]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := Limbs.cons.1 hx
    obtain ⟨v, n, s, t⟩ := ih hxs hx
    obtain ⟨o, e⟩ := shl_step (k := k) (x := x) hk hb
    refine ⟨?_, by simp [shlFrom, n], ?_, t⟩
    · simp only [shlFrom, value, List.length_cons, Nat.pow_succ, o]
      generalize shlFrom w k x xs = rest at *
      generalize (2 ^ w) ^ xs.length = N at *
      generalize x * 2 ^ k % 2 ^ w = r at *
      generalize x / 2 ^ (w - k) = q at *
      generalize below / 2 ^ (w - k) = b at *
      generalize 2 ^ w = β at *
      generalize 2 ^ k = K at *
      grind
    · refine Limbs.cons.2 ⟨?_, s⟩
      have : below >>> (w - k) < 2 ^ w := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
      exact Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) this

/-- **`shl_into`** puts `a·2^k` into as many limbs as `a` has and one above them. -/
theorem shl_right {w k : Nat} (hk : k < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) :
    value (2 ^ w) (shl w k xs).1 + (2 ^ w) ^ xs.length * (shl w k xs).2 = value (2 ^ w) xs * 2 ^ k
      ∧ (shl w k xs).1.length = xs.length ∧ Limbs (2 ^ w) (shl w k xs).1 ∧ (shl w k xs).2 < 2 ^ k := by
  simp only [shl]
  split
  · rename_i h; subst h; simp [hx]
  · obtain ⟨v, n, s, t⟩ := shlFrom_right (Nat.le_of_lt hk) hx (Nat.two_pow_pos w)
    exact ⟨by rw [v]; simp, n, s, t⟩

/-- `shl_mag_into`: a limb 0 for each `w` of `k`, the others shifted by the rest, and what goes above them where that isn't 0. -/
def shlMag (w : Nat) (xs : List Nat) (k : Nat) : List Nat :=
  if xs = [] then [] else
  let s := shl w (k % w) xs
  List.replicate (k / w) 0 ++ (if s.2 = 0 then s.1 else s.1 ++ [s.2])

/-- **`shl_mag` is `<<<`.** -/
theorem shlMag_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (k : Nat) :
    value (2 ^ w) (shlMag w xs k) = value (2 ^ w) xs <<< k ∧ Limbs (2 ^ w) (shlMag w xs k) := by
  simp only [shlMag]
  split
  · rename_i h; subst h; simp [value, Limbs.nil]
  · have hk := Nat.mod_lt k hw
    obtain ⟨v, n, s, t⟩ := shl_right hk hx
    have e : 2 ^ k = (2 ^ w) ^ (k / w) * 2 ^ (k % w) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    have tl : (shl w (k % w) xs).2 < 2 ^ w := Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hk))
    rw [value_append, value_zeros, List.length_replicate, Nat.zero_add, Nat.shiftLeft_eq, e]
    split
    · rename_i h
      rw [h, Nat.mul_zero, Nat.add_zero] at v
      exact ⟨by rw [v]; grind, Limbs.append.2 ⟨.zeros (Nat.two_pow_pos _) _, s⟩⟩
    · rw [value_append, n]
      simp only [value, Nat.mul_zero, Nat.add_zero]
      exact ⟨by rw [v]; grind, Limbs.append.2 ⟨.zeros (Nat.two_pow_pos _) _, Limbs.append.2 ⟨s, Limbs.cons.2 ⟨tl, .nil⟩⟩⟩⟩

/-- And without zeros above where the number has none: a long one stays in its object as it was written. -/
theorem shlMag_normal {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (nx : Normal xs) (k : Nat) : Normal (shlMag w xs k) := by
  have right := shlMag_right hw hx k
  revert right
  simp only [shlMag]
  split
  · simp [Normal]
  · rename_i e
    obtain ⟨_, n, _, _⟩ := shl_right (Nat.mod_lt k hw) hx
    split
    · intro ⟨v, s⟩
      apply Normal.of_le_value s
      rw [v, Nat.shiftLeft_eq, List.length_append, List.length_replicate, n]
      have few (q : Nat) : q + xs.length - 1 = xs.length - 1 + q := by
        have := List.length_pos_iff.2 e
        omega
      rw [few, Nat.pow_add]
      apply Nat.mul_le_mul (nx.le_value e)
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self k w)
    · intro _
      simpa [Normal, ← List.append_assoc]

/-- `shl_room`: a limb for each of the number's, and one for each `w` of `k` that's begun. -/
theorem shlMag_length {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (k : Nat) :
    (shlMag w xs k).length ≤ if xs = [] then 0 else xs.length + (k + w - 1) / w := by
  simp only [shlMag]
  split
  · simp
  · obtain ⟨_, n, _, t⟩ := shl_right (Nat.mod_lt k hw) hx
    have d := Nat.div_add_mod k w
    rw [List.length_append, List.length_replicate]
    by_cases h : k % w = 0
    · have none : (shl w (k % w) xs).2 = 0 := by simp [shl, h]
      have : k / w ≤ (k + w - 1) / w := Nat.div_le_div_right (by omega)
      simp only [none, ite_true, n]
      omega
    · have : (k + w - 1) / w = k / w + 1 := by
        have e : k + w - 1 = (k % w - 1) + w * (k / w + 1) := by rw [Nat.mul_succ]; omega
        rw [e, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by have := Nat.mod_lt k hw; omega)]; omega
      rw [this]
      split <;> simp [n] <;> omega

/-! ## To the right -/

/-- `shr_into`'s loop for a `k` above 0: `x >> k | above << (w - k)`, where `above` is the limb above `x`, of which the highest one has none. -/
def shrFrom (w k : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x >>> k]
  | x :: y :: ys => (x >>> k ||| (y <<< (w - k)) % 2 ^ w) :: shrFrom w k (y :: ys)

/-- `shr_into`. -/
def shr (w k : Nat) (xs : List Nat) : List Nat := if k = 0 then xs else shrFrom w k xs

theorem shrFrom_right {w k : Nat} (hk : k ≤ w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) :
    value (2 ^ w) (shrFrom w k xs) = value (2 ^ w) xs / 2 ^ k ∧ (shrFrom w k xs).length = xs.length ∧ Limbs (2 ^ w) (shrFrom w k xs) := by
  have e : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have small {x : Nat} (hx : x < 2 ^ w) : x >>> k < 2 ^ (w - k) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← e]; exact hx
  have less {x : Nat} (hx : x < 2 ^ w) : x >>> k < 2 ^ w :=
    Nat.lt_of_lt_of_le (small hx) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  induction xs with
  | nil => simp [shrFrom, value, Limbs.nil]
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    cases xs with
    | nil => exact ⟨by simp [shrFrom, value, Nat.shiftRight_eq_div_pow], rfl, Limbs.cons.2 ⟨less lx, .nil⟩⟩
    | cons y ys =>
      obtain ⟨v, n, s⟩ := ih lxs
      refine ⟨?_, by simp only [shrFrom, List.length_cons] at n ⊢; omega, Limbs.cons.2 ⟨?_, s⟩⟩
      · have low : (y <<< (w - k)) % 2 ^ w = 2 ^ (w - k) * (y % 2 ^ k) := by
          rw [Nat.shiftLeft_eq, e, Nat.mul_comm y, Nat.mul_mod_mul_left]
        have h1 : x >>> k ||| (y <<< (w - k)) % 2 ^ w = 2 ^ (w - k) * (y % 2 ^ k) + x / 2 ^ k := by
          rw [low, Nat.or_comm, or_eq_add (small lx), Nat.shiftRight_eq_div_pow]
        -- the limbs above `x`, of which its place takes the low `k` bits
        have h2 : value (2 ^ w) (y :: ys) % 2 ^ k = y % 2 ^ k := by
          rw [value, e, Nat.mul_comm (2 ^ (w - k)), Nat.mul_assoc, Nat.add_mul_mod_self_left]
        have h3 := Nat.mod_add_div (value (2 ^ w) (y :: ys)) (2 ^ k)
        have h4 : value (2 ^ w) (x :: y :: ys) = x + 2 ^ k * (2 ^ (w - k) * value (2 ^ w) (y :: ys)) := by
          rw [value, e, Nat.mul_comm (2 ^ (w - k)), Nat.mul_assoc]
        rw [shrFrom, value, v, h1, h4, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        rw [h2] at h3
        generalize value (2 ^ w) (y :: ys) = V at *
        generalize y % 2 ^ k = r at *
        generalize V / 2 ^ k = q at *
        generalize x / 2 ^ k = p at *
        rw [e, ← h3]
        generalize 2 ^ (w - k) = A at *
        generalize 2 ^ k = B at *
        grind
      · exact Nat.or_lt_two_pow (less lx) (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- **`shr_into`** is the quotient by `2^k`. -/
theorem shr_right {w k : Nat} (hk : k < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) :
    value (2 ^ w) (shr w k xs) = value (2 ^ w) xs / 2 ^ k ∧ (shr w k xs).length = xs.length ∧ Limbs (2 ^ w) (shr w k xs) := by
  simp only [shr]
  split
  · rename_i h; subst h; simp [hx]
  · exact shrFrom_right (Nat.le_of_lt hk) hx

/-- `shr_mag_into`: without a limb for each `w` of `k`, the others shifted by the rest. -/
def shrMag (w : Nat) (xs : List Nat) (k : Nat) : List Nat := norm (shr w (k % w) (xs.drop (k / w)))

theorem value_drop {β : Nat} {xs : List Nat} (hx : Limbs β xs) (n : Nat) : value β (xs.drop n) = value β xs / β ^ n := by
  by_cases h : n ≤ xs.length
  · have cut := value_take_drop (β := β) xs n
    have lt := value_lt (hx.take n)
    have l : (xs.take n).length = n := by simp; omega
    rw [l] at cut lt
    rw [cut, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, Nat.zero_add]
  · rw [List.drop_eq_nil_of_le (by omega), value]
    cases xs with
    | nil => simp [value]
    | cons x xs =>
      have : β ^ (x :: xs).length ≤ β ^ n := Nat.pow_le_pow_right (by have := hx x (by simp); omega) (by omega)
      exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (value_lt hx) this)).symm

/-- **`shr_mag` is `>>>`.** -/
theorem shrMag_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (k : Nat) :
    value (2 ^ w) (shrMag w xs k) = value (2 ^ w) xs >>> k ∧ Limbs (2 ^ w) (shrMag w xs k) ∧ Normal (shrMag w xs k) := by
  obtain ⟨v, _, s⟩ := shr_right (Nat.mod_lt k hw) (hx.drop (k / w))
  refine ⟨?_, s.norm, norm_normal _⟩
  rw [shrMag, value_norm, v, value_drop hx, Nat.div_div_eq_div_mul, Nat.shiftRight_eq_div_pow]
  congr 1
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

/-! ## A bit -/

/-- `bit`: of the limb that has it, and none past the last one. -/
def bit (w : Nat) (xs : List Nat) (i : Nat) : Bool :=
  match xs[i / w]? with
  | some l => l >>> (i % w) &&& 1 == 1
  | none => false

/-- A number's bits are those of its limbs. -/
theorem testBit_value {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (i : Nat) :
    (value (2 ^ w) xs).testBit i = (xs[i / w]?.getD 0).testBit (i % w) := by
  induction xs generalizing i with
  | nil => simp [value]
  | cons x xs ih =>
    obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
    rw [value, Nat.add_comm, Nat.testBit_two_pow_mul_add _ lx]
    by_cases h : i < w
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have e : i / w = (i - w) / w + 1 := by
        rw [← Nat.add_div_right _ hw, Nat.sub_add_cancel (by omega)]
      have m : i % w = (i - w) % w := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      simp only [h, ite_false]
      rw [ih lxs, e, List.getElem?_cons_succ, m]

/-- **`bit` is `Nat.testBit`.** -/
theorem bit_right {w : Nat} (hw : 0 < w) {xs : List Nat} (hx : Limbs (2 ^ w) xs) (i : Nat) : bit w xs i = (value (2 ^ w) xs).testBit i := by
  rw [testBit_value hw hx, bit]
  cases xs[i / w]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some, Nat.testBit, Nat.and_comm 1]
    have : l >>> (i % w) &&& 1 < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    generalize l >>> (i % w) &&& 1 = b at *
    match b, this with
    | 0, _ => rfl
    | 1, _ => rfl

/-! ## Bit by bit -/

/-- `and_mag_into`: as many limbs as the shorter one has, without zeros above. -/
def andMag (a b : List Nat) : List Nat := norm (List.zipWith (· &&& ·) a b)

/-- `of_both`, for an `f` that gives `x` of `x` and 0: the longer one's own limbs above those that both have. -/
def ofBoth (f : Nat → Nat → Nat) (a b : List Nat) : List Nat :=
  let (a, b) := if b.length ≤ a.length then (a, b) else (b, a)
  norm (List.zipWith f a b ++ a.drop b.length)

/-- `or_mag_into`. -/
def orMag (a b : List Nat) : List Nat := ofBoth (· ||| ·) a b
/-- `xor_mag_into`. -/
def xorMag (a b : List Nat) : List Nat := ofBoth (· ^^^ ·) a b

/-- **`and_mag` is `&&&`.** -/
theorem andMag_right {w : Nat} (hw : 0 < w) {a b : List Nat} (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) :
    value (2 ^ w) (andMag a b) = value (2 ^ w) a &&& value (2 ^ w) b ∧ Limbs (2 ^ w) (andMag a b) ∧ Normal (andMag a b) := by
  have s : Limbs (2 ^ w) (List.zipWith (· &&& ·) a b) := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    simp only [List.getElem?_zipWith] at hi
    cases h1 : a[i]? <;> cases h2 : b[i]? <;> simp only [h1, h2, Option.some.injEq, reduceCtorEq] at hi
    exact hi ▸ Nat.lt_of_le_of_lt Nat.and_le_left (ha _ (List.mem_of_getElem? h1))
  refine ⟨?_, s.norm, norm_normal _⟩
  rw [andMag, value_norm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_value hw s, testBit_value hw ha, testBit_value hw hb, List.getElem?_zipWith]
  cases a[i / w]? <;> cases b[i / w]? <;> simp

theorem ofBoth_right {w : Nat} (hw : 0 < w) {f : Nat → Nat → Nat} {g : Bool → Bool → Bool} (hf : ∀ x y i, (f x y).testBit i = g (x.testBit i) (y.testBit i))
    (lt : ∀ x y, x < 2 ^ w → y < 2 ^ w → f x y < 2 ^ w) (h0 : ∀ x, g x false = x) (hc : ∀ x y, g x y = g y x)
    {a b : List Nat} (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) :
    value (2 ^ w) (ofBoth f a b) = f (value (2 ^ w) a) (value (2 ^ w) b) ∧ Limbs (2 ^ w) (ofBoth f a b) ∧ Normal (ofBoth f a b) := by
  have one {a b : List Nat} (h : b.length ≤ a.length) (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) :
      value (2 ^ w) (norm (List.zipWith f a b ++ a.drop b.length)) = f (value (2 ^ w) a) (value (2 ^ w) b)
        ∧ Limbs (2 ^ w) (norm (List.zipWith f a b ++ a.drop b.length)) := by
    have at_i (i : Nat) : (List.zipWith f a b ++ a.drop b.length)[i]? = match a[i]?, b[i]? with
        | some x, some y => some (f x y)
        | x, _ => x := by
      by_cases hi : i < b.length
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_zipWith]
        have : i < a.length := by omega
        simp [hi, this]
      · rw [List.getElem?_append_right (by simp; omega)]
        have l : (List.zipWith f a b).length = b.length := by simp; omega
        rw [l, List.getElem?_drop, show b.length + (i - b.length) = i by omega, List.getElem?_eq_none (l := b) (by omega)]
        cases a[i]? <;> rfl
    have s : Limbs (2 ^ w) (List.zipWith f a b ++ a.drop b.length) := by
      intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      rw [at_i] at hi
      cases h1 : a[i]? <;> cases h2 : b[i]? <;> simp only [h1, h2, Option.some.injEq, reduceCtorEq] at hi
      · exact hi ▸ ha _ (List.mem_of_getElem? h1)
      · exact hi ▸ lt _ _ (ha _ (List.mem_of_getElem? h1)) (hb _ (List.mem_of_getElem? h2))
    refine ⟨?_, s.norm⟩
    rw [value_norm]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hf, testBit_value hw s, testBit_value hw ha, testBit_value hw hb, at_i]
    cases h1 : a[i / w]? <;> cases h2 : b[i / w]?
    · simp [h0]
    · rw [List.getElem?_eq_none_iff] at h1
      have := (List.getElem?_eq_some_iff.1 h2).1
      omega
    · simp [h0]
    · simp [hf]
  simp only [ofBoth]
  by_cases h : b.length ≤ a.length
  · simp only [h, ite_true]
    exact ⟨(one h ha hb).1, (one h ha hb).2, norm_normal _⟩
  · simp only [h, ite_false]
    refine ⟨?_, (one (by omega) hb ha).2, norm_normal _⟩
    rw [(one (by omega) hb ha).1]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hf, hf, hc]

/-- **`or_mag` is `|||`.** -/
theorem orMag_right {w : Nat} (hw : 0 < w) {a b : List Nat} (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) :
    value (2 ^ w) (orMag a b) = value (2 ^ w) a ||| value (2 ^ w) b ∧ Limbs (2 ^ w) (orMag a b) ∧ Normal (orMag a b) :=
  ofBoth_right hw (g := (· || ·)) (fun _ _ _ => Nat.testBit_or ..) (fun _ _ => Nat.or_lt_two_pow) Bool.or_false Bool.or_comm ha hb

/-- **`xor_mag` is `^^^`.** -/
theorem xorMag_right {w : Nat} (hw : 0 < w) {a b : List Nat} (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) :
    value (2 ^ w) (xorMag a b) = value (2 ^ w) a ^^^ value (2 ^ w) b ∧ Limbs (2 ^ w) (xorMag a b) ∧ Normal (xorMag a b) :=
  ofBoth_right hw (g := (· ^^ ·)) (fun _ _ _ => Nat.testBit_xor ..) (fun _ _ => Nat.xor_lt_two_pow) Bool.xor_false Bool.xor_comm ha hb

/-! ## The order -/

/-- `cmp_mag`'s loop, on the limbs from the highest one down: the first two that differ decide. -/
def cmpDown : List Nat → List Nat → Ordering
  | x :: xs, y :: ys => if x ≠ y then compare x y else cmpDown xs ys
  | _, _ => .eq

/-- `cmp_mag`: the longer one is the larger one, for numbers without zeros above. -/
def cmpMag (a b : List Nat) : Ordering :=
  if a.length ≠ b.length then compare a.length b.length else cmpDown a.reverse b.reverse

theorem cmpDown_right {β : Nat} {xs ys : List Nat} (h : xs.length = ys.length) (hx : Limbs β xs) (hy : Limbs β ys) :
    cmpDown xs ys = compare (value β xs.reverse) (value β ys.reverse) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [cmpDown, value]
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨lx, lxs⟩ := Limbs.cons.1 hx
      obtain ⟨ly, lys⟩ := Limbs.cons.1 hy
      have hl : xs.length = ys.length := by simpa using h
      have vx := value_lt (β := β) (xs := xs.reverse) (fun z hz => lxs z (by simpa using hz))
      have vy := value_lt (β := β) (xs := ys.reverse) (fun z hz => lys z (by simpa using hz))
      simp only [cmpDown, List.reverse_cons, value_append, value, Nat.mul_zero, Nat.add_zero, List.length_reverse] at *
      rw [ih hl lxs lys]
      rw [hl] at vx ⊢
      generalize β ^ ys.length = N at *
      generalize value β xs.reverse = X at *
      generalize value β ys.reverse = Y at *
      split
      · rename_i ne
        rcases Nat.lt_or_gt_of_ne ne with lt | gt
        · have : N * (x + 1) ≤ N * y := Nat.mul_le_mul_left _ lt
          rw [Nat.mul_succ] at this
          rw [Nat.compare_eq_lt.2 lt, Nat.compare_eq_lt.2 (by omega)]
        · have : N * (y + 1) ≤ N * x := Nat.mul_le_mul_left _ gt
          rw [Nat.mul_succ] at this
          rw [Nat.compare_eq_gt.2 gt, Nat.compare_eq_gt.2 (by omega)]
      · rename_i eq
        have eq : x = y := Decidable.of_not_not eq
        subst eq
        rcases Nat.lt_trichotomy X Y with l | e | g
        · rw [Nat.compare_eq_lt.2 l, Nat.compare_eq_lt.2 (by omega)]
        · subst e; simp
        · rw [Nat.compare_eq_gt.2 g, Nat.compare_eq_gt.2 (by omega)]

/-- **`cmp_mag` is the order,** of numbers without zeros above. -/
theorem cmpMag_right {β : Nat} (hβ : 0 < β) {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) (na : Normal a) (nb : Normal b) :
    cmpMag a b = compare (value β a) (value β b) := by
  have longer {a b : List Nat} (h : a.length < b.length) (ha : Limbs β a) (nb : Normal b) : value β a < value β b := by
    have h1 := value_lt ha
    have h2 := nb.le_value (β := β) (by intro e; simp [e] at h)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right hβ (by omega))) h2
  simp only [cmpMag]
  split
  · rename_i ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · rw [Nat.compare_eq_lt.2 lt, Nat.compare_eq_lt.2 (longer lt ha nb)]
    · rw [Nat.compare_eq_gt.2 gt, Nat.compare_eq_gt.2 (longer gt hb na)]
  · rename_i eq
    have eq : a.length = b.length := Decidable.of_not_not eq
    rw [cmpDown_right (β := β) (by simpa using eq) (fun z hz => ha z (by simpa using hz)) (fun z hz => hb z (by simpa using hz)), List.reverse_reverse, List.reverse_reverse]

end BigNumbers
