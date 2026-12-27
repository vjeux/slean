import BigNumbers.Quotients
import BigNumbers.Gcd
import BigNumbers.Signs

/-!
# Exact quotients

A multiple of a number is divided by it from the lowest limb up: with the inverse of the divisor's lowest limb, an odd one, each limb of the quotient is known
as soon as those below it are, and no estimate has to be put right (`fromBelow_right`; T. Jebelean, "An algorithm for exact division", 1993). The higher
limbs are found from the highest ones, and the limb that both find says whether they are one too many (`exactMag_right`: the quotient of any multiple, however
many limbs are found from below).

| here | in the code | as read |
|---|---|---|
| `oddInverse` | `engines/slean-base/src/mag/div.rs` `odd_inverse` | `8351106d` |
| `belowRows`, `fromBelow` | `engines/slean-base/src/mag/div.rs` `from_below` | `8155610e` |
| `belowPairs`, `belowOnes`, `aboveOnes`, `belowByLimb` | `engines/slean-base/src/mag/div.rs` `from_below_by_limb` | `d31cd78e` |
| `exactRemLimb` | `engines/slean-base/src/mag/div.rs` `exact_rem_limb` | `ed603df3` |
| `below`, any | `engines/slean-base/src/mag/div.rs` `below` | `5c12742a` |
| `exactMag` | `engines/slean-base/src/mag/div.rs` `exact_mag_into` | `0b77880c` |
| two words or 128 bits: `WideInts.right_mag`; else `exactMag`; 0 by 0 | `engines/slean-rt/src/nat.rs` `big_div_exact` | `34e8013c` |
| `exactMag`, `int_exact_right` | `engines/slean-rt/src/nat.rs` `int_big_div_exact` | `20aa514f` |
-/

namespace BigNumbers

/-! ## The inverse of an odd word -/

/-- `odd_inverse`'s rounds: `x` and how far it's off, `y = 1 - x·d`. -/
def oddRounds (β : Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | n + 1, x, y => oddRounds β n (x * ((y + 1) % β) % β) (y * y % β)

/-- `odd_inverse`. -/
def oddInverse (β d : Nat) : Nat := oddRounds β 5 d ((1 + β - d * d % β) % β)

theorem oddRounds_right {w d : Nat} (n k x y : Nat) (e : ∃ c : Int, (y : Int) = 1 - x * d + 2 ^ w * c) (hy : 2 ^ min k w ∣ y) (enough : w ≤ k * 2 ^ n)
    (lt : x < 2 ^ w) :
    (∃ c : Int, (oddRounds (2 ^ w) n x y * d : Int) = 1 + 2 ^ w * c) ∧ oddRounds (2 ^ w) n x y < 2 ^ w := by
  induction n generalizing k x y with
  | zero =>
    obtain ⟨c, e⟩ := e
    rw [Nat.pow_zero, Nat.mul_one] at enough
    obtain ⟨z, hz⟩ := (Nat.min_eq_right enough ▸ hy : 2 ^ w ∣ y)
    refine ⟨⟨c - z, ?_⟩, lt⟩
    have hz : (y : Int) = 2 ^ w * z := by exact_mod_cast hz
    simp only [oddRounds]
    grind
  | succ n ih =>
    have pos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [oddRounds]
    refine ih (2 * k) _ _ ?_ ?_ (by rw [Nat.pow_succ] at enough; grind) (Nat.mod_lt _ pos)
    · obtain ⟨c, e⟩ := e
      have m1 := Nat.div_add_mod (y + 1) (2 ^ w)
      have m2 := Nat.div_add_mod (x * ((y + 1) % 2 ^ w)) (2 ^ w)
      have m3 := Nat.div_add_mod (y * y) (2 ^ w)
      generalize (y + 1) / 2 ^ w = q1 at *
      generalize (y + 1) % 2 ^ w = r1 at *
      generalize (x * r1) / 2 ^ w = q2 at *
      generalize (x * r1) % 2 ^ w = r2 at *
      generalize (y * y) / 2 ^ w = q3 at *
      generalize (y * y) % 2 ^ w = r3 at *
      have m1 : (2 ^ w * q1 + r1 : Int) = y + 1 := by exact_mod_cast m1
      have m2 : (2 ^ w * q2 + r2 : Int) = x * r1 := by exact_mod_cast m2
      have m3 : (2 ^ w * q3 + r3 : Int) = y * y := by exact_mod_cast m3
      -- `1 - x·(1 + y)·d = 1 - (1 - y)·(1 + y) = y²`
      refine ⟨-q3 - q2 * d - x * d * q1 + c * (1 + y), ?_⟩
      have r1e : (r1 : Int) = y + 1 - 2 ^ w * q1 := by omega
      have r2e : (r2 : Int) = x * (y + 1 - 2 ^ w * q1) - 2 ^ w * q2 := by rw [← r1e]; omega
      have r3e : (r3 : Int) = y * y - 2 ^ w * q3 := by omega
      have xd : (x * d : Int) = 1 - y + 2 ^ w * c := by omega
      rw [r2e, r3e]
      grind
    · have h1 : 2 ^ min (2 * k) w ∣ y * y := by
        obtain ⟨z, hz⟩ := hy
        have : 2 ^ min (2 * k) w ∣ 2 ^ min k w * 2 ^ min k w := by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
        exact Nat.dvd_trans this ⟨z * z, by rw [hz]; grind⟩
      exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _))).2 h1

/-- **`odd_inverse`** is the inverse modulo `β`: five rounds are enough for up to 96 bits. -/
theorem oddInverse_right {w d : Nat} (hw : w ≤ 96) (odd : d % 2 = 1) (lt : d < 2 ^ w) :
    (∃ c : Int, (oddInverse (2 ^ w) d * d : Int) = 1 + 2 ^ w * c) ∧ oddInverse (2 ^ w) d < 2 ^ w := by
  have pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hm := Nat.mod_lt (d * d) pos
  obtain ⟨c, e⟩ := sub_mod (n := 2 ^ w) (a := 1) (b := d * d % 2 ^ w) (by omega)
  have m := Nat.div_add_mod (d * d) (2 ^ w)
  refine oddRounds_right 5 3 d _ ⟨c + (d * d / 2 ^ w : Nat), ?_⟩ ?_ (by omega) lt
  · rw [e]
    have m : ((2 ^ w * (d * d / 2 ^ w) : Nat) : Int) + (d * d % 2 ^ w : Nat) = d * d := by exact_mod_cast m
    push_cast at m ⊢
    grind
  · -- the square of an odd number is one more than a multiple of 8
    have sq : 2 ^ 3 ∣ d * d - 1 := by
      obtain ⟨h, rfl⟩ : ∃ h, d = 2 * h + 1 := ⟨d / 2, by omega⟩
      have : h % 2 = 0 ∨ h % 2 = 1 := by omega
      rcases this with g | g
      · obtain ⟨j, rfl⟩ : ∃ j, h = 2 * j := ⟨h / 2, by omega⟩
        exact ⟨2 * j * j + j, by grind⟩
      · obtain ⟨j, rfl⟩ : ∃ j, h = 2 * j + 1 := ⟨h / 2, by omega⟩
        exact ⟨2 * j * j + 3 * j + 1, by grind⟩
    have one : 1 ≤ d * d := Nat.mul_pos (by omega) (by omega)
    have dm : 2 ^ min 3 w ∣ 2 ^ w := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
    refine (Nat.dvd_mod_iff dm).2 ?_
    obtain ⟨a, ha⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left 3 w)) sq
    obtain ⟨b, hb⟩ := dm
    have x : 1 + 2 ^ w - d * d % 2 ^ w + 2 ^ min 3 w * a = 2 ^ min 3 w * (b * (1 + d * d / 2 ^ w)) := by
      rw [← ha, ← Nat.mul_assoc, ← hb, Nat.mul_add, Nat.mul_one]
      omega
    exact (Nat.dvd_add_left ⟨a, rfl⟩).1 ⟨_, x⟩

/-! ## From the lowest limb up -/

/-- What an odd number times two numbers has alike is alike in both. -/
theorem odd_cancel {n a b D : Nat} (odd : D % 2 = 1) (h : ∃ c : Int, (a * D : Int) = b * D + 2 ^ n * c) (ha : a < 2 ^ n) : a = b % 2 ^ n := by
  obtain ⟨c, h⟩ := h
  have cop : Nat.Coprime (2 ^ n) D := by
    refine Nat.Coprime.pow_left n ?_
    rw [Nat.Coprime, Nat.gcd_rec, odd, Nat.gcd_one_left]
  have d : (2 ^ n : Nat) ∣ ((a : Int) - b).natAbs * D := by
    have : ((2 ^ n : Nat) : Int) ∣ ((a : Int) - b) * D := ⟨c, by push_cast; grind⟩
    have := Int.natAbs_dvd_natAbs.2 this
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  obtain ⟨z, hz⟩ := cop.dvd_of_dvd_mul_right d
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [← Nat.mod_eq_of_lt ha]
  rcases Nat.le_total a b with g | g
  · have : b = a + 2 ^ n * z := by omega
    rw [this, Nat.add_mul_mod_self_left]
  · have : a = b + 2 ^ n * z := by omega
    rw [this, Nat.add_mul_mod_self_left]

/-- `from_below`'s loop: `q` is what's left from limb `i` on, `n` limbs of it, `d` the divisor and `v` the inverse of its lowest limb. The next limb `x` of the
quotient is the lowest one of `q` times `v`; a row of `x·d` is taken from `q`, as far as it goes, and `borrow` is what the row before took from the limb
above that. -/
def belowRows (β v : Nat) (d : List Nat) : (n : Nat) → (q : List Nat) → (borrow : Bool) → List Nat
  | 0, _, _ => []
  | n + 1, q, borrow =>
    let x := q.headD 0 * v % β
    let s := subMul β (q.take d.length) (d.take q.length) x
    match q.drop d.length with
    | [] => x :: belowRows β v d n s.1.tail borrow
    | y :: ys =>
      let t := borrowingSub β y s.2 borrow
      x :: belowRows β v d n (s.1.tail ++ t.1 :: ys) t.2

/-- `from_below`: `q/d` modulo `β^k`, for the `k` limbs of `q`. -/
def fromBelow (β : Nat) (q d : List Nat) : List Nat := belowRows β (oddInverse β (d.headD 0)) d q.length q false

theorem value_head {β : Nat} {xs : List Nat} (h : xs ≠ []) : value β xs = xs.headD 0 + β * value β xs.tail := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => rfl

theorem lowest_zero {β N q0 qt qd d0 dt dd x qx v c s0 st u : Int} (ex : x = q0 * v - β * qx) (hv : v * d0 = 1 + β * c)
    (e : s0 = q0 + β * qt - β * N * qd + β * N * u - β * st - (d0 + β * dt - β * N * dd) * x) :
    s0 = β * (qt - N * qd + N * u - st - dt * x + N * dd * x + d0 * qx - q0 * c) := by
  have k : d0 * x = q0 * (1 + β * c) - β * d0 * qx := by rw [ex, ← hv]; grind
  have m : (d0 + β * dt - β * N * dd) * x = d0 * x + β * dt * x - β * N * dd * x := by grind
  rw [e, m, k]
  grind

theorem rows_last {β N M st dt D x q u dd r c b P : Int} (sv : β * st + dt * x = q + N * u) (dx : D * x = dt * x + N * dd * x)
    (e : r * D = st - N * M * b + P * c) (p : N = P * β) :
    (x + β * r) * D = q - N * M * b + N * (c + u + dd * x + (1 - β) * (M * b)) := by
  have : (x + β * r) * D = D * x + β * (r * D) := by grind
  rw [this, dx, e]
  grind

theorem rows_step {β N st D x qt q u y ys t0 t1 r c b P P1 : Int} (sv : β * st + D * x = qt + β * N * u) (cut : q = qt + β * N * (y + β * ys))
    (te : t0 + u + b = y + β * t1) (e : r * D = st + N * (t0 + β * ys) - β * N * t1 + P * c) (p : P1 = P * β) :
    (x + β * r) * D = q - β * N * b + P1 * c := by
  have : (x + β * r) * D = D * x + β * (r * D) := by grind
  have t : t0 = y + β * t1 - u - b := by omega
  rw [this, e, cut, t]
  grind

theorem belowRows_right {β v : Nat} {d : List Nat} (hd : Limbs β d) (d0 : d ≠ []) (hv : ∃ c : Int, (v * d.headD 0 : Int) = 1 + β * c) (n : Nat) {q : List Nat}
    (hq : Limbs β q) (l : q.length = n) (borrow : Bool) :
    (∃ c : Int, (value β (belowRows β v d n q borrow) * value β d : Int) = value β q - β ^ d.length * borrow.toNat + β ^ n * c)
      ∧ (belowRows β v d n q borrow).length = n ∧ Limbs β (belowRows β v d n q borrow) := by
  induction n generalizing q borrow with
  | zero =>
    have : q = [] := List.eq_nil_of_length_eq_zero l
    subst this
    exact ⟨⟨β ^ d.length * borrow.toNat, by simp [belowRows, value]; omega⟩, rfl, Limbs.nil⟩
  | succ n ih =>
    have q0 : q ≠ [] := by intro z; rw [z] at l; simp at l
    have hβ : 0 < β := by
      cases d with
      | nil => exact absurd rfl d0
      | cons y d => have := (Limbs.cons.1 hd).1; omega
    have dl : 0 < d.length := List.length_pos_iff.2 d0
    have hx := Nat.mod_lt (q.headD 0 * v) hβ
    have mx := Nat.div_add_mod (q.headD 0 * v) β
    simp only [belowRows]
    generalize hX : q.headD 0 * v % β = x at *
    generalize q.headD 0 * v / β = qx at *
    -- the row
    have l1 : (q.take d.length).length = min d.length (n + 1) := by rw [List.length_take, l]
    have l2 : (d.take q.length).length = min d.length (n + 1) := by rw [List.length_take, l, Nat.min_comm]
    obtain ⟨sv, sl, sm, su⟩ := subMul_right hx (l1.trans l2.symm) (hq.take _) (hd.take _)
    have s0 : (subMul β (q.take d.length) (d.take q.length) x).1 ≠ [] := by
      intro z; rw [z, l1] at sl; simp at sl; omega
    have qcut := value_take_drop (β := β) q d.length
    have dcut := value_take_drop (β := β) d q.length
    generalize subMul β (q.take d.length) (d.take q.length) x = s at *
    rw [l1] at sv sl qcut
    rw [l2] at dcut
    have sh := value_head (β := β) s0
    have qh := value_head (β := β) q0
    have dh := value_head (β := β) d0
    -- its lowest limb is 0
    have zero : s.1.headD 0 = 0 := by
      obtain ⟨c, hv⟩ := hv
      have small : s.1.headD 0 < β := by
        cases h : s.1 with
        | nil => exact absurd h s0
        | cons y ys => rw [h] at sm; exact (Limbs.cons.1 sm).1
      have m : 0 < min d.length (n + 1) := by omega
      have pow : β ^ min d.length (n + 1) = β * β ^ (min d.length (n + 1) - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [pow] at sv qcut dcut
      have dv : ∃ c : Int, (s.1.headD 0 : Int) = β * c := by
        have sv' : (value β s.1 + value β (d.take q.length) * x : Int) = value β (q.take d.length) + β * β ^ (min d.length (n + 1) - 1) * s.2 := by exact_mod_cast sv
        have sh' : (value β s.1 : Int) = s.1.headD 0 + β * value β s.1.tail := by exact_mod_cast sh
        have qh' : (value β q : Int) = q.headD 0 + β * value β q.tail := by exact_mod_cast qh
        have dh' : (value β d : Int) = d.headD 0 + β * value β d.tail := by exact_mod_cast dh
        have qcut' : (value β q : Int) = value β (q.take d.length) + β * β ^ (min d.length (n + 1) - 1) * value β (q.drop d.length) := by exact_mod_cast qcut
        have dcut' : (value β d : Int) = value β (d.take q.length) + β * β ^ (min d.length (n + 1) - 1) * value β (d.drop q.length) := by exact_mod_cast dcut
        have mx' : (β * qx + x : Int) = q.headD 0 * v := by exact_mod_cast mx
        have ex : (x : Int) = q.headD 0 * v - β * qx := by omega
        have e1 : (value β (q.take d.length) : Int) = q.headD 0 + β * value β q.tail - β * β ^ (min d.length (n + 1) - 1) * value β (q.drop d.length) := by omega
        have e2 : (value β (d.take q.length) : Int) = d.headD 0 + β * value β d.tail - β * β ^ (min d.length (n + 1) - 1) * value β (d.drop q.length) := by omega
        have e3 : (s.1.headD 0 : Int) = value β (q.take d.length) + β * β ^ (min d.length (n + 1) - 1) * s.2 - β * value β s.1.tail - value β (d.take q.length) * x := by omega
        rw [e1, e2] at e3
        generalize (β : Int) ^ (min d.length (n + 1) - 1) = N at *
        generalize (value β (q.drop d.length) : Int) = qd at *
        generalize (value β (d.drop q.length) : Int) = dd at *
        generalize (value β q.tail : Int) = qt at *
        generalize (value β d.tail : Int) = dt at *
        generalize (value β s.1.tail : Int) = st at *
        generalize (q.headD 0 : Int) = qh0 at *
        generalize (d.headD 0 : Int) = dh0 at *
        -- the lowest limb of `q`, less that of `d` times its inverse times the same
        exact ⟨_, lowest_zero ex hv e3⟩
      obtain ⟨c, dv⟩ := dv
      have c1 : c < 1 := by
        apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega); omega
      have c2 : -1 < c := by
        apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega); omega
      have : c = 0 := by omega
      subst this; omega
    rw [zero, Nat.zero_add] at sh
    have tl : s.1.tail.length = min d.length (n + 1) - 1 := by rw [List.length_tail, sl]
    have tm : Limbs β s.1.tail := fun y hy => sm y (List.mem_of_mem_tail hy)
    split
    · -- the row goes as far as the number does
      rename_i h
      have le : n + 1 ≤ d.length := by
        have := congrArg List.length h
        rw [List.length_drop, l] at this; simp at this; omega
      have m : min d.length (n + 1) = n + 1 := by omega
      rw [m] at sv tl qcut dcut
      obtain ⟨⟨c, e⟩, l3, m3⟩ := ih (borrow := borrow) tm (by omega)
      generalize belowRows β v d n s.1.tail borrow = r at *
      refine ⟨?_, by simp [l3], Limbs.cons.2 ⟨hx, m3⟩⟩
      rw [h] at qcut
      simp only [value, Nat.mul_zero, Nat.add_zero] at qcut
      rw [← qcut, sh] at sv
      have far : (β : Int) ^ d.length = β ^ (n + 1) * β ^ (d.length - (n + 1)) := by rw [← Int.pow_add]; congr 1; omega
      have sv' : (β * value β s.1.tail + value β (d.take q.length) * x : Int) = value β q + β ^ (n + 1) * s.2 := by exact_mod_cast sv
      have dcut' : (value β d : Int) = value β (d.take q.length) + β ^ (n + 1) * value β (d.drop q.length) := by exact_mod_cast dcut
      have dx : (value β d : Int) * x = value β (d.take q.length) * x + β ^ (n + 1) * value β (d.drop q.length) * x := by rw [dcut']; grind
      refine ⟨c + s.2 + value β (d.drop q.length) * x + (1 - β) * (β ^ (d.length - (n + 1)) * borrow.toNat), ?_⟩
      simp only [value]
      push_cast
      rw [far] at e ⊢
      exact rows_last sv' dx e (Int.pow_succ _ _)
    · -- the limb above it
      rename_i y ys h
      have le : d.length ≤ n := by
        have := congrArg List.length h
        rw [List.length_drop, l, List.length_cons] at this; omega
      have ly : ys.length = n - d.length := by
        have := congrArg List.length h
        rw [List.length_drop, l, List.length_cons] at this; omega
      have m : min d.length (n + 1) = d.length := by omega
      have whole : d.take q.length = d := List.take_of_length_le (by omega)
      rw [m] at sv tl qcut
      rw [whole] at sv
      rw [h] at qcut
      have my : Limbs β (y :: ys) := h ▸ hq.drop _
      obtain ⟨hy, mys⟩ := Limbs.cons.1 my
      obtain ⟨te, tt⟩ := sub_step borrow hy su
      generalize borrowingSub β y s.2 borrow = t at *
      obtain ⟨⟨c, e⟩, l3, m3⟩ := ih (q := s.1.tail ++ t.1 :: ys) (borrow := t.2) (Limbs.append.2 ⟨tm, Limbs.cons.2 ⟨tt, mys⟩⟩) (by simp [ly, sl, m]; omega)
      generalize belowRows β v d n (s.1.tail ++ t.1 :: ys) t.2 = r at *
      refine ⟨⟨c, ?_⟩, by simp [l3], Limbs.cons.2 ⟨hx, m3⟩⟩
      rw [value_append, tl] at e
      have pow : (β : Int) ^ d.length = β * β ^ (d.length - 1) := by rw [← Int.pow_succ']; congr 1; omega
      have sv' : (β * value β s.1.tail + value β d * x : Int) = value β (q.take d.length) + β ^ d.length * s.2 := by rw [sh] at sv; exact_mod_cast sv
      have qcut' : (value β q : Int) = value β (q.take d.length) + β ^ d.length * (y + β * value β ys) := by simp only [value] at qcut; exact_mod_cast qcut
      have te' : (t.1 + s.2 + borrow.toNat : Int) = y + β * t.2.toNat := by exact_mod_cast te
      simp only [value] at e ⊢
      push_cast at e ⊢
      rw [pow] at sv' qcut' e ⊢
      exact rows_step sv' qcut' te' e (Int.pow_succ _ _)

/-- **`from_below`** divides modulo `β^k`: `r·d = q` there. -/
theorem fromBelow_right {w : Nat} (hw : w ≤ 96) {q d : List Nat} (hq : Limbs (2 ^ w) q) (hd : Limbs (2 ^ w) d) (d0 : d ≠ []) (odd : d.headD 0 % 2 = 1) :
    (∃ c : Int, (value (2 ^ w) (fromBelow (2 ^ w) q d) * value (2 ^ w) d : Int) = value (2 ^ w) q + (2 ^ w) ^ q.length * c)
      ∧ (fromBelow (2 ^ w) q d).length = q.length ∧ Limbs (2 ^ w) (fromBelow (2 ^ w) q d) := by
  have lt : d.headD 0 < 2 ^ w := by
    cases d with
    | nil => exact absurd rfl d0
    | cons y d => exact (Limbs.cons.1 hd).1
  obtain ⟨⟨c, i⟩, _⟩ := oddInverse_right hw odd lt
  obtain ⟨⟨c, e⟩, l, m⟩ := belowRows_right hd d0 ⟨c, by push_cast; exact i⟩ q.length hq rfl false
  exact ⟨⟨c, by simp only [fromBelow]; rw [e]; simp⟩, l, m⟩

/-! ## By one limb -/

/-- `from_below_by_limb`'s loop over single limbs; `above` is what the quotient so far, times `d`, has above the limbs that it's the quotient of. -/
def belowOnes (β d v : Nat) : (a : List Nat) → (above : Nat) → List Nat
  | [], _ => []
  | a :: as, above =>
    let x := (a + β - above) % β * v % β
    let t := x * d
    x :: belowOnes β d v as (t / β + (decide (a < t % β)).toNat)

/-- Its loop over pairs of limbs, with the inverse `v` modulo `β²`. -/
def belowPairs (β d v : Nat) : (pairs : Nat) → (a : List Nat) → (above : Nat) → List Nat × Nat
  | n + 1, a0 :: a1 :: as, above =>
    let x := ((a1 * β + a0) * v % (β * β) + β * β - v * above % (β * β)) % (β * β)
    let t := x / β * d
    let more := belowPairs β d v n as (t / β + (decide (a1 < t % β)).toNat)
    (x % β :: x / β :: more.1, more.2)
  | _, _, above => ([], above)

/-- `from_below_by_limb`: so many pairs first. -/
def belowByLimb (β pairs : Nat) (a : List Nat) (d : Nat) : List Nat :=
  let v := oddInverse β d
  let s := belowPairs β d (v * ((2 + β * β - v * d % (β * β)) % (β * β)) % (β * β)) pairs a 0
  s.1 ++ belowOnes β d v (a.drop (2 * pairs)) s.2

/-- What goes above two limbs' sum whose lowest limb is known. -/
theorem carry_known {β a low c : Nat} (hl : low < β) (hc : c < β) (ha : a < β) (h : ∃ k : Int, (low + c : Int) = a + β * k) :
    low + c = a + β * (decide (a < low)).toNat := by
  obtain ⟨k, h⟩ := h
  have k1 : k < 2 := by
    apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega); omega
  have k2 : -1 < k := by
    apply Int.lt_of_mul_lt_mul_left (a := (β : Int)) _ (by omega); omega
  have : k = 0 ∨ k = 1 := by omega
  by_cases g : a < low
  · simp only [g, decide_true, Bool.toNat_true]
    rcases this with rfl | rfl <;> omega
  · simp only [g, decide_false, Bool.toNat_false]
    rcases this with rfl | rfl <;> omega

theorem belowOnes_right {β d v : Nat} (hd : d < β) (hv : ∃ c : Int, (v * d : Int) = 1 + β * c) (a : List Nat) (ha : Limbs β a) (above : Nat) (h : above < d) :
    (∃ e, value β (belowOnes β d v a above) * d + above = value β a + β ^ a.length * e) ∧ (belowOnes β d v a above).length = a.length
      ∧ Limbs β (belowOnes β d v a above) := by
  have hβ : 0 < β := by omega
  induction a generalizing above with
  | nil => exact ⟨⟨above, by simp [belowOnes, value]⟩, rfl, Limbs.nil⟩
  | cons a as ih =>
    obtain ⟨la, las⟩ := Limbs.cons.1 ha
    simp only [belowOnes]
    obtain ⟨c1, e1⟩ := sub_mod (n := β) (a := a) (b := above) (by omega)
    have hx := Nat.mod_lt ((a + β - above) % β * v) hβ
    have mx := Nat.div_add_mod ((a + β - above) % β * v) β
    generalize (a + β - above) % β = y at *
    generalize y * v % β = x at *
    generalize y * v / β = qx at *
    have mt := Nat.div_add_mod (x * d) β
    have lt := Nat.mod_lt (x * d) hβ
    generalize ht : x * d = t at *
    generalize t / β = up at *
    generalize t % β = low at *
    have carry := carry_known lt (show above < β by omega) la (by
      obtain ⟨c, hv⟩ := hv
      have mx' : (β * qx + x : Int) = y * v := by exact_mod_cast mx
      have mt' : (β * up + low : Int) = x * d := by rw [← ht] at mt; exact_mod_cast mt
      have ex : (x : Int) = y * v - β * qx := by omega
      refine ⟨c1 + y * c - qx * d - up, ?_⟩
      have k : (x * d : Int) = y * (1 + β * c) - β * qx * d := by rw [ex, ← hv]; grind
      have : (low : Int) = y * (1 + β * c) - β * qx * d - β * up := by omega
      rw [this, e1]; grind)
    generalize (decide (a < low)).toNat = b at *
    have small : up + b < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := β)
      have : x * d + d ≤ β * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
      rw [ht] at this
      rw [Nat.mul_add]; omega
    obtain ⟨⟨e, h1⟩, h2, h3⟩ := ih las (up + b) small
    generalize belowOnes β d v as (up + b) = r at *
    refine ⟨⟨e, ?_⟩, by simp [h2], Limbs.cons.2 ⟨hx, h3⟩⟩
    simp only [value, List.length_cons, Nat.pow_succ]
    have : (x + β * value β r) * d + above = a + β * (value β r * d + (up + b)) := by
      have : (x + β * value β r) * d = t + β * (value β r * d) := by rw [← ht]; grind
      rw [this, Nat.mul_add, Nat.mul_add]; omega
    rw [this, h1]; grind

/-- One of the loop's pairs: the two limbs of the quotient, and what goes above them. -/
theorem pair_right {β d v a0 a1 above : Nat} (hd : d < β) (hv : ∃ c : Int, (v * d : Int) = 1 + β * β * c) (h0 : a0 < β) (h1 : a1 < β) (h : above < d) :
    let x := ((a1 * β + a0) * v % (β * β) + β * β - v * above % (β * β)) % (β * β)
    let t := x / β * d
    x * d + above = a1 * β + a0 + β * β * (t / β + (decide (a1 < t % β)).toNat) ∧ t / β + (decide (a1 < t % β)).toNat < d ∧ x < β * β := by
  have hβ : 0 < β := by omega
  have hββ : 0 < β * β := Nat.mul_pos hβ hβ
  have m1 := Nat.div_add_mod ((a1 * β + a0) * v) (β * β)
  have l1 := Nat.mod_lt ((a1 * β + a0) * v) hββ
  have m2 := Nat.div_add_mod (v * above) (β * β)
  have l2 := Nat.mod_lt (v * above) hββ
  obtain ⟨c1, e1⟩ := sub_mod (n := β * β) (a := (a1 * β + a0) * v % (β * β)) (b := v * above % (β * β)) (by omega)
  have hx := Nat.mod_lt ((a1 * β + a0) * v % (β * β) + β * β - v * above % (β * β)) hββ
  simp only
  generalize ((a1 * β + a0) * v % (β * β) + β * β - v * above % (β * β)) % (β * β) = x at *
  -- `x·d` is the two limbs without what's above, modulo `β²`
  obtain ⟨k, hk⟩ : ∃ k : Int, (x * d + above : Int) = a1 * β + a0 + β * β * k := by
    obtain ⟨c, hv⟩ := hv
    generalize (a1 * β + a0) * v / (β * β) = q1 at *
    generalize (a1 * β + a0) * v % (β * β) = r1 at *
    generalize v * above / (β * β) = q2 at *
    generalize v * above % (β * β) = r2 at *
    have m1 : (β * β * q1 + r1 : Int) = (a1 * β + a0) * v := by exact_mod_cast m1
    have m2 : (β * β * q2 + r2 : Int) = v * above := by exact_mod_cast m2
    push_cast at e1
    refine ⟨((a1 * β + a0) - above) * c - q1 * d + q2 * d + c1 * d, ?_⟩
    have ex : (x : Int) = (a1 * β + a0) * v - β * β * q1 - (v * above - β * β * q2) + β * β * c1 := by omega
    have : (x * d : Int) = ((a1 * β + a0) - above) * (v * d) - β * β * q1 * d + β * β * q2 * d + β * β * c1 * d := by rw [ex]; grind
    rw [this, hv]; grind
  -- its lower limb, times `d`, and what's above
  have mx := Nat.div_add_mod x β
  have lx := Nat.mod_lt x hβ
  have hx1 : x / β < β := by rw [Nat.div_lt_iff_lt_mul hβ]; exact hx
  generalize x / β = x1 at *
  generalize x % β = x0 at *
  have mt := Nat.div_add_mod (x1 * d) β
  have lt := Nat.mod_lt (x1 * d) hβ
  generalize ht : x1 * d = t at *
  generalize t / β = up at *
  generalize t % β = low at *
  have mT := Nat.div_add_mod (x0 * d + above) β
  have lT := Nat.mod_lt (x0 * d + above) hβ
  have hT : (x0 * d + above) / β < d := by
    rw [Nat.div_lt_iff_lt_mul hβ, Nat.mul_comm d]
    have : x0 * d + d ≤ β * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lx
    omega
  generalize (x0 * d + above) / β = T at *
  generalize (x0 * d + above) % β = T0 at *
  have all : x * d + above = β * (β * up + low + T) + T0 := by
    have : x * d = β * (x1 * d) + x0 * d := by rw [← mx]; grind
    rw [this, ht, mt, Nat.mul_add]; omega
  -- of both sides, the lowest limb
  have eT : T0 = a0 := by
    have : ∃ j : Int, (T0 + 0 : Int) = a0 + β * j := ⟨a1 + β * k - (β * up + low + T), by
      have all' : (x * d + above : Int) = β * (β * up + low + T) + T0 := by exact_mod_cast all
      have : (T0 : Int) = a1 * β + a0 + β * β * k - β * (β * up + low + T) := by omega
      rw [this]; grind⟩
    have := carry_known lT hβ h0 this
    cases c : decide (a0 < T0)
    · rw [c] at this; simpa using this
    · rw [c] at this; simp only [Bool.toNat_true] at this; omega
  subst eT
  -- and the next one
  have carry := carry_known lt (show T < β by omega) h1 (by
    refine ⟨k - up, ?_⟩
    have all' : (x * d + above : Int) = β * (β * up + low + T) + T0 := by exact_mod_cast all
    have : (β : Int) * (low + T) = β * (a1 + β * (k - up)) := by
      have : (β : Int) * (low + T) = β * (β * up + low + T) - β * (β * up) := by grind
      rw [this]
      have : (β : Int) * (β * up + low + T) = a1 * β + β * β * k := by omega
      rw [this]; grind
    exact Int.eq_of_mul_eq_mul_left (by omega) this)
  generalize (decide (a1 < low)).toNat = b at *
  have total : x * d + above = a1 * β + T0 + β * β * (up + b) := by
    rw [all]
    have : β * up + low + T = a1 + β * (up + b) := by rw [Nat.mul_add]; omega
    rw [this]; grind
  refine ⟨total, ?_, hx⟩
  apply Nat.lt_of_mul_lt_mul_left (a := β * β)
  have : x * d + d ≤ β * β * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
  omega

theorem belowPairs_right {β d v : Nat} (hd : d < β) (hv : ∃ c : Int, (v * d : Int) = 1 + β * β * c) (n : Nat) (a : List Nat) (ha : Limbs β a)
    (hn : 2 * n ≤ a.length) (above : Nat) (h : above < d) :
    let r := belowPairs β d v n a above
    value β r.1 * d + above = value β (a.take (2 * n)) + β ^ (2 * n) * r.2 ∧ r.1.length = 2 * n ∧ Limbs β r.1 ∧ r.2 < d := by
  have hβ : 0 < β := by omega
  induction n generalizing a above with
  | zero => exact ⟨by simp [belowPairs, value], rfl, Limbs.nil, h⟩
  | succ n ih =>
    match a, ha, hn with
    | [], _, hn => simp at hn
    | [_], _, hn => simp at hn; omega
    | a0 :: a1 :: as, ha, hn =>
      obtain ⟨h0, ha⟩ := Limbs.cons.1 ha
      obtain ⟨h1, ha⟩ := Limbs.cons.1 ha
      obtain ⟨e, small, hx⟩ := pair_right hd hv h0 h1 h
      simp only [belowPairs]
      generalize ((a1 * β + a0) * v % (β * β) + β * β - v * above % (β * β)) % (β * β) = x at *
      generalize x / β * d / β + (decide (a1 < x / β * d % β)).toNat = next at *
      obtain ⟨i1, i2, i3, i4⟩ := ih as ha (by simp at hn; omega) next small
      generalize belowPairs β d v n as next = r at *
      have mx := Nat.div_add_mod x β
      have lx := Nat.mod_lt x hβ
      have hx1 : x / β < β := by rw [Nat.div_lt_iff_lt_mul hβ]; exact hx
      refine ⟨?_, by simp [i2]; omega, Limbs.cons.2 ⟨lx, Limbs.cons.2 ⟨hx1, i3⟩⟩, i4⟩
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      simp only [value, List.take_succ_cons, Nat.pow_succ]
      generalize x / β = x1 at *
      generalize x % β = x0 at *
      have : (x0 + β * (x1 + β * value β r.1)) * d + above = x * d + above + β * β * (value β r.1 * d) := by rw [← mx]; grind
      rw [this, e]
      have : value β r.1 * d + next = value β (as.take (2 * n)) + β ^ (2 * n) * r.2 := i1
      have : β * β * (value β r.1 * d) + β * β * next = β * β * (value β (as.take (2 * n)) + β ^ (2 * n) * r.2) := by rw [← Nat.mul_add, this]
      have g : a0 + β * (a1 + β * value β (as.take (2 * n))) + β ^ (2 * n) * β * β * r.2
          = a1 * β + a0 + β * β * (value β (as.take (2 * n)) + β ^ (2 * n) * r.2) := by grind
      rw [g]; omega

/-- **`from_below_by_limb`** divides modulo `β^k`, however many pairs come first. -/
theorem belowByLimb_right {w pairs : Nat} (hw : w ≤ 96) {a : List Nat} {d : Nat} (ha : Limbs (2 ^ w) a) (hd : d < 2 ^ w) (odd : d % 2 = 1)
    (hp : 2 * pairs ≤ a.length) :
    (∃ c : Int, (value (2 ^ w) (belowByLimb (2 ^ w) pairs a d) * d : Int) = value (2 ^ w) a + (2 ^ w) ^ a.length * c)
      ∧ (belowByLimb (2 ^ w) pairs a d).length = a.length ∧ Limbs (2 ^ w) (belowByLimb (2 ^ w) pairs a d) := by
  obtain ⟨⟨c, i⟩, iv⟩ := oddInverse_right hw odd hd
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have hββ : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos hβ hβ
  simp only [belowByLimb]
  generalize oddInverse (2 ^ w) d = v at *
  -- the inverse modulo `β²`
  have wide : ∃ c : Int, ((v * ((2 + 2 ^ w * 2 ^ w - v * d % (2 ^ w * 2 ^ w)) % (2 ^ w * 2 ^ w)) % (2 ^ w * 2 ^ w) : Nat) * d : Int)
      = 1 + (2 ^ w : Nat) * (2 ^ w : Nat) * c := by
    have m1 := Nat.div_add_mod (v * d) (2 ^ w * 2 ^ w)
    have l1 := Nat.mod_lt (v * d) hββ
    obtain ⟨c1, e1⟩ := sub_mod (n := 2 ^ w * 2 ^ w) (a := 2) (b := v * d % (2 ^ w * 2 ^ w)) (by omega)
    generalize (2 + 2 ^ w * 2 ^ w - v * d % (2 ^ w * 2 ^ w)) % (2 ^ w * 2 ^ w) = y at *
    have m2 := Nat.div_add_mod (v * y) (2 ^ w * 2 ^ w)
    generalize v * y / (2 ^ w * 2 ^ w) = q2 at *
    generalize v * y % (2 ^ w * 2 ^ w) = r2 at *
    generalize v * d / (2 ^ w * 2 ^ w) = q1 at *
    generalize v * d % (2 ^ w * 2 ^ w) = r1 at *
    generalize hB : 2 ^ w = B at *
    have i : (v * d : Int) = 1 + B * c := by rw [← hB]; push_cast; exact i
    have m1 : (B * B * q1 + r1 : Int) = v * d := by exact_mod_cast m1
    have m2 : (B * B * q2 + r2 : Int) = v * y := by exact_mod_cast m2
    push_cast at e1
    have ey : (y : Int) = 2 - (v * d - B * B * q1) + B * B * c1 := by omega
    have er : (r2 : Int) = v * (2 - (v * d - B * B * q1) + B * B * c1) - B * B * q2 := by rw [← ey]; omega
    refine ⟨-c * c + (1 + B * c) * (q1 + c1) - q2 * d, ?_⟩
    have : (r2 * d : Int) = (v * d) * (2 - v * d + B * B * (q1 + c1)) - B * B * q2 * d := by rw [er]; grind
    rw [this, i]; grind
  generalize v * ((2 + 2 ^ w * 2 ^ w - v * d % (2 ^ w * 2 ^ w)) % (2 ^ w * 2 ^ w)) % (2 ^ w * 2 ^ w) = vv at *
  have d0 : 0 < d := by omega
  obtain ⟨p1, p2, p3, p4⟩ := belowPairs_right hd wide pairs a ha hp 0 d0
  generalize belowPairs (2 ^ w) d vv pairs a 0 = s at *
  obtain ⟨⟨e, o1⟩, o2, o3⟩ := belowOnes_right hd ⟨c, by push_cast; exact i⟩ (a.drop (2 * pairs)) (ha.drop _) s.2 p4
  generalize belowOnes (2 ^ w) d v (a.drop (2 * pairs)) s.2 = r at *
  refine ⟨⟨e, ?_⟩, by simp [p2, o2]; omega, Limbs.append.2 ⟨p3, o3⟩⟩
  have cut := value_take_drop (β := 2 ^ w) a (2 * pairs)
  have l : (a.take (2 * pairs)).length = 2 * pairs := by simp; omega
  rw [l] at cut
  have pow : (2 ^ w) ^ a.length = (2 ^ w) ^ (2 * pairs) * (2 ^ w) ^ (a.drop (2 * pairs)).length := by rw [← Nat.pow_add]; congr 1; simp; omega
  have total : value (2 ^ w) (s.1 ++ r) * d = value (2 ^ w) a + (2 ^ w) ^ a.length * e := by
    rw [value_append, p2, cut, pow, Nat.add_mul]
    generalize (2 ^ w) ^ (2 * pairs) = N at *
    generalize (2 ^ w) ^ (a.drop (2 * pairs)).length = M at *
    rw [Nat.add_zero] at p1
    have : N * value (2 ^ w) r * d = N * (value (2 ^ w) r * d) := by grind
    rw [this, p1]
    have : N * (value (2 ^ w) r * d + s.2) = N * (value (2 ^ w) (a.drop (2 * pairs)) + M * e) := by rw [o1]
    rw [Nat.mul_add, Nat.mul_add] at this
    rw [Nat.mul_assoc]; omega
  exact_mod_cast total

/-! ## The exact remainder by one limb -/

/-- What `from_below_by_limb`'s loop over single limbs gives back: what the quotient, times `d`, has above the limbs. -/
def aboveOnes (β d v : Nat) : (a : List Nat) → (above : Nat) → Nat
  | [], above => above
  | a :: as, above =>
    let x := (a + β - above) % β * v % β
    let t := x * d
    aboveOnes β d v as (t / β + (decide (a < t % β)).toNat)

theorem aboveOnes_right {β d v : Nat} (hd : d < β) (hv : ∃ c : Int, (v * d : Int) = 1 + β * c) (a : List Nat) (ha : Limbs β a) (above : Nat)
    (h : above < d) :
    aboveOnes β d v a above < d ∧ value β (belowOnes β d v a above) * d + above = value β a + β ^ a.length * aboveOnes β d v a above := by
  have hβ : 0 < β := by omega
  induction a generalizing above with
  | nil => exact ⟨h, by simp [belowOnes, aboveOnes, value]⟩
  | cons a as ih =>
    obtain ⟨la, las⟩ := Limbs.cons.1 ha
    simp only [belowOnes, aboveOnes]
    obtain ⟨c1, e1⟩ := sub_mod (n := β) (a := a) (b := above) (by omega)
    have hx := Nat.mod_lt ((a + β - above) % β * v) hβ
    have mx := Nat.div_add_mod ((a + β - above) % β * v) β
    generalize (a + β - above) % β = y at *
    generalize y * v % β = x at *
    generalize y * v / β = qx at *
    have mt := Nat.div_add_mod (x * d) β
    have lt := Nat.mod_lt (x * d) hβ
    generalize ht : x * d = t at *
    generalize t / β = up at *
    generalize t % β = low at *
    have carry := carry_known lt (show above < β by omega) la (by
      obtain ⟨c, hv⟩ := hv
      have mx' : (β * qx + x : Int) = y * v := by exact_mod_cast mx
      have mt' : (β * up + low : Int) = x * d := by rw [← ht] at mt; exact_mod_cast mt
      have ex : (x : Int) = y * v - β * qx := by omega
      refine ⟨c1 + y * c - qx * d - up, ?_⟩
      have k : (x * d : Int) = y * (1 + β * c) - β * qx * d := by rw [ex, ← hv]; grind
      have : (low : Int) = y * (1 + β * c) - β * qx * d - β * up := by omega
      rw [this, e1]; grind)
    generalize (decide (a < low)).toNat = b at *
    have small : up + b < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := β)
      have : x * d + d ≤ β * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
      rw [ht] at this
      rw [Nat.mul_add]; omega
    obtain ⟨h0, h1⟩ := ih las (up + b) small
    generalize belowOnes β d v as (up + b) = r at *
    refine ⟨h0, ?_⟩
    simp only [value, List.length_cons, Nat.pow_succ]
    have : (x + β * value β r) * d + above = a + β * (value β r * d + (up + b)) := by
      have : (x + β * value β r) * d = t + β * (value β r * d) := by rw [← ht]; grind
      rw [this, Nat.mul_add, Nat.mul_add]; omega
    rw [this, h1]; grind

/-- `exact_rem_limb`: `from_below_by_limb` without pairs, for what it gives back. -/
def exactRemLimb (β : Nat) (a : List Nat) (d : Nat) : Nat := aboveOnes β d (oddInverse β d) a 0

/-- Of a sum that `d` divides, either part has the same divisors in common with `d`. -/
theorem gcd_of_dvd_add {d x y : Nat} (h : d ∣ x + y) : Nat.gcd d y = Nat.gcd d x := by
  apply Nat.dvd_antisymm
  · have g := Nat.dvd_trans (Nat.gcd_dvd_left d y) h
    exact Nat.dvd_gcd (Nat.gcd_dvd_left d y) ((Nat.dvd_add_left (Nat.gcd_dvd_right d y)).1 g)
  · have g := Nat.dvd_trans (Nat.gcd_dvd_left d x) h
    exact Nat.dvd_gcd (Nat.gcd_dvd_left d x) ((Nat.dvd_add_right (Nat.gcd_dvd_right d x)).1 g)

/-- **`exact_rem_limb` is below the odd number, and has the divisors in common with it that the number has** ("Exact Remainder" in GMP's manual): it's
`-a/β^n` modulo `d`. -/
theorem exactRemLimb_right {w : Nat} (hw : w ≤ 96) {a : List Nat} {d : Nat} (ha : Limbs (2 ^ w) a) (hd : d < 2 ^ w) (odd : d % 2 = 1) :
    exactRemLimb (2 ^ w) a d < d ∧ Nat.gcd d (exactRemLimb (2 ^ w) a d) = Nat.gcd d (value (2 ^ w) a) := by
  obtain ⟨⟨c, i⟩, _⟩ := oddInverse_right hw odd hd
  obtain ⟨lt, e⟩ := aboveOnes_right hd ⟨c, by push_cast; exact i⟩ a ha 0 (by omega)
  refine ⟨lt, ?_⟩
  simp only [exactRemLimb]
  have B : Nat.Coprime d ((2 ^ w) ^ a.length) := by rw [← Nat.pow_mul]; exact coprime_two_pow _ odd
  generalize aboveOnes (2 ^ w) d (oddInverse (2 ^ w) d) a 0 = r at *
  generalize value (2 ^ w) (belowOnes (2 ^ w) d (oddInverse (2 ^ w) d) a 0) = q at *
  generalize value (2 ^ w) a = A at *
  generalize (2 ^ w) ^ a.length = P at *
  rw [← B.symm.gcd_mul_left_cancel_right r]
  exact gcd_of_dvd_add ⟨q, by rw [Nat.mul_comm d q]; omega⟩

/-- What `gcd_by_limb` takes for what's left of a number by an odd one: the exact remainder below 24 limbs, the remainder from there on. -/
def restByLimb (a : List Nat) (d : Nat) : Nat :=
  if a.length < 24 then exactRemLimb (2 ^ 64) a d else value (2 ^ 64) a % d

/-- **Both keep the divisors in common.** -/
theorem restByLimb_right : Rest restByLimb := by
  intro a d ha odd ld
  simp only [restByLimb]
  split
  · exact exactRemLimb_right (by decide) ha ld odd
  · refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [Nat.gcd_rec d (value (2 ^ 64) a), Nat.gcd_comm]

/-! ## The quotient of a multiple -/

/-- `exact_mag_into`: both numbers without the zeros below the divisor, so many (`below`) of the quotient's limbs from below, and the others, of which the lowest one
is known then, from the highest limbs. -/
def exactMag (w cuts : Nat) (f : List Nat → List Nat → List Nat × List Nat) (below : Nat → Nat → Nat) (pairs : Nat → Nat) (a b : List Nat) : List Nat :=
  let k := digits a b
  if k = 0 then [] else
  let zeros := (b.takeWhile (· = 0)).length
  let a := a.drop zeros
  let b := b.drop zeros
  let s := trailing w (b.headD 0)
  match b with
  | [d] => norm (belowByLimb (2 ^ w) (pairs k) ((shrFrom w s a).take k) (d >>> s))
  | _ =>
    let h := below b.length k
    let low := fromBelow (2 ^ w) ((shrFrom w s a).take h) ((shrFrom w s b).take (min b.length h))
    if h < k then
      let q := (estimate w cuts f (a.drop (h - 1)) b).1
      let q := if q.headD 0 ≠ low.getD (h - 1) 0 then (difference (2 ^ w) q [1]).1 else q
      norm (low.take (h - 1) ++ q)
    else norm low

/-- A divisor's zeros below. -/
theorem without_zeros {β : Nat} {b : List Nat} (hb : 0 < value β b) :
    let z := (b.takeWhile (· = 0)).length
    z < b.length ∧ value β b = β ^ z * value β (b.drop z) ∧ (b.drop z).headD 0 ≠ 0 := by
  induction b with
  | nil => simp [value] at hb
  | cons y b ih =>
    by_cases h : y = 0
    · subst h
      have : 0 < value β b := by
        apply Nat.pos_of_ne_zero; intro z; simp [value, z] at hb
      obtain ⟨i1, i2, i3⟩ := ih this
      simp only [List.takeWhile_cons, decide_true, ite_true, List.length_cons, List.drop_succ_cons]
      refine ⟨by omega, ?_, i3⟩
      rw [value, Nat.zero_add, i2, Nat.pow_succ]; grind
    · simp [h, value]

/-- The lengths don't say more or less without the lowest limbs. -/
theorem digits_drop {a b : List Nat} {p : Nat} (h : p ≤ a.length) (le : b.length ≤ a.length - p) (b0 : b ≠ []) : digits (a.drop p) b + p = digits a b := by
  have bl : 0 < b.length := List.length_pos_iff.2 b0
  have e : (a.drop p).getLast? = a.getLast? := by
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
    congr 1; omega
  simp only [digits, e, List.length_drop]
  cases ha : a.getLast? with
  | none => rw [List.getLast?_eq_none_iff.1 ha] at le; exact absurd (by simpa using le) b0
  | some x => cases hb : b.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hb) b0
    | some y => simp only [le, show b.length ≤ a.length by omega, ite_true]; omega

/-- And as many more without those of the divisor. -/
theorem digits_drop_divisor {a b : List Nat} {p : Nat} (h : p < b.length) (le : b.length ≤ a.length) : digits a (b.drop p) = digits a b + p := by
  have e : (b.drop p).getLast? = b.getLast? := by
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
    congr 1; omega
  simp only [digits, e, List.length_drop]
  cases ha : a.getLast? with
  | none => rw [List.getLast?_eq_none_iff.1 ha] at le; simp at le; rw [le] at h; simp at h
  | some x => cases hb : b.getLast? with
    | none => rw [List.getLast?_eq_none_iff.1 hb] at h; simp at h
    | some y => simp only [le, show b.length - p ≤ a.length by omega, ite_true]; omega

theorem value_take_mod {β : Nat} {xs : List Nat} (hx : Limbs β xs) (n : Nat) : value β (xs.take n) = value β xs % β ^ n := by
  have hβ : 0 < β ∨ xs = [] := by
    cases xs with
    | nil => exact .inr rfl
    | cons x xs => have := (Limbs.cons.1 hx).1; exact .inl (by omega)
  rcases hβ with hβ | rfl
  · have cut := value_take_drop (β := β) xs n
    have lt := value_lt (hx.take n)
    by_cases h : n ≤ xs.length
    · have l : (xs.take n).length = n := by simp; omega
      rw [l] at cut lt
      rw [cut, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    · rw [List.take_of_length_le (by omega)]
      have : β ^ xs.length ≤ β ^ n := Nat.pow_le_pow_right hβ (by omega)
      have := value_lt hx
      rw [Nat.mod_eq_of_lt (by omega)]
  · simp [value]

theorem head_mod {β : Nat} {xs : List Nat} (hx : Limbs β xs) (h : xs ≠ []) : xs.headD 0 = value β xs % β := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => rw [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Limbs.cons.1 hx).1]; rfl

/-- What a multiple `D·Q` is divided to from below is `Q`, as far as both numbers are known. -/
theorem of_multiple {n r D D' Q : Nat} (odd : D % 2 = 1) (hD : ∃ j, D = D' + 2 ^ n * j) (h : ∃ c : Int, (r * D' : Int) = (D * Q % 2 ^ n : Nat) + 2 ^ n * c)
    (lt : r < 2 ^ n) : r = Q % 2 ^ n := by
  obtain ⟨j, hD⟩ := hD
  obtain ⟨c, h⟩ := h
  refine odd_cancel odd ⟨c - (D * Q / 2 ^ n : Nat) + r * j, ?_⟩ lt
  have m := Nat.div_add_mod (D * Q) (2 ^ n)
  generalize D * Q / 2 ^ n = q at *
  generalize D * Q % 2 ^ n = x at *
  have m : (2 ^ n * q + x : Int) = D * Q := by exact_mod_cast m
  have hD : (D : Int) = D' + 2 ^ n * j := by exact_mod_cast hD
  have : (r * D : Int) = r * D' + 2 ^ n * (r * j) := by rw [hD]; grind
  rw [this, h]; grind

/-- **`exact_mag_into` gives the quotient of every multiple,** however many of its limbs are found from below, and however many of them two at a time. -/
theorem exactMag_right {w cuts : Nat} (hw : 1 ≤ w) (hw' : w ≤ 96) (hc : 2 ≤ cuts) {f : List Nat → List Nat → List Nat × List Nat} (hf : Right (2 ^ w) f)
    {below : Nat → Nat → Nat} (hh : ∀ n k, 0 < k → 0 < below n k ∧ below n k ≤ k) {pairs : Nat → Nat} (hp : ∀ k, 2 * pairs k ≤ k) {a b : List Nat}
    (ha : Limbs (2 ^ w) a) (hb : Limbs (2 ^ w) b) (nb : Normal b) (b0 : b ≠ []) (room : 2 * digits a b < 2 ^ w) (h : value (2 ^ w) b ∣ value (2 ^ w) a) :
    value (2 ^ w) (exactMag w cuts f below pairs a b) = value (2 ^ w) a / value (2 ^ w) b ∧ Normal (exactMag w cuts f below pairs a b)
      ∧ Limbs (2 ^ w) (exactMag w cuts f below pairs a b) := by
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have hβ1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have even : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have pow (n : Nat) : (2 ^ w) ^ n = 2 ^ (w * n) := by rw [Nat.pow_mul]
  have B0 : 0 < value (2 ^ w) b := Nat.lt_of_lt_of_le (Nat.pow_pos hβ) (nb.le_value b0)
  obtain ⟨Q, hQ⟩ := h
  rw [hQ, Nat.mul_div_cancel_left _ B0]
  obtain ⟨lt, len⟩ := digits_right ha hb nb b0
  rw [hQ] at lt
  have ltQ : Q < (2 ^ w) ^ digits a b := Nat.lt_of_mul_lt_mul_left lt
  simp only [exactMag]
  split
  · rename_i z
    rw [z, Nat.pow_zero] at ltQ
    exact ⟨by simp [value]; omega, by simp [Normal], Limbs.nil⟩
  rename_i k0
  have len : digits a b + b.length ≤ a.length + 1 ∧ b.length ≤ a.length := by rcases len with g | g; exact absurd g k0; exact g
  -- without the zeros below
  obtain ⟨zl, zv, zh⟩ := without_zeros B0
  have dz := digits_drop_divisor (a := a) zl len.2
  generalize (b.takeWhile (· = 0)).length = z at *
  have posz : 0 < (2 ^ w) ^ z := Nat.pow_pos hβ
  have va : value (2 ^ w) (a.drop z) = value (2 ^ w) (b.drop z) * Q := by
    rw [value_drop ha, hQ, zv, Nat.mul_assoc, Nat.mul_div_cancel_left _ posz]
  have la : (a.drop z).length = a.length - z := List.length_drop
  have lb : (b.drop z).length = b.length - z := List.length_drop
  have ma := ha.drop z
  have mb := hb.drop z
  have nb' : Normal (b.drop z) := by
    have e : (b.drop z).getLast? = b.getLast? := by
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
      congr 1; omega
    rw [Normal, e]; exact nb
  have b0' : b.drop z ≠ [] := by intro g; rw [g] at lb; simp at lb; omega
  have drops {p : Nat} (hp : b.length + p ≤ a.length) : digits ((a.drop z).drop p) (b.drop z) + p = digits a b := by
    have := digits_drop (a := a) (b := b.drop z) (p := z + p) (by omega) (by omega) b0'
    rw [List.drop_drop]; omega
  generalize a.drop z = a' at *
  generalize b.drop z = b' at *
  generalize digits a b = k at *
  -- without the twos below
  have hd := value_head (β := 2 ^ w) b0'
  have ltd : b'.headD 0 < 2 ^ w := by
    cases b' with
    | nil => exact absurd rfl b0'
    | cons y ys => exact (Limbs.cons.1 mb).1
  obtain ⟨y, ey, oddy⟩ := trailing_right (Nat.pos_of_ne_zero zh) ltd
  have hs : trailing w (b'.headD 0) < w := by
    have : 2 ^ trailing w (b'.headD 0) * 1 ≤ 2 ^ trailing w (b'.headD 0) * y := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (show 2 ^ trailing w (b'.headD 0) < 2 ^ w by omega)
  generalize trailing w (b'.headD 0) = s at *
  have pos : 0 < 2 ^ s := Nat.two_pow_pos s
  obtain ⟨D, vb, oddD⟩ : ∃ D, value (2 ^ w) b' = 2 ^ s * D ∧ D % 2 = 1 := by
    have e : 2 ^ w = 2 ^ s * (2 * 2 ^ (w - s - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    refine ⟨y + 2 * 2 ^ (w - s - 1) * value (2 ^ w) b'.tail, ?_, by rw [Nat.mul_assoc]; omega⟩
    rw [hd, ey]
    generalize value (2 ^ w) b'.tail = T
    rw [e]; grind
  obtain ⟨sa, sal, sam⟩ := shrFrom_right (Nat.le_of_lt hs) ma
  obtain ⟨sb, sbl, sbm⟩ := shrFrom_right (Nat.le_of_lt hs) mb
  rw [va, vb, Nat.mul_assoc, Nat.mul_div_cancel_left _ pos] at sa
  rw [vb, Nat.mul_div_cancel_left _ pos] at sb
  split
  · -- by one limb
    rename_i d
    simp only [List.length_singleton] at lb
    have ed : d >>> s = D := by
      simp only [value, Nat.mul_zero, Nat.add_zero] at vb
      rw [Nat.shiftRight_eq_div_pow, vb, Nat.mul_div_cancel_left _ pos]
    have ltD : D < 2 ^ w := by
      rw [← ed, Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Limbs.cons.1 mb).1
    have lk : ((shrFrom w s a').take k).length = k := by simp [sal]; omega
    obtain ⟨e, l, m⟩ := belowByLimb_right (pairs := pairs k) hw' (sam.take k) (show d >>> s < 2 ^ w by omega) (by omega) (by rw [lk]; exact hp k)
    rw [value_take_mod sam, sa, lk] at e
    rw [ed] at e l m ⊢
    have lr := value_lt m
    rw [l, lk] at lr
    refine ⟨?_, norm_normal _, m.norm⟩
    rw [value_norm, ← Nat.mod_eq_of_lt ltQ]
    rw [pow] at e lr ⊢
    refine of_multiple (D' := D) oddD ⟨0, by simp⟩ ?_ lr
    obtain ⟨c, e⟩ := e
    exact ⟨c, by rw [e]; congr 2; rw [Int.pow_mul]⟩
  · -- by more
    rename_i h1
    have long : 2 ≤ b'.length := by
      match b', b0', h1 with
      | [], b0', _ => exact absurd rfl b0'
      | [d], _, h1 => exact absurd rfl (h1 d)
      | _ :: _ :: _, _, _ => simp
    obtain ⟨h0, hk⟩ := hh b'.length k (by omega)
    generalize below b'.length k = h at *
    -- the limbs from below
    have lk : ((shrFrom w s a').take h).length = h := by simp [sal]; omega
    have ld : ((shrFrom w s b').take (min b'.length h)).length = min b'.length h := by simp [sbl]
    have d0 : (shrFrom w s b').take (min b'.length h) ≠ [] := List.length_pos_iff.1 (by omega)
    have md := sbm.take (min b'.length h)
    have vd := value_take_mod sbm (min b'.length h)
    rw [sb] at vd
    have oddh : ((shrFrom w s b').take (min b'.length h)).headD 0 % 2 = 1 := by
      rw [head_mod md d0, vd]
      have e1 : 2 ∣ 2 ^ w := ⟨_, even⟩
      have e2 : 2 ∣ (2 ^ w) ^ min b'.length h := Nat.dvd_trans e1 ⟨(2 ^ w) ^ (min b'.length h - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
      rw [Nat.mod_mod_of_dvd _ e1, Nat.mod_mod_of_dvd _ e2]; exact oddD
    obtain ⟨e, l, m⟩ := fromBelow_right hw' (sam.take h) md d0 oddh
    have hj : ∃ j, D = value (2 ^ w) ((shrFrom w s b').take (min b'.length h)) + 2 ^ (w * h) * j := by
      by_cases g : b'.length ≤ h
      · refine ⟨0, ?_⟩
        rw [Nat.min_eq_left g, List.take_of_length_le (by omega), sb]; simp
      · rw [vd, Nat.min_eq_right (by omega), ← pow]
        exact ⟨D / (2 ^ w) ^ h, (Nat.mod_add_div _ _).symm⟩
    generalize (shrFrom w s b').take (min b'.length h) = dl at *
    rw [value_take_mod sam, sa, lk] at e
    rw [lk] at l
    generalize fromBelow (2 ^ w) ((shrFrom w s a').take h) dl = low at *
    have low_is : value (2 ^ w) low = Q % (2 ^ w) ^ h := by
      have lr := value_lt m
      rw [l] at lr
      rw [pow] at e lr ⊢
      obtain ⟨c, e⟩ := e
      exact of_multiple oddD hj ⟨c, by rw [e]; congr 2; rw [Int.pow_mul]⟩ lr
    split
    · -- and those from above
      rename_i less
      have sizes := drops (p := h - 1) (by omega)
      obtain ⟨one, _, lq, mq⟩ := estimate_right (cuts := cuts) hw hc hf (ma.drop (h - 1)) mb nb' long (by omega) (by omega)
      have quot : value (2 ^ w) (a'.drop (h - 1)) / value (2 ^ w) b' = Q / (2 ^ w) ^ (h - 1) := by
        rw [value_drop ma, va, Nat.div_div_eq_div_mul, Nat.mul_comm ((2 ^ w) ^ (h - 1)), Nat.mul_div_mul_left _ _ (by rw [vb]; exact Nat.mul_pos pos (by omega))]
      rw [quot] at one
      generalize (estimate w cuts f (a'.drop (h - 1)) b').1 = q at *
      have q0 : q ≠ [] := List.length_pos_iff.1 (by omega)
      have parts : (2 ^ w) ^ h = (2 ^ w) ^ (h - 1) * 2 ^ w := by rw [← Nat.pow_succ]; congr 1; omega
      have last : low.getD (h - 1) 0 = Q / (2 ^ w) ^ (h - 1) % 2 ^ w := by
        have t := value_drop m (h - 1)
        rw [List.drop_eq_getElem_cons (show h - 1 < low.length by omega), List.drop_eq_nil_of_le (by omega), low_is, parts, Nat.mod_mul_right_div_self] at t
        rw [List.getD, List.getElem?_eq_getElem (by omega), ← t]; simp [value]
      rw [last, head_mod mq q0]
      -- one too many or not, it's the right one after that
      obtain ⟨q', eq, vq, mq'⟩ : ∃ q', (if value (2 ^ w) q % 2 ^ w ≠ Q / (2 ^ w) ^ (h - 1) % 2 ^ w then (difference (2 ^ w) q [1]).1 else q) = q'
          ∧ value (2 ^ w) q' = Q / (2 ^ w) ^ (h - 1) ∧ Limbs (2 ^ w) q' := by
        rcases one with one | one
        · exact ⟨q, by simp [one], one, mq⟩
        · have ne : value (2 ^ w) q % 2 ^ w ≠ Q / (2 ^ w) ^ (h - 1) % 2 ^ w := by
            rw [one]; intro g
            generalize Q / (2 ^ w) ^ (h - 1) = X at *
            have m1 := Nat.div_add_mod (X + 1) (2 ^ w)
            have m2 := Nat.div_add_mod X (2 ^ w)
            rw [g] at m1
            have : 2 ^ w ∣ 1 := (Nat.dvd_add_right ⟨X / 2 ^ w, rfl⟩).1 ⟨(X + 1) / 2 ^ w, show 2 ^ w * (X / 2 ^ w) + 1 = 2 ^ w * ((X + 1) / 2 ^ w) by omega⟩
            have := Nat.le_of_dvd (by omega) this
            omega
          have l1 : [1].length ≤ q.length := List.length_pos_iff.2 q0
          have m1 : Limbs (2 ^ w) [1] := Limbs.cons.2 ⟨hβ1, .nil⟩
          obtain ⟨z1, _, z3⟩ := difference_right hβ1 l1 mq m1
          have zb := difference_borrow hβ1 l1 mq m1
          have v1 : value (2 ^ w) [1] = 1 := by simp [value]
          rw [v1] at z1 zb
          have none : (difference (2 ^ w) q [1]).2 = false := by
            cases c : (difference (2 ^ w) q [1]).2
            · rfl
            · have := zb.1 c; rw [one] at this; exact absurd this (Nat.not_lt.2 (Nat.le_add_left 1 _))
          rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at z1
          exact ⟨_, by simp only [ne, ne_eq, not_false_eq_true, ite_true], Nat.add_right_cancel (z1.trans one), z3⟩
      rw [eq]
      refine ⟨?_, norm_normal _, (Limbs.append.2 ⟨m.take _, mq'⟩).norm⟩
      have lt : (low.take (h - 1)).length = h - 1 := by simp; omega
      rw [value_norm, value_append, lt, value_take_mod m, low_is, Nat.mod_mod_of_dvd _ ⟨2 ^ w, parts⟩, vq, Nat.mod_add_div]
    · have : h = k := by omega
      subst this
      exact ⟨by rw [value_norm, low_is, Nat.mod_eq_of_lt ltQ], norm_normal _, m.norm⟩

/-- `int_big_div_exact`: the quotient of the magnitudes, below zero where one of two is, is Lean's `a / b` for a multiple. -/
theorem int_exact_right (s t : Bool) {m n : Nat} (h : n ∣ m) : signed (s != t) (m / n) = signed s m / signed t n := by
  rw [(tdiv_right s t m n).1]
  refine Int.tdiv_eq_ediv_of_dvd ?_
  have h : (n : Int) ∣ m := Int.ofNat_dvd.2 h
  cases s <;> cases t <;> simpa [signed, Int.neg_dvd, Int.dvd_neg] using h

end BigNumbers
