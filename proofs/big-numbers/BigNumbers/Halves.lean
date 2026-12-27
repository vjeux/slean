import BigNumbers.Products
import BigNumbers.LongDivision

/-!
# Lower halves of products

`halves.rs`: the `n` lowest limbs of a product of two numbers of `n` limbs, by the schoolbook's rows (`byRows_right`) and by T. Mulders' way
(`mulLow_right`): the whole product of the lowest `k` limbs, and the lower halves of the two products of those by the other `n − k`, for any `k` from
half of `n` on, whatever the lengths are at which each way is taken, given the products (`Multiplies`).

| here | in the code | as read |
|---|---|---|
| `rowsOf`, `lowRows`, `byRows` | `engines/slean-base/src/mag/halves.rs` `by_rows` | `dd090e65` |
| `mulLow` | `engines/slean-base/src/mag/halves.rs` `mul_low_into` | `2139ad7a` |
-/

namespace BigNumbers

/-- What a number below `β^i` and `β^i` times another leave by `β^(i + m)`. -/
theorem mod_split {β i m low y : Nat} (hβ : 0 < β) (h : low < β ^ i) : (low + β ^ i * y) % β ^ (i + m) = low + β ^ i * (y % β ^ m) := by
  have e := Nat.div_add_mod y (β ^ m)
  have lt := Nat.mod_lt y (Nat.pow_pos (n := m) hβ)
  have pi := Nat.pow_pos (n := i) hβ
  rw [Nat.pow_add]
  have split : low + β ^ i * y = (low + β ^ i * (y % β ^ m)) + β ^ i * β ^ m * (y / β ^ m) := by
    conv => lhs; rw [← e]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have : β ^ i * (y % β ^ m) ≤ β ^ i * (β ^ m - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_sub_one] at this
  have : β ^ i ≤ β ^ i * β ^ m := Nat.le_mul_of_pos_right _ (Nat.pow_pos hβ)
  omega

/-- What the limbs below `β^n` are: the number modulo `β^n`. -/
theorem value_take_mod' {β : Nat} {xs : List Nat} (hx : Limbs β xs) (n : Nat) : value β (xs.take n) = value β xs % β ^ n := by
  rcases Nat.lt_or_ge β 1 with h | h
  · -- (no limbs but 0 below 1, and every number modulo 1 is 0)
    have : β = 0 := by omega
    subst this
    induction xs generalizing n with
    | nil => simp [value]
    | cons x xs _ => have := (Limbs.cons.1 hx).1; omega
  have cut := value_take_drop (β := β) xs n
  have lt := value_lt (hx.take n)
  rcases Nat.lt_or_ge n xs.length with g | g
  · have l : (xs.take n).length = n := by simp; omega
    rw [l] at cut lt
    rw [cut, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  · rw [List.take_of_length_le g]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (value_lt hx) (Nat.pow_le_pow_right h g))).symm

/-- The limbs of `a` as `by_rows` takes them: four at a time, and the last ones one at a time. -/
def rowsOf (a : List Nat) : List (List Nat) :=
  if 4 ≤ a.length then a.take 4 :: rowsOf (a.drop 4) else a.map fun x => [x]
termination_by a.length
decreasing_by simp; omega

theorem flatten_singletons (a : List Nat) : (a.map fun x => [x]).flatten = a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]

theorem rowsOf_flatten (a : List Nat) : (rowsOf a).flatten = a := by
  induction h : a.length using Nat.strongRecOn generalizing a with
  | ind k ih =>
    rw [rowsOf]
    split
    · simp only [List.flatten_cons]
      rw [ih _ (by simp; omega) (a.drop 4) rfl, List.take_append_drop]
    · exact flatten_singletons a

theorem rowsOf_some (a : List Nat) : ∀ x ∈ rowsOf a, x ≠ [] := by
  induction h : a.length using Nat.strongRecOn generalizing a with
  | ind k ih =>
    rw [rowsOf]
    split
    · rename_i g
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.ne_nil_of_length_pos (by simp; omega)
      · exact ih _ (by simp; omega) (a.drop 4) rfl x hx
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simp

/-- `by_rows`'s loop: from place `i` on, `x` times the limbs of `b` that are below `β^n` there, for each `x` of `xs`, into `r`. -/
def lowRows (β n : Nat) (b : List Nat) : (i : Nat) → List (List Nat) → List Nat → List Nat
  | _, [], r => r
  | i, x :: xs, r =>
    let s := addMul β x (List.replicate x.length 0) (r.drop i) (b.take (n - i))
    lowRows β n b (i + x.length) xs (r.take i ++ s.1)

/-- `by_rows`: the `n` lowest limbs of `a·b`. -/
def byRows (β : Nat) (a b : List Nat) (n : Nat) : List Nat := lowRows β n b 0 (rowsOf a) (List.replicate n 0)

/-- One row: `r` and `x·b` in place `i`, below `β^n`. -/
theorem lowRow_right {β n i : Nat} (hβ : 1 < β) {x b r : List Nat} (hx : x ≠ []) (mx : Limbs β x) (hb : Limbs β b) (lb : n ≤ b.length)
    (hr : Limbs β r) (lr : r.length = n) (hi : i < n) :
    let s := addMul β x (List.replicate x.length 0) (r.drop i) (b.take (n - i))
    value β (r.take i ++ s.1) = (value β r + β ^ i * value β x * value β b) % β ^ n ∧ (r.take i ++ s.1).length = n
      ∧ Limbs β (r.take i ++ s.1) := by
  have hβ0 : 0 < β := by omega
  obtain ⟨v, l1, l2, m1, _⟩ := addMul_right hβ0 hx mx (above := List.replicate x.length 0) (rs := r.drop i) (as := b.take (n - i)) (by simp)
    (by simp; omega) (.zeros hβ0 _) (hr.drop i) (hb.take _)
  simp only
  generalize addMul β x (List.replicate x.length 0) (r.drop i) (b.take (n - i)) = s at *
  rw [value_zeros, Nat.add_zero, List.length_drop, lr] at v
  rw [List.length_drop, lr] at l1
  have lt1 := value_lt m1
  rw [l1] at lt1
  -- the row's limbs: what both leave by `β^(n − i)`
  have s1 : value β s.1 = (value β (r.drop i) + value β (b.take (n - i)) * value β x) % β ^ (n - i) := by
    rw [← v, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt1]
  have li : (r.take i).length = i := by simp; omega
  refine ⟨?_, by simp [li, l1]; omega, Limbs.append.2 ⟨hr.take i, m1⟩⟩
  rw [value_append, li, s1]
  have lo := value_lt (hr.take i)
  rw [li] at lo
  rw [← mod_split hβ0 lo, show i + (n - i) = n by omega]
  -- `b` is the same as its lowest limbs, but for a multiple of `β^(n − i)`
  have cut := value_take_drop (β := β) r i
  rw [li] at cut
  have bt := value_take_mod' hb (n - i)
  have eb := Nat.div_add_mod (value β b) (β ^ (n - i))
  rw [bt]
  have pw : β ^ i * β ^ (n - i) = β ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have : value β r + β ^ i * value β x * value β b
      = value β (r.take i) + β ^ i * (value β (r.drop i) + value β b % β ^ (n - i) * value β x)
        + β ^ n * (value β x * (value β b / β ^ (n - i))) := by
    rw [cut]
    conv => lhs; rw [← eb]
    rw [← pw]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [this, Nat.add_mul_mod_self_left]

theorem lowRows_right {β n : Nat} (hβ : 1 < β) {b : List Nat} (hb : Limbs β b) (lb : n ≤ b.length) :
    ∀ (xs : List (List Nat)) (i : Nat) (r : List Nat), (∀ x ∈ xs, x ≠ [] ∧ Limbs β x) → i + xs.flatten.length = n → Limbs β r → r.length = n →
      value β (lowRows β n b i xs r) = (value β r + β ^ i * value β xs.flatten * value β b) % β ^ n ∧ (lowRows β n b i xs r).length = n
        ∧ Limbs β (lowRows β n b i xs r)
  | [], i, r, _, _, hr, lr => by
    simp only [lowRows, List.flatten_nil, value, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    have := value_lt hr
    rw [lr] at this
    exact ⟨(Nat.mod_eq_of_lt this).symm, lr, hr⟩
  | x :: xs, i, r, hx, hn, hr, lr => by
    obtain ⟨x0, mx⟩ := hx x (by simp)
    simp only [List.flatten_cons, List.length_append] at hn
    have xl : 0 < x.length := List.length_pos_iff.2 x0
    obtain ⟨v, l, m⟩ := lowRow_right (i := i) hβ x0 mx hb lb hr lr (by omega)
    simp only [lowRows]
    generalize r.take i ++ (addMul β x (List.replicate x.length 0) (r.drop i) (b.take (n - i))).1 = r' at *
    obtain ⟨v', l', m'⟩ := lowRows_right hβ hb lb xs (i + x.length) r' (fun y hy => hx y (by simp [hy])) (by omega) m l
    refine ⟨?_, l', m'⟩
    rw [v', v, List.flatten_cons, value_append, Nat.pow_add]
    have pn := Nat.pow_pos (n := n) (show 0 < β by omega)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- **`by_rows` gives the lower half.** -/
theorem byRows_right {β n : Nat} (hβ : 1 < β) {a b : List Nat} (ha : Limbs β a) (hb : Limbs β b) (la : a.length = n) (lb : n ≤ b.length) :
    value β (byRows β a b n) = value β a * value β b % β ^ n ∧ (byRows β a b n).length = n ∧ Limbs β (byRows β a b n) := by
  have hs : ∀ x ∈ rowsOf a, x ≠ [] ∧ Limbs β x := by
    intro x hx
    refine ⟨rowsOf_some a x hx, ?_⟩
    have : x ⊆ a := by
      intro y hy
      have := List.mem_flatten.2 ⟨x, hx, hy⟩
      rwa [rowsOf_flatten] at this
    exact fun y hy => ha y (this hy)
  obtain ⟨v, l, m⟩ := lowRows_right hβ hb lb (rowsOf a) 0 (List.replicate n 0) hs (by rw [rowsOf_flatten]; omega) (.zeros (by omega) n) (by simp)
  simp only [byRows]
  refine ⟨?_, l, m⟩
  rw [v, rowsOf_flatten, value_zeros]
  simp

theorem mul_mod_take {β n x : Nat} {b : List Nat} (hb : Limbs β b) : x * value β b % β ^ n = x * value β (b.take n) % β ^ n := by
  rw [value_take_mod' hb n, Nat.mul_mod_mod]

/-- Mulders' way, modulo `β^n`: the product of the lowest `k` limbs, and `β^k` times the lower halves of the products of those by the others. -/
theorem mulders_mod {β k n A0 A1 B0 B1 : Nat} (hk : k ≤ n) (h2 : n ≤ 2 * k) :
    ((A0 * B0 % β ^ n + β ^ k * (A1 * (B0 % β ^ (n - k)) % β ^ (n - k))) % β ^ n + β ^ k * (A0 % β ^ (n - k) * B1 % β ^ (n - k))) % β ^ n
      = (A0 + β ^ k * A1) * (B0 + β ^ k * B1) % β ^ n := by
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
  have pk : β ^ n = β ^ k * β ^ (n - k) := by rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨c, hc⟩ : β ^ n ∣ β ^ k * β ^ k := by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow β (by omega)
  have eQ := Nat.div_add_mod (A1 * B0) (β ^ (n - k))
  have eR := Nat.div_add_mod (A0 * B1) (β ^ (n - k))
  generalize β ^ (n - k) = M at *
  generalize β ^ k = K at *
  generalize β ^ n = N at *
  generalize A1 * B0 / M = q1 at *
  generalize A0 * B1 / M = q2 at *
  generalize A1 * B0 % M = r1 at *
  generalize A0 * B1 % M = r2 at *
  have rhs : (A0 + K * A1) * (B0 + K * B1) = A0 * B0 + K * r1 + K * r2 + N * (q1 + q2 + c * (A1 * B1)) := by
    subst pk
    grind
  rw [rhs, Nat.add_mul_mod_self_left, Nat.add_assoc]

/-- `mul_low_into`: the schoolbook's rows below `rows` limbs, the whole product from `whole` on, and between, for a `k` that `cut` takes from half of
`n` on, the whole product of the lowest `k` limbs of both and the lower halves of those of the others by them. (`fuel` is how often it may cut.) -/
def mulLow (β : Nat) (mul : List Nat → List Nat → List Nat) (rows whole : Nat) (cut : Nat → Nat) : (fuel n : Nat) → List Nat → List Nat → List Nat
  | 0, n, a, b => byRows β (a.take n) b n
  | fuel + 1, n, a, b =>
    if n < rows then byRows β (a.take n) b n
    else if whole ≤ n then (mul (a.take n) (b.take n)).take n
    else
      let k := cut n
      let r := (mul (a.take k) (b.take k)).take n
      let r := r.take k ++ (sum β (r.drop k) (mulLow β mul rows whole cut fuel (n - k) (a.drop k) b)).1
      r.take k ++ (sum β (r.drop k) (mulLow β mul rows whole cut fuel (n - k) a (b.drop k))).1

/-- **`mul_low_into` gives the lower half,** whatever `rows`, `whole` and `cut` are, as long as `cut` takes half of the limbs or more, and fewer than all.
-/
theorem mulLow_right {β : Nat} (hβ : 1 < β) {mul : List Nat → List Nat → List Nat} (hm : Multiplies β mul) {rows whole : Nat} {cut : Nat → Nat}
    (hc : ∀ n, rows ≤ n → n < whole → n ≤ 2 * cut n ∧ cut n < n) :
    ∀ (fuel n : Nat) {a b : List Nat}, Limbs β a → Limbs β b → n ≤ a.length → n ≤ b.length →
      value β (mulLow β mul rows whole cut fuel n a b) = value β (a.take n) * value β (b.take n) % β ^ n
        ∧ (mulLow β mul rows whole cut fuel n a b).length = n ∧ Limbs β (mulLow β mul rows whole cut fuel n a b)
  | 0, n, a, b, ha, hb, la, lb => by
    simp only [mulLow]
    obtain ⟨v, l, m⟩ := byRows_right hβ (ha.take n) hb (by simp; omega) lb
    exact ⟨by rw [v, mul_mod_take hb], l, m⟩
  | fuel + 1, n, a, b, ha, hb, la, lb => by
    have hβ0 : 0 < β := by omega
    have pn := Nat.pow_pos (n := n) hβ0
    simp only [mulLow]
    split
    · obtain ⟨v, l, m⟩ := byRows_right hβ (ha.take n) hb (by simp; omega) lb
      exact ⟨by rw [v, mul_mod_take hb], l, m⟩
    split
    · obtain ⟨v, l, m⟩ := hm (a.take n) (b.take n) (ha.take n) (hb.take n)
      have lt : n ≤ (mul (a.take n) (b.take n)).length := by rw [l]; simp; omega
      refine ⟨by rw [value_take_mod' m, v], by simp; omega, m.take n⟩
    rename_i r0 w0
    obtain ⟨c1, c2⟩ := hc n (by omega) (by omega)
    generalize cut n = k at *
    -- the whole product of the lowest limbs
    obtain ⟨vt, lt, mt⟩ := hm (a.take k) (b.take k) (ha.take k) (hb.take k)
    have ltn : ((mul (a.take k) (b.take k)).take n).length = n := by simp [lt]; omega
    generalize hT : (mul (a.take k) (b.take k)).take n = T at *
    have vT : value β T = value β (a.take k) * value β (b.take k) % β ^ n := by rw [← hT, value_take_mod' mt, vt]
    have mT : Limbs β T := by rw [← hT]; exact mt.take n
    -- the first lower half, and the second
    obtain ⟨v1, l1, m1⟩ := mulLow_right hβ hm hc fuel (n - k) (ha.drop k) hb (by simp; omega) (by omega)
    generalize mulLow β mul rows whole cut fuel (n - k) (a.drop k) b = s1 at *
    obtain ⟨w1, wl1, wm1⟩ := sum_right hβ (show s1.length ≤ (T.drop k).length by simp; omega) (mT.drop k) m1
    generalize hR : T.take k ++ (sum β (T.drop k) s1).1 = R at *
    obtain ⟨v2, l2, m2⟩ := mulLow_right hβ hm hc fuel (n - k) ha (hb.drop k) (by omega) (by simp; omega)
    generalize mulLow β mul rows whole cut fuel (n - k) a (b.drop k) = s2 at *
    have lR : R.length = n := by rw [← hR]; simp [wl1, ltn]; omega
    have mR : Limbs β R := by rw [← hR]; exact Limbs.append.2 ⟨mT.take k, wm1⟩
    obtain ⟨w2, wl2, wm2⟩ := sum_right hβ (show s2.length ≤ (R.drop k).length by simp; omega) (mR.drop k) m2
    refine ⟨?_, by simp [wl2, lR]; omega, Limbs.append.2 ⟨mR.take k, wm2⟩⟩
    -- each sum below `β^n`: `x` and `β^k·s` modulo `β^n`
    have step {X s : List Nat} (mX : Limbs β X) (lX : X.length = n) (ms : Limbs β s) (ls : s.length = n - k) :
        value β (X.take k ++ (sum β (X.drop k) s).1) = (value β X + β ^ k * value β s) % β ^ n := by
      obtain ⟨w, wl, _⟩ := sum_right hβ (show s.length ≤ (X.drop k).length by simp; omega) (mX.drop k) ms
      have lk : (X.take k).length = k := by simp; omega
      have ld : (X.drop k).length = n - k := by simp; omega
      rw [ld] at w wl
      have lo := value_lt (mX.take k)
      rw [lk] at lo
      have cut := value_take_drop (β := β) X k
      rw [lk] at cut
      have lt1 := value_lt (show Limbs β (sum β (X.drop k) s).1 by exact (sum_right hβ (show s.length ≤ (X.drop k).length by simp; omega) (mX.drop k) ms).2.2)
      rw [wl] at lt1
      have e : value β (sum β (X.drop k) s).1 = (value β (X.drop k) + value β s) % β ^ (n - k) := by
        rw [← w, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt1]
      rw [value_append, lk, e, ← mod_split hβ0 lo, show k + (n - k) = n by omega, cut, Nat.mul_add, Nat.add_assoc]
    rw [step mR lR m2 l2, ← hR, step mT ltn m1 l1, vT, v1, v2]
    -- all of it modulo `β^n`
    have a1 := value_take_drop (β := β) (a.take n) k
    have b1 := value_take_drop (β := β) (b.take n) k
    have lak : ((a.take n).take k).length = k := by simp; omega
    have lbk : ((b.take n).take k).length = k := by simp; omega
    rw [lak, List.take_take, Nat.min_eq_left (by omega), List.drop_take] at a1
    rw [lbk, List.take_take, Nat.min_eq_left (by omega), List.drop_take] at b1
    have tb : value β (b.take (n - k)) = value β (b.take k) % β ^ (n - k) := by
      rw [value_take_mod' hb, value_take_mod' hb, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow β (by omega))]
    have ta : value β (a.take (n - k)) = value β (a.take k) % β ^ (n - k) := by
      rw [value_take_mod' ha, value_take_mod' ha, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow β (by omega))]
    rw [tb, ta, a1, b1]
    exact mulders_mod (by omega) c1

end BigNumbers
