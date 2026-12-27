import BigNumbers.ByOne
import BigNumbers.Sums

/-!
# The remainder alone, by one limb

A number leaves by `d` what the sum of its limbs leaves, each times what `β^i` leaves in its place `i`. `rem_limb` takes the limbs of a long number so, some
at a time: what's left of those above goes into the next sum (`folded_right`). `remLimb_right` has it for every number and every divisor, whichever way is
taken from how many limbs on.

| here | in the code | as read |
|---|---|---|
| `leftBy`, `leftOf` | `engines/slean-base/src/mag/div.rs` `left_by` | `5d5b1ca6` |
| `addProducts`, `foldSum`, `foldLoop`, `folded` | `engines/slean-base/src/mag/div.rs` `folded` | `5c0916b0` |
| `foldsAs` | `engines/slean-base/src/mag/div.rs` `rest_of_many` | `1bd21e64` |
| `remLimb`, `foldsAs` | `engines/slean-base/src/mag/div.rs` `rest_by_limb` | `88cc1b14` |
| `remLimb` | `engines/slean-base/src/mag/div.rs` `rem_limb` | `691a32f1` |
-/

namespace BigNumbers

/-! ## What the powers of `β` leave -/

/-- `left_by`'s loop: from `x`, what `β^i` leaves for one `i`, shifted as the divisor `d` is, that for the next `n`, shifted back. -/
def leftBy (w s d v : Nat) : (n : Nat) → (x : Nat) → List Nat
  | 0, _ => []
  | n + 1, x => let y := (div2by1 (2 ^ w) x 0 d v).2; (y >>> s) :: leftBy w s d v n y

/-- `left_by`: what `β^i` leaves by `d`, for the first `n` numbers `i` from 1 on. -/
def leftOf (w d n : Nat) : List Nat :=
  let s := leading w d
  leftBy w s (d * 2 ^ s) (reciprocal (2 ^ w) (d * 2 ^ s)) n ((if 1 < d then 1 else 0) * 2 ^ s)

/-- What `β^i` leaves, one number after the other from `i = m` on. -/
def Powers (β d : Nat) : (m : Nat) → List Nat → Prop
  | _, [] => True
  | m, p :: ps => p = β ^ m % d ∧ Powers β d (m + 1) ps

theorem Powers.drop {β d m : Nat} {ps : List Nat} (h : Powers β d m ps) (n : Nat) : Powers β d (m + n) (ps.drop n) := by
  induction n generalizing m ps with
  | zero => simpa using h
  | succ n ih => cases ps with
    | nil => simp [Powers]
    | cons p ps => have := ih h.2; rwa [show m + 1 + n = m + (n + 1) by omega] at this

theorem leftOf_right {w d : Nat} (hd : 0 < d) (lt : d < 2 ^ w) (n : Nat) : Powers (2 ^ w) d 1 (leftOf w d n) ∧ (leftOf w d n).length = n := by
  obtain ⟨hs, ltn, norm⟩ := leading_right hd lt
  simp only [leftOf]
  generalize leading w d = s at *
  have pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hβ : 0 < 2 ^ w := Nat.two_pow_pos w
  have start : (if 1 < d then 1 else 0) = (2 ^ w) ^ 0 % d := by
    rw [Nat.pow_zero]
    split
    · exact (Nat.mod_eq_of_lt (by assumption)).symm
    · rw [show d = 1 by omega]
  rw [start]
  have all (m : Nat) : Powers (2 ^ w) d (m + 1) (leftBy w s (d * 2 ^ s) (reciprocal (2 ^ w) (d * 2 ^ s)) n ((2 ^ w) ^ m % d * 2 ^ s))
      ∧ (leftBy w s (d * 2 ^ s) (reciprocal (2 ^ w) (d * 2 ^ s)) n ((2 ^ w) ^ m % d * 2 ^ s)).length = n := by
    induction n generalizing m with
    | zero => simp [leftBy, Powers]
    | succ n ih =>
      have next : (div2by1 (2 ^ w) ((2 ^ w) ^ m % d * 2 ^ s) 0 (d * 2 ^ s) (reciprocal (2 ^ w) (d * 2 ^ s))).2 = (2 ^ w) ^ (m + 1) % d * 2 ^ s := by
        rw [div2by1_right ltn norm (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hd) pos) hβ]
        show ((2 ^ w) ^ m % d * 2 ^ s * 2 ^ w + 0) % (d * 2 ^ s) = _
        rw [Nat.add_zero, Nat.mul_right_comm, Nat.mul_mod_mul_right, Nat.pow_succ, Nat.mod_mul_mod]
      obtain ⟨h, l⟩ := ih (m + 1)
      simp only [leftBy, next, Powers, List.length_cons, l]
      exact ⟨⟨by rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ pos], h⟩, trivial⟩
  exact all 0

/-! ## A sum of products -/

/-- The sum's loop: `x·y`, two limbs, is added to the limbs `r` for each `x` of a number's limbs, `y` being what's left in its place. -/
def addProducts (β : Nat) : (xs ys r : List Nat) → List Nat
  | x :: xs, y :: ys, r => addProducts β xs ys (sum β r [x * y % β, x * y / β]).1
  | _, _, r => r

/-- As long as the sum has room in the limbs that there are, nothing is lost; and it's worth as much modulo `d` as the limbs in their places are. -/
theorem addProducts_right {β d m K : Nat} (hβ : 1 < β) (hd : 0 < d) (lt : d < β) (hK : 2 ≤ K) {xs ys r : List Nat} (hx : Limbs β xs) (hy : Powers β d m ys)
    (h : xs.length ≤ ys.length) (hr : Limbs β r) (lr : r.length = K) (room : value β r + xs.length * ((β - 1) * (d - 1)) < β ^ K) :
    value β (addProducts β xs ys r) % d = (value β r + β ^ m * value β xs) % d
      ∧ value β (addProducts β xs ys r) ≤ value β r + xs.length * ((β - 1) * (d - 1)) ∧ (addProducts β xs ys r).length = K
      ∧ Limbs β (addProducts β xs ys r) := by
  induction xs generalizing m ys r with
  | nil => simp [addProducts, value, hr, lr]
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨x1, hx⟩ := Limbs.cons.1 hx
      obtain ⟨y1, hy⟩ := hy
      have y2 : y < d := y1 ▸ Nat.mod_lt _ hd
      have most : x * y ≤ (β - 1) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
      have two : Limbs β [x * y % β, x * y / β] := by
        refine Limbs.cons.2 ⟨Nat.mod_lt _ (by omega), Limbs.cons.2 ⟨?_, .nil⟩⟩
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt (Nat.lt_trans y2 lt))) (Nat.mul_lt_mul_of_pos_right x1 (by omega))
      have vt : value β [x * y % β, x * y / β] = x * y := by simp only [value, Nat.mul_zero, Nat.add_zero]; exact Nat.mod_add_div _ _
      obtain ⟨v, l, s⟩ := sum_right hβ (show [x * y % β, x * y / β].length ≤ r.length by simp; omega) hr two
      rw [vt, lr] at v
      simp only [List.length_cons, Nat.succ_mul] at room ⊢
      have none : (sum β r [x * y % β, x * y / β]).2 = false := by
        cases c : (sum β r [x * y % β, x * y / β]).2
        · rfl
        · rw [c, Bool.toNat_true, Nat.mul_one] at v; omega
      rw [none, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at v
      obtain ⟨e, le, l', s'⟩ := ih hx hy (by simpa using h) s (l.trans lr) (by rw [v]; omega)
      simp only [addProducts]
      refine ⟨?_, by omega, l', s'⟩
      rw [e, v]
      -- `x·y` leaves what `x·β^m` does
      have g : value β r + β ^ m * value β (x :: xs) = x * β ^ m + (value β r + β ^ (m + 1) * value β xs) := by simp only [value, Nat.pow_succ]; grind
      rw [g, show value β r + x * y + β ^ (m + 1) * value β xs = x * y + (value β r + β ^ (m + 1) * value β xs) by omega, Nat.add_mod, Nat.add_mod (x * β ^ m), y1,
        Nat.mul_mod_mod]

/-- `folded`'s sum: some limbs of the number, and above them the `K` that those before have become. -/
def foldSum (β K N : Nat) (left part above : List Nat) : List Nat :=
  let r := match part with
    | x :: more => addProducts β more left (x :: List.replicate (K - 1) 0)
    | [] => List.replicate K 0
  addProducts β above (left.drop (N - 1)) r

theorem foldSum_right {β d K N : Nat} (hβ : 1 < β) (hd : 0 < d) (lt : d < β) (hK : 2 ≤ K) (hN : 1 ≤ N) (fits : (N + K - 1) * (d - 1) < β ^ (K - 1))
    {left part above : List Nat} (hl : Powers β d 1 left) (ll : left.length = N + K - 1) (hp : Limbs β part) (lp : part.length ≤ N) (ha : Limbs β above)
    (la : above.length = K) (whole : part.length = N ∨ value β above = 0) :
    value β (foldSum β K N left part above) % d = value β (part ++ above) % d ∧ (foldSum β K N left part above).length = K
      ∧ Limbs β (foldSum β K N left part above) := by
  -- all products and the lowest limb are below `β^K`
  have most : (β - 1) + (N + K - 1) * ((β - 1) * (d - 1)) < β ^ K := by
    have a : (N + K - 1) * ((β - 1) * (d - 1)) = (β - 1) * ((N + K - 1) * (d - 1)) := by grind
    have b := Nat.mul_le_mul_left (β - 1) fits
    have c : β ^ K = β * β ^ (K - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have e : β * β ^ (K - 1) = (β - 1) * β ^ (K - 1) + β ^ (K - 1) := by rw [← Nat.succ_mul]; congr 1; omega
    have : 0 < β ^ (K - 1) := Nat.pow_pos (by omega)
    rw [Nat.mul_succ] at b
    omega
  have first : ∃ r, foldSum β K N left part above = addProducts β above (left.drop (N - 1)) r ∧ value β r % d = value β part % d
      ∧ value β r ≤ (β - 1) + (N - 1) * ((β - 1) * (d - 1)) ∧ r.length = K ∧ Limbs β r := by
    cases part with
    | nil => exact ⟨List.replicate K 0, rfl, by simp [value_zeros, value], by rw [value_zeros]; exact Nat.zero_le _, by simp, .zeros (by omega) K⟩
    | cons x more =>
      obtain ⟨x1, hp⟩ := Limbs.cons.1 hp
      simp only [List.length_cons] at lp
      have v : value β (x :: List.replicate (K - 1) 0) = x := by simp [value, value_zeros]
      have fewer : more.length * ((β - 1) * (d - 1)) ≤ (N - 1) * ((β - 1) * (d - 1)) := Nat.mul_le_mul_right _ (by omega)
      have fewer' : (N - 1) * ((β - 1) * (d - 1)) ≤ (N + K - 1) * ((β - 1) * (d - 1)) := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨e, le, l, s⟩ := addProducts_right (K := K) hβ hd lt hK hp hl (by omega) (r := x :: List.replicate (K - 1) 0)
        (Limbs.cons.2 ⟨x1, .zeros (by omega) _⟩) (by simp; omega) (by rw [v]; omega)
      rw [v] at e le
      exact ⟨addProducts β more left (x :: List.replicate (K - 1) 0), rfl, by rw [e, Nat.pow_one, value], by omega, l, s⟩
  obtain ⟨r, e, v, le, lr, s⟩ := first
  rw [e]
  have parts : (N + K - 1) * ((β - 1) * (d - 1)) = (N - 1) * ((β - 1) * (d - 1)) + K * ((β - 1) * (d - 1)) := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨e', _, l', s'⟩ := addProducts_right (K := K) hβ hd lt hK ha (hl.drop (N - 1)) (by simp; omega) s lr (by rw [la]; omega)
  refine ⟨?_, l', s'⟩
  rw [e', value_append, show 1 + (N - 1) = N by omega, Nat.add_mod, v, ← Nat.add_mod]
  rcases whole with g | g
  · rw [g]
  · rw [g, Nat.mul_zero, Nat.mul_zero]

/-! ## A number of any length -/

/-- `folded`'s loop: `N` limbs at a time, those above them first, of which there may be fewer. -/
def foldLoop (β K N : Nat) (left : List Nat) : (fuel : Nat) → (a : List Nat) → List Nat
  | 0, _ => List.replicate K 0
  | fuel + 1, a =>
    if a.length < N then foldSum β K N left a (List.replicate K 0)
    else foldSum β K N left (a.take N) (foldLoop β K N left fuel (a.drop N))

theorem foldLoop_right {β d K N : Nat} (hβ : 1 < β) (hd : 0 < d) (lt : d < β) (hK : 2 ≤ K) (hN : 1 ≤ N) (fits : (N + K - 1) * (d - 1) < β ^ (K - 1))
    {left : List Nat} (hl : Powers β d 1 left) (ll : left.length = N + K - 1) (fuel : Nat) {a : List Nat} (ha : Limbs β a) (h : a.length < fuel) :
    value β (foldLoop β K N left fuel a) % d = value β a % d ∧ (foldLoop β K N left fuel a).length = K ∧ Limbs β (foldLoop β K N left fuel a) := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    simp only [foldLoop]
    split
    · obtain ⟨e, l, s⟩ := foldSum_right hβ hd lt hK hN fits hl ll ha (by omega) (.zeros (by omega) K) (by simp) (.inr (value_zeros K))
      refine ⟨?_, l, s⟩
      rw [e, value_append, value_zeros, Nat.mul_zero, Nat.add_zero]
    · have la : (a.take N).length = N := by simp; omega
      obtain ⟨e, l, s⟩ := ih (ha.drop N) (by simp; omega)
      obtain ⟨e', l', s'⟩ := foldSum_right hβ hd lt hK hN fits hl ll (ha.take N) (by omega) s l (.inl la)
      refine ⟨?_, l', s'⟩
      rw [e', value_append, value_take_drop a N, Nat.add_mod, Nat.mul_mod, e, ← Nat.mul_mod, ← Nat.add_mod]

/-- `folded`: `N` limbs at a time, and `K` for what's left. -/
def folded (w N K : Nat) (a : List Nat) (d : Nat) : Nat :=
  (byLimb w 0 (foldLoop (2 ^ w) K N (leftOf w d (N + K - 1)) (a.length + 1) a) K d).2

/-- **`folded` gives the remainder,** for a number of any length, however many limbs are taken at a time, where the sum has room in `K` limbs. -/
theorem folded_right {w N K : Nat} (hK : 2 ≤ K) (hN : 1 ≤ N) {a : List Nat} (ha : Limbs (2 ^ w) a) {d : Nat} (hd : 0 < d) (lt : d < 2 ^ w)
    (fits : (N + K - 1) * (d - 1) < (2 ^ w) ^ (K - 1)) : folded w N K a d = value (2 ^ w) a % d := by
  obtain ⟨hl, ll⟩ := leftOf_right hd lt (N + K - 1)
  obtain ⟨e, l, s⟩ := foldLoop_right (by omega) hd lt hK hN fits hl ll (a.length + 1) ha (Nat.lt_succ_self _)
  have r := value_lt s
  rw [l] at r
  rw [folded, (byLimb_right 0 s hd lt (by omega) (Nat.lt_of_lt_of_le r (Nat.le_mul_of_pos_left _ hd))).2.1, e]

/-- `rem_limb`'s choice, for limbs of `w` bits: how many limbs at a time and how many for what's left, or none for [`byLimb`]. From how many limbs on which way is
taken (`fours`, `sixes`, `wide`) can be chosen as one likes. -/
def foldsAs (w fours sixes wide n d : Nat) : Option (Nat × Nat) :=
  if fours ≤ n ∧ (wide ≤ n ∨ d ≤ (2 ^ w - 1) / 5) then
    if sixes ≤ n ∧ d ≤ (2 ^ w - 1) / 7 then some (6, 2)
    else if d ≤ (2 ^ w - 1) / 5 then some (4, 2)
    else some (4, 3)
  else none

/-- `rem_limb`. -/
def remLimb (w fours sixes wide : Nat) (a : List Nat) (d : Nat) : Nat :=
  match foldsAs w fours sixes wide a.length d with
  | some (n, k) => folded w n k a d
  | none => let k := digits a [d]; (byLimb w (if k < 8 then 0 else k / 2) a k d).2

/-- **`rem_limb` gives the remainder,** for any number and any limb above 0. -/
theorem remLimb_right {w fours sixes wide : Nat} (hw : 3 ≤ w) {a : List Nat} (ha : Limbs (2 ^ w) a) {d : Nat} (hd : 0 < d) (lt : d < 2 ^ w) :
    remLimb w fours sixes wide a d = value (2 ^ w) a % d := by
  have hβ : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by omega) hw
  simp only [remLimb]
  split
  · rename_i n k h
    simp only [foldsAs] at h
    split at h
    · split at h
      · rename_i c
        obtain ⟨rfl, rfl⟩ : 6 = n ∧ 2 = k := by simpa using h
        exact folded_right (by omega) (by omega) ha hd lt (by simp only [Nat.reduceAdd, Nat.reduceSub, Nat.pow_one]; omega)
      · split at h
        · rename_i c
          obtain ⟨rfl, rfl⟩ : 4 = n ∧ 2 = k := by simpa using h
          exact folded_right (by omega) (by omega) ha hd lt (by simp only [Nat.reduceAdd, Nat.reduceSub, Nat.pow_one]; omega)
        · obtain ⟨rfl, rfl⟩ : 4 = n ∧ 3 = k := by simpa using h
          refine folded_right (by omega) (by omega) ha hd lt ?_
          simp only [Nat.reduceAdd, Nat.reduceSub]
          have : 8 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hβ
          rw [Nat.pow_succ, Nat.pow_one]; omega
    · exact absurd h (by simp)
  · obtain ⟨room, hk, _⟩ := byLimb_digits ha hd lt
    exact (byLimb_right _ ha hd lt hk room).2.1

end BigNumbers
