import BigNumbers.Fermat

/-!
# The transform's algebra

Sums over `0 ≤ i < n` (`sumUp`), the cyclic convolution of `K` numbers (`cyc`) and the negacyclic one (`negcyc`), and what the transform makes of
them modulo any number in which `ω^(K/2)` is −1: a step's sums and differences split a cyclic convolution of `2m` numbers into one of `m` and a
negacyclic one (`fold_sum`, `fold_difference`), the latter cyclic again when its numbers are taken times `ω^i` (`twist_right`), and so the way back
of the transform of a product of transforms is `K` times the convolution (`transforms_convolve`).
-/

namespace BigNumbers

/-- `f 0 + f 1 + … + f (n − 1)`. -/
def sumUp : (n : Nat) → (f : Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumUp n f + f n

theorem sumUp_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : sumUp n f = sumUp n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumUp_add (n : Nat) (f g : Nat → Int) : sumUp n (fun i => f i + g i) = sumUp n f + sumUp n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp, ih]; omega

theorem sumUp_sub (n : Nat) (f g : Nat → Int) : sumUp n (fun i => f i - g i) = sumUp n f - sumUp n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp, ih]; omega

theorem sumUp_mul (n : Nat) (c : Int) (f : Nat → Int) : sumUp n (fun i => c * f i) = c * sumUp n f := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp only [sumUp, ih]; rw [Int.mul_add]

theorem sumUp_split (m m' : Nat) (f : Nat → Int) : sumUp (m + m') f = sumUp m f + sumUp m' (fun i => f (m + i)) := by
  induction m' with
  | zero => simp [sumUp]
  | succ m' ih => rw [← Nat.add_assoc]; simp only [sumUp, ih]; omega

theorem sumUp_same {F n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → Same F (f i) (g i)) : Same F (sumUp n f) (sumUp n g) := by
  induction n with
  | zero => exact Same.refl _ _
  | succ n ih => exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

/-- The cyclic convolution of `K` numbers: the coefficient `l` of the product of polynomials modulo `y^K − 1`. -/
def cyc (K : Nat) (f g : Nat → Int) (l : Nat) : Int := sumUp K fun i => f i * g ((l + K - i) % K)

/-- The negacyclic one, modulo `y^m + 1`. -/
def negcyc (m : Nat) (f g : Nat → Int) (l : Nat) : Int := sumUp m fun i => f i * g ((l + m - i) % m) * (if i ≤ l then 1 else -1)

theorem mod_once {x n : Nat} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- **A step's sums:** the cyclic convolution of `2m` numbers at `l` and at `l + m` together is that of the sums of their halves. -/
theorem fold_sum {m l : Nat} (hl : l < m) (f g : Nat → Int) :
    cyc (2 * m) f g l + cyc (2 * m) f g (l + m) = cyc m (fun i => f i + f (i + m)) (fun i => g i + g (i + m)) l := by
  simp only [cyc]
  rw [show 2 * m = m + m by omega, sumUp_split, sumUp_split, ← sumUp_add, ← sumUp_add, ← sumUp_add]
  apply sumUp_congr
  intro i hi
  have j := Nat.mod_lt (l + m - i) (show 0 < m by omega)
  by_cases le : i ≤ l
  · have e1 : (l + (m + m) - i) % (m + m) = l - i := by rw [mod_once (by omega) (by omega)]; omega
    have e2 : (l + (m + m) - (m + i)) % (m + m) = l - i + m := by
      rw [Nat.mod_eq_of_lt (show l + (m + m) - (m + i) < m + m by omega)]; omega
    have e3 : (l + m + (m + m) - i) % (m + m) = l - i + m := by rw [mod_once (by omega) (by omega)]; omega
    have e4 : (l + m + (m + m) - (m + i)) % (m + m) = l - i := by rw [mod_once (by omega) (by omega)]; omega
    have e5 : (l + m - i) % m = l - i := by rw [mod_once (by omega) (by omega)]; omega
    rw [e1, e2, e3, e4, e5, Nat.add_comm m i]; grind
  · have e1 : (l + (m + m) - i) % (m + m) = l + m - i + m := by
      rw [Nat.mod_eq_of_lt (show l + (m + m) - i < m + m by omega)]; omega
    have e2 : (l + (m + m) - (m + i)) % (m + m) = l + m - i := by
      rw [Nat.mod_eq_of_lt (show l + (m + m) - (m + i) < m + m by omega)]; omega
    have e3 : (l + m + (m + m) - i) % (m + m) = l + m - i := by rw [mod_once (by omega) (by omega)]; omega
    have e4 : (l + m + (m + m) - (m + i)) % (m + m) = l + m - i + m := by
      rw [Nat.mod_eq_of_lt (show l + m + (m + m) - (m + i) < m + m by omega)]; omega
    have e5 : (l + m - i) % m = l + m - i := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3, e4, e5, Nat.add_comm m i]; grind

/-- **A step's differences:** the cyclic convolution of `2m` numbers at `l` less that at `l + m` is the negacyclic one of the differences of their
halves. -/
theorem fold_difference {m l : Nat} (hl : l < m) (f g : Nat → Int) :
    cyc (2 * m) f g l - cyc (2 * m) f g (l + m) = negcyc m (fun i => f i - f (i + m)) (fun i => g i - g (i + m)) l := by
  simp only [cyc, negcyc]
  rw [show 2 * m = m + m by omega, sumUp_split, sumUp_split]
  have r : ∀ a b c d : Int, a + b - (c + d) = a - c + (b - d) := by intros; omega
  rw [r, ← sumUp_sub, ← sumUp_sub, ← sumUp_add]
  apply sumUp_congr
  intro i hi
  by_cases le : i ≤ l
  · have e1 : (l + (m + m) - i) % (m + m) = l - i := by rw [mod_once (by omega) (by omega)]; omega
    have e2 : (l + (m + m) - (m + i)) % (m + m) = l - i + m := by
      rw [Nat.mod_eq_of_lt (show l + (m + m) - (m + i) < m + m by omega)]; omega
    have e3 : (l + m + (m + m) - i) % (m + m) = l - i + m := by rw [mod_once (by omega) (by omega)]; omega
    have e4 : (l + m + (m + m) - (m + i)) % (m + m) = l - i := by rw [mod_once (by omega) (by omega)]; omega
    have e5 : (l + m - i) % m = l - i := by rw [mod_once (by omega) (by omega)]; omega
    rw [e1, e2, e3, e4, e5, Nat.add_comm m i]; simp only [le, ite_true]; grind
  · have e1 : (l + (m + m) - i) % (m + m) = l + m - i + m := by
      rw [Nat.mod_eq_of_lt (show l + (m + m) - i < m + m by omega)]; omega
    have e2 : (l + (m + m) - (m + i)) % (m + m) = l + m - i := by
      rw [Nat.mod_eq_of_lt (show l + (m + m) - (m + i) < m + m by omega)]; omega
    have e3 : (l + m + (m + m) - i) % (m + m) = l + m - i := by rw [mod_once (by omega) (by omega)]; omega
    have e4 : (l + m + (m + m) - (m + i)) % (m + m) = l + m - i + m := by
      rw [Nat.mod_eq_of_lt (show l + m + (m + m) - (m + i) < m + m by omega)]; omega
    have e5 : (l + m - i) % m = l + m - i := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3, e4, e5, Nat.add_comm m i]; simp only [le, ite_false]; grind

/-- **A twist turns a negacyclic convolution into a cyclic one:** of numbers each times `ω^i`, where `ω^m` is −1. -/
theorem twist_right {F m l : Nat} (hl : l < m) {ω : Int} (hω : Same F (ω ^ m) (-1)) (f g : Nat → Int) :
    Same F (cyc m (fun i => f i * ω ^ i) (fun i => g i * ω ^ i) l) (ω ^ l * negcyc m f g l) := by
  simp only [cyc, negcyc]
  rw [← sumUp_mul]
  apply sumUp_same
  intro i hi
  by_cases le : i ≤ l
  · have e : (l + m - i) % m = l - i := by rw [mod_once (by omega) (by omega)]; omega
    rw [e]; simp only [le, ite_true]
    have p : ω ^ i * ω ^ (l - i) = ω ^ l := by rw [← Int.pow_add]; congr 1; omega
    exact ⟨0, by rw [Int.mul_zero, Int.add_zero, ← p]; grind⟩
  · have e : (l + m - i) % m = l + m - i := Nat.mod_eq_of_lt (by omega)
    rw [e]; simp only [le, ite_false]
    have p : ω ^ i * ω ^ (l + m - i) = ω ^ l * ω ^ m := by rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    have q := (Same.refl F (f i * g (l + m - i) * ω ^ l)).mul hω
    refine Same.trans ⟨0, ?_⟩ (q.trans ⟨0, ?_⟩)
    · rw [Int.mul_zero, Int.add_zero]
      have : f i * ω ^ i * (g (l + m - i) * ω ^ (l + m - i)) = f i * g (l + m - i) * (ω ^ i * ω ^ (l + m - i)) := by grind
      rw [this, p]; grind
    · rw [Int.mul_zero, Int.add_zero]; grind

/-! ## The transform and its way back, on numbers -/

/-- A step: the sums of the halves, and their differences times `ω^i`. -/
def halvesV (ω : Int) (xs : List Int) : List Int × List Int :=
  let h := xs.length / 2
  ((List.range h).map (fun i => xs.getD i 0 + xs.getD (i + h) 0), (List.range h).map (fun i => (xs.getD i 0 - xs.getD (i + h) 0) * ω ^ i))

/-- The transform of `2^k` numbers by `ω`, a step, and then that of each half by `ω²`. -/
def fwdV (ω : Int) : (k : Nat) → List Int → List Int
  | 0, xs => xs
  | k + 1, xs => let p := halvesV ω xs; fwdV (ω * ω) k p.1 ++ fwdV (ω * ω) k p.2

/-- Its way back, by `ι`, which is `1/ω`: that of each half by `ι²`, and then a step's sums and differences, the second half times `ι^i`. -/
def bwdV (ι : Int) : (k : Nat) → List Int → List Int
  | 0, xs => xs
  | k + 1, xs =>
    let h := xs.length / 2
    let P := bwdV (ι * ι) k (xs.take h)
    let Q := bwdV (ι * ι) k (xs.drop h)
    (List.range h).map (fun i => P.getD i 0 + ι ^ i * Q.getD i 0) ++ (List.range h).map (fun i => P.getD i 0 - ι ^ i * Q.getD i 0)

theorem fwdV_length (ω : Int) (k : Nat) {xs : List Int} (h : xs.length = 2 ^ k) : (fwdV ω k xs).length = 2 ^ k := by
  induction k generalizing ω xs with
  | zero => exact h
  | succ k ih =>
    simp only [fwdV, halvesV, List.length_append]
    rw [ih _ (by simp [h, Nat.pow_succ]), ih _ (by simp [h, Nat.pow_succ])]; rw [Nat.pow_succ]; omega

theorem bwdV_length (ι : Int) (k : Nat) {xs : List Int} (h : xs.length = 2 ^ k) : (bwdV ι k xs).length = 2 ^ k := by
  cases k with
  | zero => exact h
  | succ k => simp only [bwdV, List.length_append, List.length_map, List.length_range, h, Nat.pow_succ]; omega

theorem cyc_congr {K : Nat} {f f' g g' : Nat → Int} (hf : ∀ i, i < K → f i = f' i) (hg : ∀ i, i < K → g i = g' i) (l : Nat) :
    cyc K f g l = cyc K f' g' l := by
  simp only [cyc]
  apply sumUp_congr
  intro i hi
  rw [hf i hi, hg _ (Nat.mod_lt _ (by omega))]

theorem negcyc_congr {m : Nat} {f f' g g' : Nat → Int} (hf : ∀ i, i < m → f i = f' i) (hg : ∀ i, i < m → g i = g' i) (l : Nat) :
    negcyc m f g l = negcyc m f' g' l := by
  simp only [negcyc]
  apply sumUp_congr
  intro i hi
  rw [hf i hi, hg _ (Nat.mod_lt _ (by omega))]

theorem getD_range_map {h i : Nat} (f : Nat → Int) (hi : i < h) : ((List.range h).map f).getD i 0 = f i := by
  simp [List.getD, hi]

theorem getD_append_left {a b : List Int} {i : Nat} (h : i < a.length) : (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_append_right {a b : List Int} {i : Nat} (h : a.length ≤ i) : (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  simp [List.getD, List.getElem?_append_right h]

theorem getD_zipWith {a b : List Int} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith (· * ·) a b).getD i 0 = a.getD i 0 * b.getD i 0 := by
  simp [List.getD, List.getElem?_zipWith, ha, hb]

/-- The last step of the way back: from those of the halves, the sums and the differences of the convolutions. -/
theorem butterfly_algebra {F : Nat} {p q c d t ι ω : Int} (hp : Same F p (t * (c + d))) (hq : Same F q (t * (ω * (c - d))))
    (hι : Same F (ι * ω) 1) : Same F (p + ι * q) ((t + t) * c) ∧ Same F (p - ι * q) ((t + t) * d) := by
  have a := (Same.refl F (t * (c - d))).mul hι
  have q' := (Same.refl F ι).mul hq
  have e : ι * (t * (ω * (c - d))) = t * (c - d) * (ι * ω) := by grind
  rw [e] at q'
  have q'' := q'.trans a
  constructor
  · exact (hp.add q'').trans ⟨0, by grind⟩
  · exact (hp.sub q'').trans ⟨0, by grind⟩

theorem one_pow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih]; rfl

/-- **The way back of the transform of a product of transforms is `2^k` times the cyclic convolution,** modulo a number where `ω^(2^(k−1))` is −1
and `ι·ω` is 1. -/
theorem transforms_convolve {F : Nat} (k : Nat) {ω ι : Int} (hω : k = 0 ∨ Same F (ω ^ 2 ^ (k - 1)) (-1)) (hι : Same F (ι * ω) 1) {X Y : List Int}
    (hX : X.length = 2 ^ k) (hY : Y.length = 2 ^ k) {l : Nat} (hl : l < 2 ^ k) :
    Same F ((bwdV ι k (List.zipWith (· * ·) (fwdV ω k X) (fwdV ω k Y))).getD l 0) (2 ^ k * cyc (2 ^ k) (X.getD · 0) (Y.getD · 0) l) := by
  induction k generalizing ω ι X Y l with
  | zero =>
    have l0 : l = 0 := by simp at hl; omega
    subst l0
    simp only [fwdV, bwdV, Nat.pow_zero, cyc, sumUp, Int.zero_add]
    rw [getD_zipWith (by omega) (by omega)]
    exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m := ⟨_, rfl⟩
    have m0 : 0 < m := hm ▸ Nat.pow_pos (by decide)
    have K : 2 ^ (k + 1) = 2 * m := by rw [Nat.pow_succ, hm]; omega
    have hω' : Same F (ω ^ m) (-1) := by
      rcases hω with h | h
      · omega
      · simpa [hm] using h
    -- the halves of both
    simp only [fwdV]
    have hx2 : X.length / 2 = m := by rw [hX, K]; omega
    have hy2 : Y.length / 2 = m := by rw [hY, K]; omega
    simp only [halvesV, hx2, hy2]
    generalize hUX : (List.range m).map (fun i => X.getD i 0 + X.getD (i + m) 0) = UX
    generalize hVX : (List.range m).map (fun i => (X.getD i 0 - X.getD (i + m) 0) * ω ^ i) = VX
    generalize hUY : (List.range m).map (fun i => Y.getD i 0 + Y.getD (i + m) 0) = UY
    generalize hVY : (List.range m).map (fun i => (Y.getD i 0 - Y.getD (i + m) 0) * ω ^ i) = VY
    have lUX : UX.length = 2 ^ k := by rw [← hUX, hm]; simp
    have lVX : VX.length = 2 ^ k := by rw [← hVX, hm]; simp
    have lUY : UY.length = 2 ^ k := by rw [← hUY, hm]; simp
    have lVY : VY.length = 2 ^ k := by rw [← hVY, hm]; simp
    have fa := fwdV_length (ω * ω) k lUX
    have fb := fwdV_length (ω * ω) k lVX
    have fc := fwdV_length (ω * ω) k lUY
    have fd := fwdV_length (ω * ω) k lVY
    rw [List.zipWith_append (by rw [fa, fc])]
    simp only [bwdV]
    have lz : (List.zipWith (· * ·) (fwdV (ω * ω) k UX) (fwdV (ω * ω) k UY) ++ List.zipWith (· * ·) (fwdV (ω * ω) k VX) (fwdV (ω * ω) k VY)).length / 2 = m := by
      simp [fa, fb, fc, fd, hm]; omega
    rw [lz]
    have lt : (List.zipWith (· * ·) (fwdV (ω * ω) k UX) (fwdV (ω * ω) k UY)).length = m := by simp [fa, fc, hm]
    rw [List.take_left' lt, List.drop_left' lt]
    -- each half by `ω²`
    have hω2 : k = 0 ∨ Same F ((ω * ω) ^ 2 ^ (k - 1)) (-1) := by
      rcases Nat.eq_zero_or_pos k with z | p
      · exact .inl z
      · right
        have : (ω * ω) ^ 2 ^ (k - 1) = ω ^ m := by
          rw [Int.mul_pow, ← Int.pow_add, ← hm]; congr 1; rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
        rw [this]; exact hω'
    have hι2 : Same F (ι * ι * (ω * ω)) 1 := by
      have := hι.mul hι
      refine Same.trans ⟨0, by grind⟩ this |>.trans ⟨0, by simp⟩
    have P (i : Nat) (hi : i < m) := ih hω2 hι2 lUX lUY (l := i) (by omega)
    have Q (i : Nat) (hi : i < m) := ih hω2 hι2 lVX lVY (l := i) (by omega)
    rw [hm] at P Q
    generalize bwdV (ι * ι) k (List.zipWith (· * ·) (fwdV (ω * ω) k UX) (fwdV (ω * ω) k UY)) = PP at *
    generalize bwdV (ι * ι) k (List.zipWith (· * ·) (fwdV (ω * ω) k VX) (fwdV (ω * ω) k VY)) = QQ at *
    -- the halves' convolutions, by those of `2m` numbers
    have cu (i : Nat) (hi : i < m) : cyc m (UX.getD · 0) (UY.getD · 0) i = cyc (2 * m) (X.getD · 0) (Y.getD · 0) i + cyc (2 * m) (X.getD · 0) (Y.getD · 0) (i + m) := by
      rw [fold_sum hi]
      apply cyc_congr <;> intro j hj
      · rw [← hUX, getD_range_map _ hj]
      · rw [← hUY, getD_range_map _ hj]
    have cv (i : Nat) (hi : i < m) : Same F (cyc m (VX.getD · 0) (VY.getD · 0) i)
        (ω ^ i * (cyc (2 * m) (X.getD · 0) (Y.getD · 0) i - cyc (2 * m) (X.getD · 0) (Y.getD · 0) (i + m))) := by
      rw [fold_difference hi]
      have e : cyc m (VX.getD · 0) (VY.getD · 0) i = cyc m (fun j => (X.getD j 0 - X.getD (j + m) 0) * ω ^ j) (fun j => (Y.getD j 0 - Y.getD (j + m) 0) * ω ^ j) i := by
        apply cyc_congr <;> intro j hj
        · rw [← hVX, getD_range_map _ hj]
        · rw [← hVY, getD_range_map _ hj]
      rw [e]
      exact twist_right hi hω' _ _
    rw [K] at hl ⊢
    have lp : ((List.range m).map fun i => PP.getD i 0 + ι ^ i * QQ.getD i 0).length = m := by simp
    have il (l : Nat) : Same F (ι ^ l * ω ^ l) 1 := by rw [← Int.mul_pow]; exact (hι.pow l).trans ⟨0, by rw [one_pow]; simp⟩
    have two : (2 : Int) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Int.pow_succ]; omega
    have both (i : Nat) (hi : i < m) := by
      have p := P i hi
      rw [cu i hi] at p
      have q := (Q i hi).trans ((Same.refl F (2 ^ k : Int)).mul (cv i hi))
      exact butterfly_algebra p q (il i)
    rw [two]
    clear ih P Q cu cv hUX hVX hUY hVY fa fb fc fd lz lt hω2 hι2 hX hY hx2 hy2 lUX lVX lUY lVY il hω hω'
    by_cases low : l < m
    · rw [getD_append_left (by rw [lp]; exact low), getD_range_map _ low]
      exact (both l low).1
    · have l' : l - m < m := by omega
      have ll : ((List.range m).map fun i => PP.getD i 0 + ι ^ i * QQ.getD i 0).length ≤ l := by rw [lp]; omega
      rw [getD_append_right ll, lp, getD_range_map (fun i => PP.getD i 0 - ι ^ i * QQ.getD i 0) l']
      have h := (both (l - m) l').2
      have e : l - m + m = l := by omega
      rw [e] at h
      exact h

/-! ## The product modulo `x^K + 1` -/

theorem sumUp_zeros (m : Nat) : sumUp m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumUp, ih]; rfl

theorem sumUp_comm (n m : Nat) (f : Nat → Nat → Int) : sumUp n (fun i => sumUp m (fun j => f i j)) = sumUp m (fun j => sumUp n (fun i => f i j)) := by
  induction n with
  | zero => rw [sumUp]; exact (sumUp_zeros m).symm
  | succ n ih => rw [sumUp, ih, ← sumUp_add]; rfl

theorem sumUp_mul_right (n : Nat) (c : Int) (f : Nat → Int) : sumUp n (fun i => f i * c) = sumUp n f * c := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp only [sumUp, ih]; rw [Int.add_mul]

/-- A sum over `l` of what's at `(l − i) mod K` is the sum. -/
theorem sumUp_rotate {K i : Nat} (hi : i < K) (g : Nat → Int) : sumUp K (fun l => g ((l + K - i) % K)) = sumUp K g := by
  obtain ⟨d, rfl⟩ : ∃ d, K = i + d := ⟨K - i, by omega⟩
  rw [sumUp_split, sumUp_split i d g]
  have a : sumUp i (fun l => g ((l + (i + d) - i) % (i + d))) = sumUp i (fun l => g (d + l)) := by
    apply sumUp_congr; intro l hl; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have b : sumUp d (fun l => g ((i + l + (i + d) - i) % (i + d))) = sumUp d g := by
    apply sumUp_congr; intro l hl; congr 1; rw [mod_once (by omega) (by omega)]; omega
  rw [a, b]
  have c := sumUp_split d i g
  have e := sumUp_split i d g
  rw [Nat.add_comm d i] at c
  omega

/-- **The product of two polynomials modulo `x^K + 1` has the negacyclic convolution as its coefficients,** for any `x` whose `K`-th power is −1
modulo a number. -/
theorem negacyclic_product {F K : Nat} {x : Int} (hx : Same F (x ^ K) (-1)) (a b : Nat → Int) :
    Same F (sumUp K (fun l => x ^ l * negcyc K a b l)) (sumUp K (fun i => a i * x ^ i) * sumUp K (fun j => b j * x ^ j)) := by
  rw [← sumUp_mul_right]
  simp only [negcyc]
  have e : sumUp K (fun l => x ^ l * sumUp K (fun i => a i * b ((l + K - i) % K) * if i ≤ l then 1 else -1))
      = sumUp K (fun i => sumUp K (fun l => x ^ l * (a i * b ((l + K - i) % K) * if i ≤ l then 1 else -1))) := by
    rw [← sumUp_comm]; apply sumUp_congr; intro l _; rw [← sumUp_mul]
  rw [e]
  apply sumUp_same
  intro i hi
  rw [← sumUp_mul, ← sumUp_rotate hi (fun j => a i * x ^ i * (b j * x ^ j))]
  apply sumUp_same
  intro l hl
  by_cases le : i ≤ l
  · have j : (l + K - i) % K = l - i := by rw [mod_once (by omega) (by omega)]; omega
    rw [j]; simp only [le, ite_true]
    refine ⟨0, ?_⟩
    have : x ^ l = x ^ i * x ^ (l - i) := by rw [← Int.pow_add]; congr 1; omega
    rw [this]; grind
  · have j : (l + K - i) % K = l + K - i := Nat.mod_eq_of_lt (by omega)
    rw [j]; simp only [le, ite_false]
    have p : x ^ i * x ^ (l + K - i) = x ^ l * x ^ K := by rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    have q := (Same.refl F (a i * b (l + K - i) * x ^ l)).mul hx
    refine Same.trans ⟨0, by grind⟩ (q.symm.trans ⟨0, ?_⟩)
    rw [Int.mul_zero, Int.add_zero]
    have : a i * x ^ i * (b (l + K - i) * x ^ (l + K - i)) = a i * b (l + K - i) * (x ^ i * x ^ (l + K - i)) := by grind
    rw [this, p]; grind

end BigNumbers
