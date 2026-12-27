import BigNumbers.Gcd
import BigNumbers.Signs

/-!
# Lehmer's steps

`gcd_by` takes numbers of more than two limbs down by Lehmer's steps, as GMP's manual has them ("Lehmer's algorithm"): a half-gcd of the top two
limbs of both gives a matrix of single limbs, which is applied to both numbers in one pass. **Why the result is right whatever the top limbs give:**
the cosequences of any quotients make a matrix of determinant ±1 (`start_det`), and such a matrix keeps the gcd (`gcd_unimodular`); both numbers
are computed exactly, with a carry that may be below 0 and that an `i128` holds, or said to be below 0 (`applyInto_right`); and a step is taken only
where both numbers get smaller, the larger first, so that the loop ends (`lehmerLoop_right`). Which quotients the top limbs give, and where they
stop, is `lehmer_simulate`'s, and isn't asked for here: `qs` stands for it (the code takes none that makes an entry `2^63` or more, `Lehmer::step`).
Nor is the order in which the two come out: the larger is put first. A division where they give none is taken for what it is; the half-gcds'
rounds for numbers of 1,500 limbs and more come in as `gcdBy_right`'s `hgcd`, with what `HalfGcd.lean` proves of them (`halfGcds_right`,
`gcdMag_proved`).

| here | in the code | as read |
|---|---|---|
| `signedStep`, `signedLoop`, `bothLoop`, `padTo`, `applyInto` | `engines/slean-base/src/mag/gcd.rs` `apply_into` | `04501dc9` |
| `cosequence` | `engines/slean-base/src/mag/gcd.rs` `Lehmer::step` | `4075b880` |
| `cosequence`, `start` | `engines/slean-base/src/mag/gcd.rs` `lehmer_simulate` | `eb62c10e` |
| `lehmerStep` | `engines/slean-base/src/mag/gcd.rs` `lehmer_step` | `29ee4ba9` |
| `lehmerLoop` (a division) | `engines/slean-base/src/mag/gcd.rs` `Four::divide` | `e49ef729` |
| `lehmerLoop`, `gcdTail`, `gcdBy` | `engines/slean-base/src/mag/gcd.rs` `gcd_by` | `bf5ddfac` |
-/

namespace BigNumbers

/-! ## The matrix applied to both numbers -/

/-- `apply_into`'s step on the limbs `s` and `t`: of `v = a·s - b·t + c`, an `i128` in the code, the limb `v as u64` and the carry `v >> 64`, which
may be below 0. -/
def signedStep (β a b s t : Nat) (c : Int) : Nat × Int :=
  let v : Int := (a : Int) * s - (b : Int) * t + c
  ((v % β).toNat, v / β)

/-- **A step is `a·s - b·t + c`**: where `a` and `b` are below `2^63` and the carry is from `-2^63` on and below `2^63`, `v` lies strictly between
`-2^127` and `2^127` (an `i128` holds it, and both products, each below `2^127`), and so does the next carry. -/
theorem signedStep_right {a b s t : Nat} {c : Int} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hs : s < 2 ^ 64) (ht : t < 2 ^ 64)
    (lc : -2 ^ 63 ≤ c) (hc : c < 2 ^ 63) :
    let r := signedStep (2 ^ 64) a b s t c
    (r.1 : Int) + 2 ^ 64 * r.2 = (a : Int) * s - (b : Int) * t + c ∧ r.1 < 2 ^ 64 ∧ -2 ^ 63 ≤ r.2 ∧ r.2 < 2 ^ 63
      ∧ (a : Int) * s < 2 ^ 127 ∧ (b : Int) * t < 2 ^ 127
      ∧ -2 ^ 127 < (a : Int) * s - (b : Int) * t + c ∧ (a : Int) * s - (b : Int) * t + c < 2 ^ 127 := by
  simp only [signedStep]
  have p1 : (a : Int) * s ≤ (2 ^ 63 - 1) * (2 ^ 64 - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p2 : (b : Int) * t ≤ (2 ^ 63 - 1) * (2 ^ 64 - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p3 : 0 ≤ (a : Int) * s := Int.mul_nonneg (by omega) (by omega)
  have p4 : 0 ≤ (b : Int) * t := Int.mul_nonneg (by omega) (by omega)
  generalize (a : Int) * s = P at *
  generalize (b : Int) * t = Q at *
  generalize hv : P - Q + c = v
  have cast : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
  rw [cast]
  have e := Int.mul_ediv_add_emod v (2 ^ 64)
  have r0 := Int.emod_nonneg v (show (2 : Int) ^ 64 ≠ 0 by decide)
  have r1 := Int.emod_lt_of_pos v (show (0 : Int) < 2 ^ 64 by decide)
  generalize v % 2 ^ 64 = r at *
  generalize v / 2 ^ 64 = q at *
  have tr : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg r0
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- `apply_into`'s loop for one of the two numbers, on two lists of limbs of one length (the code takes 0 for the limbs that the shorter one hasn't). -/
def signedLoop (β a b : Nat) : List Nat → List Nat → Int → List Nat × Int
  | s :: ss, t :: ts, c =>
    let r := signedStep β a b s t c
    let rest := signedLoop β a b ss ts r.2
    (r.1 :: rest.1, rest.2)
  | _, _, c => ([], c)

theorem signedLoop_right {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) {ss ts : List Nat} (h : ss.length = ts.length)
    (ls : Limbs (2 ^ 64) ss) (lt : Limbs (2 ^ 64) ts) {c : Int} (lc : -2 ^ 63 ≤ c) (hc : c < 2 ^ 63) :
    let r := signedLoop (2 ^ 64) a b ss ts c
    (value (2 ^ 64) r.1 : Int) + (2 ^ 64 : Int) ^ ss.length * r.2 = (a : Int) * value (2 ^ 64) ss - (b : Int) * value (2 ^ 64) ts + c
      ∧ r.1.length = ss.length ∧ Limbs (2 ^ 64) r.1 ∧ -2 ^ 63 ≤ r.2 ∧ r.2 < 2 ^ 63 := by
  induction ss generalizing ts c with
  | nil =>
    cases ts with
    | nil => exact ⟨by simp [signedLoop, value], rfl, Limbs.nil, lc, hc⟩
    | cons t ts => simp at h
  | cons s ss ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      obtain ⟨hs, lss⟩ := Limbs.cons.1 ls
      obtain ⟨ht, lts⟩ := Limbs.cons.1 lt
      obtain ⟨e, l1, l2, l3, -⟩ := signedStep_right ha hb hs ht lc hc
      simp only [signedLoop]
      generalize signedStep (2 ^ 64) a b s t c = st at *
      obtain ⟨v, n, l, a2, a3⟩ := ih (ts := ts) (by simpa using h) lss lts l2 l3
      generalize signedLoop (2 ^ 64) a b ss ts st.2 = r at *
      refine ⟨?_, by simp [n], Limbs.cons.2 ⟨l1, l⟩, a2, a3⟩
      simp only [value, List.length_cons, Int.natCast_add, Int.natCast_mul]
      have cast : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
      rw [cast, Int.pow_succ]
      generalize (2 : Int) ^ 64 = B at *
      grind

/-- `apply_into`'s loop as it's written: both numbers at once, limb by limb, each with its carry. -/
def bothLoop (β a1 b1 a2 b2 : Nat) : List Nat → List Nat → Int → Int → List Nat × List Nat × Int × Int
  | s :: ss, t :: ts, c1, c2 =>
    let x := signedStep β a1 b1 s t c1
    let y := signedStep β a2 b2 t s c2
    let r := bothLoop β a1 b1 a2 b2 ss ts x.2 y.2
    (x.1 :: r.1, y.1 :: r.2.1, r.2.2)
  | _, _, c1, c2 => ([], [], c1, c2)

/-- It's the loop of each of them. -/
theorem bothLoop_eq (β a1 b1 a2 b2 : Nat) (ss ts : List Nat) (c1 c2 : Int) :
    bothLoop β a1 b1 a2 b2 ss ts c1 c2 = ((signedLoop β a1 b1 ss ts c1).1, (signedLoop β a2 b2 ts ss c2).1,
      (signedLoop β a1 b1 ss ts c1).2, (signedLoop β a2 b2 ts ss c2).2) := by
  induction ss generalizing ts c1 c2 with
  | nil => cases ts <;> simp [bothLoop, signedLoop]
  | cons s ss ih =>
    cases ts with
    | nil => simp [bothLoop, signedLoop]
    | cons t ts => simp only [bothLoop, signedLoop, ih]

/-- The limbs of a number with zeros above, to `n` limbs. -/
def padTo (n : Nat) (xs : List Nat) : List Nat := xs ++ List.replicate (n - xs.length) 0

theorem padTo_right {β n : Nat} (hβ : 0 < β) {xs : List Nat} (hx : Limbs β xs) (h : xs.length ≤ n) :
    value β (padTo n xs) = value β xs ∧ (padTo n xs).length = n ∧ Limbs β (padTo n xs) :=
  ⟨by rw [padTo, value_append, value_zeros, Nat.mul_zero, Nat.add_zero], by simp [padTo]; omega, Limbs.append.2 ⟨hx, Limbs.zeros hβ _⟩⟩

/-- `apply_into`: `a1·s - b1·t` and `a2·t - b2·s`, the last carry of each its top limb, without the zeros above; and whether both carries are at or
above 0. -/
def applyInto (s t : List Nat) (a1 b1 a2 b2 : Nat) : (List Nat × List Nat) × Bool :=
  let n := max s.length t.length
  let r := bothLoop (2 ^ 64) a1 b1 a2 b2 (padTo n s) (padTo n t) 0 0
  ((norm (r.1 ++ [r.2.2.1.toNat]), norm (r.2.1 ++ [r.2.2.2.toNat])), decide (0 ≤ r.2.2.1) && decide (0 ≤ r.2.2.2))

/-- **`apply_into` is `a1·s - b1·t` and `a2·t - b2·s`** where it says that both are at or above 0, for entries below `2^63`. -/
theorem applyInto_right {a1 b1 a2 b2 : Nat} (h1 : a1 < 2 ^ 63) (h2 : b1 < 2 ^ 63) (h3 : a2 < 2 ^ 63) (h4 : b2 < 2 ^ 63) {s t : List Nat}
    (ls : Limbs (2 ^ 64) s) (lt : Limbs (2 ^ 64) t) :
    ((applyInto s t a1 b1 a2 b2).2 = true →
        (value (2 ^ 64) (applyInto s t a1 b1 a2 b2).1.1 : Int) = (a1 : Int) * value (2 ^ 64) s - (b1 : Int) * value (2 ^ 64) t
          ∧ (value (2 ^ 64) (applyInto s t a1 b1 a2 b2).1.2 : Int) = (a2 : Int) * value (2 ^ 64) t - (b2 : Int) * value (2 ^ 64) s)
      ∧ Held (2 ^ 64) (applyInto s t a1 b1 a2 b2).1.1 ∧ Held (2 ^ 64) (applyInto s t a1 b1 a2 b2).1.2 := by
  have h0 : (0 : Nat) < 2 ^ 64 := by decide
  obtain ⟨vs, ns, lps⟩ := padTo_right (n := max s.length t.length) h0 ls (by omega)
  obtain ⟨vt, nt, lpt⟩ := padTo_right (n := max s.length t.length) h0 lt (by omega)
  obtain ⟨e1, len1, l1, c1lo, c1hi⟩ := signedLoop_right h1 h2 (by omega) lps lpt (c := 0) (by decide) (by decide)
  obtain ⟨e2, len2, l2, c2lo, c2hi⟩ := signedLoop_right h3 h4 (by omega) lpt lps (c := 0) (by decide) (by decide)
  rw [vs, vt, ns] at e1
  rw [vs, vt, nt] at e2
  rw [ns] at len1
  rw [nt] at len2
  simp only [applyInto, bothLoop_eq]
  generalize signedLoop (2 ^ 64) a1 b1 (padTo (max s.length t.length) s) (padTo (max s.length t.length) t) 0 = r1 at *
  generalize signedLoop (2 ^ 64) a2 b2 (padTo (max s.length t.length) t) (padTo (max s.length t.length) s) 0 = r2 at *
  generalize max s.length t.length = n at *
  obtain ⟨d1, k1⟩ := r1
  obtain ⟨d2, k2⟩ := r2
  simp only at e1 e2 len1 len2 l1 l2 c1lo c1hi c2lo c2hi ⊢
  have top {k : Int} (hk : k < 2 ^ 63) : k.toNat < 2 ^ 64 := by omega
  refine ⟨?_, ⟨(Limbs.append.2 ⟨l1, Limbs.cons.2 ⟨top c1hi, .nil⟩⟩).norm, norm_normal _⟩,
    ⟨(Limbs.append.2 ⟨l2, Limbs.cons.2 ⟨top c2hi, .nil⟩⟩).norm, norm_normal _⟩⟩
  intro ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨o1, o2⟩ := ok
  rw [value_norm, value_append, len1, value_norm, value_append, len2]
  simp only [value, Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  have t1 : ((k1.toNat : Nat) : Int) = k1 := Int.toNat_of_nonneg o1
  have t2 : ((k2.toNat : Nat) : Int) = k2 := Int.toNat_of_nonneg o2
  have cast : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by decide
  rw [t1, t2]
  simp only [Int.add_zero] at e1 e2
  constructor <;> omega

theorem int_dvd_combination {g x y : Int} (a b : Int) (hx : g ∣ x) (hy : g ∣ y) : g ∣ a * x + b * y :=
  Int.dvd_add (Int.dvd_trans hx (Int.dvd_mul_left a x)) (Int.dvd_trans hy (Int.dvd_mul_left b y))

/-- **A matrix of determinant ±1 keeps the greatest common divisor** of two numbers that it takes to two others. -/
theorem gcd_unimodular {x y x' y' : Nat} {a b c d : Int} (hx : (x' : Int) = a * x + b * y) (hy : (y' : Int) = c * x + d * y)
    (det : a * d - b * c = 1 ∨ a * d - b * c = -1) : Nat.gcd x' y' = Nat.gcd x y := by
  have back : ∃ e : Int, (e * x : Int) = d * x' + (-b) * y' ∧ (e * y : Int) = (-c) * x' + a * y' ∧ (e = 1 ∨ e = -1) := by
    refine ⟨a * d - b * c, ?_, ?_, det⟩
    · rw [hx, hy]; grind
    · rw [hx, hy]; grind
  obtain ⟨e, ex, ey, he⟩ := back
  have unit {g : Int} {z : Int} (h : g ∣ e * z) : g ∣ z := by
    rcases he with he | he <;> subst he
    · simpa using h
    · have := Int.dvd_neg.2 h; simpa using this
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h := int_dvd_combination (g := (Nat.gcd x' y' : Int)) d (-b) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x' y')) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x' y'))
      rw [← ex] at h
      exact Int.natCast_dvd_natCast.1 (unit h)
    · have h := int_dvd_combination (g := (Nat.gcd x' y' : Int)) (-c) a (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x' y')) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x' y'))
      rw [← ey] at h
      exact Int.natCast_dvd_natCast.1 (unit h)
  · apply Nat.dvd_gcd
    · have h := int_dvd_combination (g := (Nat.gcd x y : Int)) a b (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x y)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x y))
      rw [← hx] at h
      exact Int.natCast_dvd_natCast.1 h
    · have h := int_dvd_combination (g := (Nat.gcd x y : Int)) c d (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left x y)) (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right x y))
      rw [← hy] at h
      exact Int.natCast_dvd_natCast.1 h

/-! ## Lehmer's steps -/

/-- `lehmer_simulate`'s matrix after the quotients `qs` (`Lehmer::step`): each one takes `(ua, ub)` to `(ub, ua + q·ub)`, the same for `(va, vb)`,
and turns `even`. Which quotients they are, the top limbs of the numbers decide, and where they stop; whatever they are, the matrix has determinant
±1. -/
def cosequence : List Nat → (Nat × Nat) × (Nat × Nat) × Bool → (Nat × Nat) × (Nat × Nat) × Bool
  | [], s => s
  | q :: qs, ((ua, ub), (va, vb), even) => cosequence qs ((ub, ua + q * ub), (vb, va + q * vb), !even)

theorem cosequence_det (qs : List Nat) (ua ub va vb : Nat) (even : Bool) (h : (ua * vb : Int) - ub * va = if even then 1 else -1) :
    let r := cosequence qs ((ua, ub), (va, vb), even)
    (r.1.1 * r.2.1.2 : Int) - r.1.2 * r.2.1.1 = if r.2.2 then 1 else -1 := by
  induction qs generalizing ua ub va vb even with
  | nil => exact h
  | cons q qs ih =>
    simp only [cosequence]
    apply ih
    push_cast
    cases even <;> simp at h ⊢ <;> grind

/-- What `lehmer_simulate` starts from: the identity, and `even`. -/
def start : (Nat × Nat) × (Nat × Nat) × Bool := ((1, 0), (0, 1), true)

theorem start_det (qs : List Nat) :
    let r := cosequence qs start
    (r.1.1 * r.2.1.2 : Int) - r.1.2 * r.2.1.1 = if r.2.2 then 1 else -1 :=
  cosequence_det qs 1 0 0 1 true (by decide)

/-- `lehmer_step`: the matrix of the quotients `qs` that the top limbs give, applied to both numbers (with `even`, `x' = ua·x - va·y` and
`y' = vb·y - ub·x`; else the opposite signs), the larger put first, and whether that exchanged them; none where it's the identity (`ub = 0`), a
number is below 0, or the two aren't smaller than they were: the caller divides then. -/
def lehmerStep (qs : List Nat) (x y : List Nat) : Option (List Nat × List Nat × Bool) :=
  let r := cosequence qs start
  let (ua, ub, va, vb, even) := (r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2)
  if ub = 0 ∨ 2 ^ 63 ≤ ua ∨ 2 ^ 63 ≤ ub ∨ 2 ^ 63 ≤ va ∨ 2 ^ 63 ≤ vb then none else
  let a := if even then applyInto x y ua va vb ub else applyInto y x va ua ub vb
  if a.2 then
    let sw := decide (value (2 ^ 64) a.1.1 < value (2 ^ 64) a.1.2)
    let (nx, ny) := if sw then (a.1.2, a.1.1) else (a.1.1, a.1.2)
    if value (2 ^ 64) nx < value (2 ^ 64) x ∧ value (2 ^ 64) ny < value (2 ^ 64) y then some (nx, ny, sw) else none
  else none

/-- Two numbers with the gcd of `X` and `Y`, put in order, the larger first, and both smaller than they were; and the flag says whether they were
exchanged. -/
theorem lehmerStep_order {X Y : Nat} {p q x' y' : List Nat} {sw : Bool} (hp : Held (2 ^ 64) p) (hq : Held (2 ^ 64) q)
    (g : Nat.gcd (value (2 ^ 64) p) (value (2 ^ 64) q) = Nat.gcd X Y)
    (h : (if value (2 ^ 64) (if decide (value (2 ^ 64) p < value (2 ^ 64) q) = true then (q, p) else (p, q)).1 < X
            ∧ value (2 ^ 64) (if decide (value (2 ^ 64) p < value (2 ^ 64) q) = true then (q, p) else (p, q)).2 < Y
          then some ((if decide (value (2 ^ 64) p < value (2 ^ 64) q) = true then (q, p) else (p, q)).1,
            (if decide (value (2 ^ 64) p < value (2 ^ 64) q) = true then (q, p) else (p, q)).2,
            decide (value (2 ^ 64) p < value (2 ^ 64) q))
          else none) = some (x', y', sw)) :
    (Nat.gcd (value (2 ^ 64) x') (value (2 ^ 64) y') = Nat.gcd X Y
      ∧ value (2 ^ 64) y' ≤ value (2 ^ 64) x' ∧ value (2 ^ 64) x' < X ∧ value (2 ^ 64) y' < Y
      ∧ Limbs (2 ^ 64) x' ∧ Limbs (2 ^ 64) y' ∧ Normal x' ∧ Normal y')
    ∧ (x', y') = (if sw then (q, p) else (p, q)) := by
  by_cases o : value (2 ^ 64) p < value (2 ^ 64) q
  · simp only [o, decide_true, ite_true] at h
    split at h
    · rename_i c
      cases h
      exact ⟨⟨by rw [Nat.gcd_comm, g], by omega, c.1, c.2, hq.1, hp.1, hq.2, hp.2⟩, by simp⟩
    · cases h
  · simp only [o, decide_false, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i c
      cases h
      exact ⟨⟨g, by omega, c.1, c.2, hp.1, hq.1, hp.2, hq.2⟩, by simp⟩
    · cases h

/-- **A step of Lehmer's keeps the gcd**, and makes both numbers smaller, the larger first; they are the matrix's, its rows exchanged where the
flag says so. -/
theorem lehmerStep_right {qs x y x' y' : List Nat} {sw : Bool} (hx : Limbs (2 ^ 64) x) (hy : Limbs (2 ^ 64) y)
    (h : lehmerStep qs x y = some (x', y', sw)) :
    (Nat.gcd (value (2 ^ 64) x') (value (2 ^ 64) y') = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
      ∧ value (2 ^ 64) y' ≤ value (2 ^ 64) x' ∧ value (2 ^ 64) x' < value (2 ^ 64) x ∧ value (2 ^ 64) y' < value (2 ^ 64) y
      ∧ Limbs (2 ^ 64) x' ∧ Limbs (2 ^ 64) y' ∧ Normal x' ∧ Normal y')
    ∧ (let r := cosequence qs start
       let (ua, ub, va, vb, even) := (r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2)
       let p : Int := if even then ua * value (2 ^ 64) x - va * value (2 ^ 64) y else va * value (2 ^ 64) y - ua * value (2 ^ 64) x
       let q : Int := if even then vb * value (2 ^ 64) y - ub * value (2 ^ 64) x else ub * value (2 ^ 64) x - vb * value (2 ^ 64) y
       ((value (2 ^ 64) x' : Int), (value (2 ^ 64) y' : Int)) = (if sw then (q, p) else (p, q))
         ∧ ua < 2 ^ 63 ∧ ub < 2 ^ 63 ∧ va < 2 ^ 63 ∧ vb < 2 ^ 63) := by
  simp only [lehmerStep] at h
  have det := start_det qs
  generalize cosequence qs start = r at *
  obtain ⟨⟨ua, ub⟩, ⟨va, vb⟩, even⟩ := r
  simp only at h det
  split at h
  · cases h
  rename_i c
  simp only [not_or, Nat.not_le] at c
  obtain ⟨-, l0, l1, l2, l3⟩ := c
  generalize hX : value (2 ^ 64) x = X at *
  generalize hY : value (2 ^ 64) y = Y at *
  cases even
  · simp only [Bool.false_eq_true, ite_false] at h det
    obtain ⟨a1, hp, hq⟩ := applyInto_right l2 l0 l1 l3 hy hx
    split at h
    · rename_i ok
      obtain ⟨ep, eq⟩ := a1 ok
      rw [hX, hY] at ep eq
      have g : Nat.gcd (value (2 ^ 64) (applyInto y x va ua ub vb).1.1) (value (2 ^ 64) (applyInto y x va ua ub vb).1.2) = Nat.gcd X Y := by
        apply gcd_unimodular (a := -(ua : Int)) (b := va) (c := ub) (d := -(vb : Int))
        · rw [ep]; grind
        · rw [eq]; grind
        · right; grind
      obtain ⟨facts, e⟩ := lehmerStep_order hp hq g h
      refine ⟨facts, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨?_, l0, l1, l2, l3⟩
      cases sw <;> simp only [Prod.mk.injEq, Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> obtain ⟨rfl, rfl⟩ := e <;> exact ⟨by first | rw [ep] | rw [eq], by first | rw [ep] | rw [eq]⟩
    · cases h
  · simp only [ite_true] at h det
    obtain ⟨a1, hp, hq⟩ := applyInto_right l0 l2 l3 l1 hx hy
    split at h
    · rename_i ok
      obtain ⟨ep, eq⟩ := a1 ok
      rw [hX, hY] at ep eq
      have g : Nat.gcd (value (2 ^ 64) (applyInto x y ua va vb ub).1.1) (value (2 ^ 64) (applyInto x y ua va vb ub).1.2) = Nat.gcd X Y := by
        apply gcd_unimodular (a := (ua : Int)) (b := -(va : Int)) (c := -(ub : Int)) (d := vb)
        · rw [ep]; grind
        · rw [eq]; grind
        · left; grind
      obtain ⟨facts, e⟩ := lehmerStep_order hp hq g h
      refine ⟨facts, ?_⟩
      simp only [ite_true]
      refine ⟨?_, l0, l1, l2, l3⟩
      cases sw <;> simp only [Prod.mk.injEq, Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> obtain ⟨rfl, rfl⟩ := e <;> exact ⟨by first | rw [ep] | rw [eq], by first | rw [ep] | rw [eq]⟩
    · cases h

/-! ## The loop, and what's left -/

/-- `gcd_by`'s loop of Lehmer's steps, while the larger number has more than two limbs and the smaller more than one: a step where the top limbs give
one (`qs x y`, the quotients that `lehmer_simulate` finds there), else a division, of which the remainder is taken for what it is. -/
def lehmerLoop (qs : List Nat → List Nat → List Nat) : (fuel : Nat) → List Nat → List Nat → List Nat × List Nat
  | 0, x, y => (x, y)
  | fuel + 1, x, y =>
    if 2 < x.length ∧ 1 < y.length then
      match lehmerStep (qs x y) x y with
      | some (x', y', _) => lehmerLoop qs fuel x' y'
      | none => lehmerLoop qs fuel y (limbsOf (2 ^ 64) (value (2 ^ 64) x % value (2 ^ 64) y))
    else (x, y)

theorem lehmerLoop_right (qs : List Nat → List Nat → List Nat) {fuel : Nat} {x y : List Nat} (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y)
    (le : value (2 ^ 64) y ≤ value (2 ^ 64) x) (enough : value (2 ^ 64) x + value (2 ^ 64) y < fuel) :
    let r := lehmerLoop qs fuel x y
    Nat.gcd (value (2 ^ 64) r.1) (value (2 ^ 64) r.2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
      ∧ value (2 ^ 64) r.2 ≤ value (2 ^ 64) r.1 ∧ ¬ (2 < r.1.length ∧ 1 < r.2.length) ∧ Held (2 ^ 64) r.1 ∧ Held (2 ^ 64) r.2 := by
  induction fuel generalizing x y with
  | zero => omega
  | succ fuel ih =>
    simp only [lehmerLoop]
    split
    · rename_i c
      have pos : 0 < value (2 ^ 64) y := by
        have := hy.2.le_value (β := 2 ^ 64) (by intro e; rw [e] at c; simp at c)
        have : 0 < (2 ^ 64) ^ (y.length - 1) := Nat.pow_pos (by decide)
        omega
      split
      · rename_i x' y' sw e
        obtain ⟨⟨g, le', lx, ly, l1, l2, n1, n2⟩, -⟩ := lehmerStep_right hx.1 hy.1 e
        obtain ⟨a, b, c', d, f⟩ := ih ⟨l1, n1⟩ ⟨l2, n2⟩ le' (by omega)
        exact ⟨by rw [a, g], b, c', d, f⟩
      · obtain ⟨v, h⟩ := limbsOf_right (β := 2 ^ 64) (by decide) (value (2 ^ 64) x % value (2 ^ 64) y)
        have lt := Nat.mod_lt (value (2 ^ 64) x) pos
        obtain ⟨a, b, c', d, f⟩ := ih hy h (by rw [v]; omega) (by rw [v]; omega)
        refine ⟨?_, b, c', d, f⟩
        rw [a, v, Nat.gcd_comm (value (2 ^ 64) y), ← Nat.gcd_rec, Nat.gcd_comm]
    · rename_i c
      exact ⟨rfl, le, c, hx, hy⟩

/-- What `gcd_by` does with what's left: the larger one where the smaller is 0, `gcd_limb` of a limb and the remainder by it, `gcd_words` of two limbs
each. -/
def gcdTail (rest : List Nat → Nat → Nat) (x y : List Nat) : Nat :=
  match y with
  | [] => value (2 ^ 64) x
  | [d] => gcdByLimb rest x d
  | _ => gcdTwoWords (value (2 ^ 64) x) (value (2 ^ 64) y)

theorem gcdTail_right {rest : List Nat → Nat → Nat} (hr : Rest rest) {x y : List Nat} (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y) (le : value (2 ^ 64) y ≤ value (2 ^ 64) x)
    (short : ¬ (2 < x.length ∧ 1 < y.length)) : gcdTail rest x y = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y) := by
  have ly := length_le (by decide) hx hy le
  match y, hy, le, short, ly with
  | [], _, _, _, _ => simp [gcdTail, value]
  | [d], hy, le, _, _ =>
    have ld := (Limbs.cons.1 hy.1).1
    have hd : 0 < d := by
      have := hy.2.le_value (β := 2 ^ 64) (by simp)
      simp [value] at this; omega
    show gcdByLimb rest x d = _
    have x0 : x ≠ [] := by intro z; subst z; simp [value] at le; omega
    rw [gcdByLimb_right hr hx.1 hx.2 x0 hd ld]
    simp [value]
  | a :: b :: y, hy, le, short, ly =>
    have : x.length = 2 := by simp at short ly; omega
    have yl : y = [] := by
      apply List.length_eq_zero_iff.1; simp at ly; omega
    subst yl
    show gcdTwoWords _ _ = _
    exact gcdTwoWords_right (value_lt_pow (n := 2) hx.1 (by omega)) (value_lt_pow (n := 2) hy.1 (by simp))

/-- `gcd_by`: the larger one first; the half-gcds' rounds for numbers of 1,500 limbs and more (`hgcd`: `halfGcds` in `HalfGcd.lean`, which proves
`gcdBy_right`'s `hh` of them); Lehmer's steps; and what's left. -/
def gcdBy (qs : List Nat → List Nat → List Nat) (hgcd : List Nat → List Nat → List Nat × List Nat) (rest : List Nat → Nat → Nat) (a b : List Nat) :
    Nat :=
  let (x, y) := if value (2 ^ 64) b ≤ value (2 ^ 64) a then (a, b) else (b, a)
  let (x, y) := hgcd x y
  let r := lehmerLoop qs (value (2 ^ 64) x + value (2 ^ 64) y + 1) x y
  gcdTail rest r.1 r.2

/-- **`gcd_by` is `Nat.gcd`**, whatever quotients the top limbs give, for half-gcds' rounds that keep the gcd (`hh`; `HalfGcd.lean` proves it of
`half_gcds`). -/
theorem gcdBy_right (qs : List Nat → List Nat → List Nat) {hgcd : List Nat → List Nat → List Nat × List Nat} {rest : List Nat → Nat → Nat}
    (hr : Rest rest) (hh : ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x →
      Nat.gcd (value (2 ^ 64) (hgcd x y).1) (value (2 ^ 64) (hgcd x y).2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
        ∧ value (2 ^ 64) (hgcd x y).2 ≤ value (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).2)
    {a b : List Nat} (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) :
    gcdBy qs hgcd rest a b = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
  have order : ∃ x y, (x, y) = (if value (2 ^ 64) b ≤ value (2 ^ 64) a then (a, b) else (b, a)) ∧ Held (2 ^ 64) x ∧ Held (2 ^ 64) y
      ∧ value (2 ^ 64) y ≤ value (2 ^ 64) x ∧ Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y) = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
    by_cases h : value (2 ^ 64) b ≤ value (2 ^ 64) a
    · exact ⟨a, b, by simp [h], ha, hb, h, rfl⟩
    · exact ⟨b, a, by simp [h], hb, ha, by omega, Nat.gcd_comm _ _⟩
  obtain ⟨x, y, e, hx, hy, le, g⟩ := order
  simp only [gcdBy, ← e]
  obtain ⟨g1, le1, h1, h2⟩ := hh x y hx hy le
  generalize hgcd x y = p at *
  obtain ⟨x', y'⟩ := p
  simp only at g1 le1 h1 h2 ⊢
  obtain ⟨g2, le2, short, h3, h4⟩ := lehmerLoop_right qs h1 h2 le1 (Nat.lt_succ_self _) (fuel := value (2 ^ 64) x' + value (2 ^ 64) y' + 1)
  rw [gcdTail_right hr h3 h4 le2 short, g2, g1, g]

/-- **`gcd_mag_into` is `Nat.gcd`, with `gcd_by` for what it asks** (`gcdMag_right` took it for `Nat.gcd`): whatever the top limbs give, with the half-gcds'
rounds taken for what they are. -/
theorem gcdMag_lehmer (qs : List Nat → List Nat → List Nat) {hgcd : List Nat → List Nat → List Nat × List Nat} {rest : List Nat → Nat → Nat}
    (hr : Rest rest) (hh : ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x →
      Nat.gcd (value (2 ^ 64) (hgcd x y).1) (value (2 ^ 64) (hgcd x y).2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
        ∧ value (2 ^ 64) (hgcd x y).2 ≤ value (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).1 ∧ Held (2 ^ 64) (hgcd x y).2)
    {a b : List Nat} (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) :
    gcdMag rest (fun x y => gcdBy qs hgcd rest (limbsOf (2 ^ 64) x) (limbsOf (2 ^ 64) y)) a b = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) := by
  apply gcdMag_right hr _ ha.1 hb.1 ha.2 hb.2
  intro x y _ _
  obtain ⟨vx, hx⟩ := limbsOf_right (β := 2 ^ 64) (by decide) x
  obtain ⟨vy, hy⟩ := limbsOf_right (β := 2 ^ 64) (by decide) y
  rw [gcdBy_right qs hr hh hx hy, vx, vy]

end BigNumbers
