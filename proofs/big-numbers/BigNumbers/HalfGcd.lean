import BigNumbers.Lehmer

/-!
# The half-gcd

`gcd_by` brings numbers of 1,500 limbs and more down by half-gcds first (`half_gcds`): N. Möller, "On Schönhage's algorithm and subquadratic integer
GCD computation" (Mathematics of Computation 77, 2008), as GMP's manual has it ("Subquadratic GCD"). **Why the result is right whatever the
half-gcds find:** each matrix that the code makes takes the numbers that it started from to the numbers that it gives, exactly, and has determinant
±1 (`Takes`), through every step: the identity, a division step (`divide_takes`), the product of two (`after_takes`), and a half-gcd of the top limbs
of both numbers put onto the whole ones, a row whose number would be below 0 turned (`reduceByTop_takes`). Such a matrix keeps the gcd
(`gcd_unimodular`). Which steps they are, and how far they get, isn't asked for here.

The arithmetic that it stands on, `add_mag`, `sub_mag`, `mul_mag` and `divrem_mag`, comes in as `Ops`, with what's proved of each elsewhere
(`addMag_right` and `addMag_normal`, `subMag_right`, `mulMag_right`, `divMag_right`).

| here | in the code | as read |
|---|---|---|
| `sNew` | `engines/slean-base/src/mag/gcd.rs` `Signed::new` | `cc762fee` |
| `sAdd` | `engines/slean-base/src/mag/gcd.rs` `Signed::add` | `13cd01e2` |
| `sMul` | `engines/slean-base/src/mag/gcd.rs` `Signed::mul` | `f918885e` |
| `sTimes` | `engines/slean-base/src/mag/gcd.rs` `Signed::times` | `a49a505b` |
| `sNeg` | `engines/slean-base/src/mag/gcd.rs` `Signed::negate` | `8ee740d7` |
| `identity` | `engines/slean-base/src/mag/gcd.rs` `Cofactors::identity` | `53fabc30` |
| `divide` | `engines/slean-base/src/mag/gcd.rs` `Cofactors::divide` | `15d73ac3` |
| `after` | `engines/slean-base/src/mag/gcd.rs` `Cofactors::after` | `f22314eb` |
| `full`, `reduceByTop` | `engines/slean-base/src/mag/gcd.rs` `reduce_by_top` | `9114cafe` |
| `halfGcd`, `halfLoop` | `engines/slean-base/src/mag/gcd.rs` `half_gcd` | `f7898f51` |
| `baseMat`, `baseLoop`, `halfGcdBase` | `engines/slean-base/src/mag/gcd.rs` `half_gcd_base` | `9b3ecffd` |
| `sumStep`, `sumLoop`, `sumOf` | `engines/slean-base/src/mag/gcd.rs` `sum_of` | `6ab3a570` |
| `halfGcds` | `engines/slean-base/src/mag/gcd.rs` `half_gcds` | `7107790f` |
-/

namespace BigNumbers

/-- The arithmetic of magnitudes that the half-gcd uses: `add_mag`, `sub_mag`, `mul_mag`, `divrem_mag`. -/
structure Ops where
  add : List Nat → List Nat → List Nat
  sub : List Nat → List Nat → List Nat
  mul : List Nat → List Nat → List Nat
  divrem : List Nat → List Nat → List Nat × List Nat

/-- What's proved of them: the sum, the difference of a larger and a smaller one, the product, the quotient and the remainder, each held as a big
number's object holds it. -/
def Ops.Right (o : Ops) : Prop :=
  (∀ a b, Held (2 ^ 64) a → Held (2 ^ 64) b → value (2 ^ 64) (o.add a b) = value (2 ^ 64) a + value (2 ^ 64) b ∧ Held (2 ^ 64) (o.add a b))
  ∧ (∀ a b, Held (2 ^ 64) a → Held (2 ^ 64) b → value (2 ^ 64) b ≤ value (2 ^ 64) a →
      value (2 ^ 64) (o.sub a b) = value (2 ^ 64) a - value (2 ^ 64) b ∧ Held (2 ^ 64) (o.sub a b))
  ∧ (∀ a b, Held (2 ^ 64) a → Held (2 ^ 64) b → value (2 ^ 64) (o.mul a b) = value (2 ^ 64) a * value (2 ^ 64) b ∧ Held (2 ^ 64) (o.mul a b))
  ∧ (∀ a b, Held (2 ^ 64) a → Held (2 ^ 64) b → 0 < value (2 ^ 64) b →
      value (2 ^ 64) (o.divrem a b).1 = value (2 ^ 64) a / value (2 ^ 64) b ∧ Held (2 ^ 64) (o.divrem a b).1
        ∧ value (2 ^ 64) (o.divrem a b).2 = value (2 ^ 64) a % value (2 ^ 64) b ∧ Held (2 ^ 64) (o.divrem a b).2)

/-! ## Integers: `Signed` -/

/-- `Signed`: an integer as a sign and a magnitude. -/
abbrev Sg := Bool × List Nat

/-- The integer. -/
abbrev ti (a : Sg) : Int := toInt (2 ^ 64) a

/-- `Signed::new`: 0 has no sign. -/
def sNew (neg : Bool) (mag : List Nat) : Sg := (neg && !mag.isEmpty, mag)

/-- `Signed::add`. -/
def sAdd (o : Ops) (a b : Sg) : Sg :=
  if a.1 = b.1 then sNew a.1 (o.add a.2 b.2) else
  match cmpMag a.2 b.2 with
  | .lt => sNew b.1 (o.sub b.2 a.2)
  | _ => sNew a.1 (o.sub a.2 b.2)

/-- `Signed::mul`. -/
def sMul (o : Ops) (a b : Sg) : Sg := sNew (a.1 != b.1) (o.mul a.2 b.2)

/-- `Signed::times`: by a magnitude. -/
def sTimes (o : Ops) (a : Sg) (m : List Nat) : Sg := sNew a.1 (o.mul a.2 m)

/-- `Signed::negate`. -/
def sNeg (a : Sg) : Sg := (!a.1 && !a.2.isEmpty, a.2)

/-- Its magnitude is held as an object's. -/
abbrev SHeld (a : Sg) : Prop := Held (2 ^ 64) a.2

theorem ti_sNew (neg : Bool) (mag : List Nat) : ti (sNew neg mag) = ti (neg, mag) := by
  cases mag <;> cases neg <;> simp [sNew, ti, toInt, value]

theorem ti_sNeg (a : Sg) : ti (sNeg a) = -ti a := by
  obtain ⟨s, m⟩ := a
  cases m <;> cases s <;> simp [sNeg, ti, toInt, value]

theorem sAdd_right {o : Ops} (ho : o.Right) {a b : Sg} (ha : SHeld a) (hb : SHeld b) :
    ti (sAdd o a b) = ti a + ti b ∧ SHeld (sAdd o a b) := by
  obtain ⟨add, sub, -, -⟩ := ho
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  have order := cmpMag_right (by decide : 0 < 2 ^ 64) ha.1 hb.1 ha.2 hb.2
  simp only [sAdd]
  split
  · rename_i e
    subst e
    obtain ⟨v, h⟩ := add x y ha hb
    refine ⟨?_, h⟩
    rw [ti_sNew]
    cases s <;> simp [ti, toInt, v] <;> omega
  · rename_i e
    rw [order]
    rcases Nat.lt_or_ge (value (2 ^ 64) x) (value (2 ^ 64) y) with l | g
    · rw [Nat.compare_eq_lt.2 l]
      obtain ⟨v, h⟩ := sub y x hb ha (by omega)
      refine ⟨?_, h⟩
      rw [ti_sNew]
      cases s <;> cases t <;> simp_all [ti, toInt] <;> omega
    · have : compare (value (2 ^ 64) x) (value (2 ^ 64) y) ≠ .lt := by
        rw [Ne, Nat.compare_eq_lt]; omega
      split
      · contradiction
      · obtain ⟨v, h⟩ := sub x y ha hb g
        refine ⟨?_, h⟩
        rw [ti_sNew]
        cases s <;> cases t <;> simp_all [ti, toInt] <;> omega

theorem sMul_right {o : Ops} (ho : o.Right) {a b : Sg} (ha : SHeld a) (hb : SHeld b) :
    ti (sMul o a b) = ti a * ti b ∧ SHeld (sMul o a b) := by
  obtain ⟨-, -, mul, -⟩ := ho
  obtain ⟨v, h⟩ := mul a.2 b.2 ha hb
  exact ⟨by rw [sMul, ti_sNew]; exact intMul_right v, h⟩

theorem sTimes_right {o : Ops} (ho : o.Right) {a : Sg} {m : List Nat} (ha : SHeld a) (hm : Held (2 ^ 64) m) :
    ti (sTimes o a m) = ti a * value (2 ^ 64) m ∧ SHeld (sTimes o a m) := by
  obtain ⟨-, -, mul, -⟩ := ho
  obtain ⟨v, h⟩ := mul a.2 m ha hm
  refine ⟨?_, h⟩
  rw [sTimes, ti_sNew]
  obtain ⟨s, x⟩ := a
  cases s <;> simp [ti, toInt, v, Int.neg_mul]

/-! ## Matrices: `Cofactors` -/

/-- `Cofactors`: a matrix by its rows. -/
abbrev Mat := (Sg × Sg) × (Sg × Sg)

/-- Each entry's magnitude is held as an object's. -/
def MHeld (m : Mat) : Prop := SHeld m.1.1 ∧ SHeld m.1.2 ∧ SHeld m.2.1 ∧ SHeld m.2.2

/-- **`m` takes `(x, y)` to `(x', y')`,** and its determinant is ±1. -/
def Takes (m : Mat) (x y x' y' : Nat) : Prop :=
  ti m.1.1 * x + ti m.1.2 * y = x' ∧ ti m.2.1 * x + ti m.2.2 * y = y'
    ∧ (ti m.1.1 * ti m.2.2 - ti m.1.2 * ti m.2.1 = 1 ∨ ti m.1.1 * ti m.2.2 - ti m.1.2 * ti m.2.1 = -1)

/-- **Such a matrix keeps the gcd.** -/
theorem Takes.gcd {m : Mat} {x y x' y' : Nat} (h : Takes m x y x' y') : Nat.gcd x' y' = Nat.gcd x y :=
  gcd_unimodular h.1.symm h.2.1.symm h.2.2

/-- `Cofactors::identity`. -/
def identity : Mat := ((sNew false [1], sNew false []), (sNew false [], sNew false [1]))

theorem identity_takes (x y : Nat) : Takes identity x y x y ∧ MHeld identity := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [identity, sNew, ti, toInt, value]
  · simp [identity, sNew, ti, toInt, value]
  · left; simp [identity, sNew, ti, toInt, value]
  · have one : Held (2 ^ 64) [1] := ⟨Limbs.cons.2 ⟨by decide, .nil⟩, by simp [Normal]⟩
    have zero : Held (2 ^ 64) [] := ⟨.nil, by simp [Normal]⟩
    exact ⟨one, zero, zero, one⟩

/-- `Cofactors::divide`: the step `(x, y) ↦ (y, x - q·y)` after `m`: its rows are exchanged, and `q` times the first taken from the second. -/
def divide (o : Ops) (m : Mat) (q : List Nat) : Mat :=
  (m.2, (sAdd o m.1.1 (sNeg (sTimes o m.2.1 q)), sAdd o m.1.2 (sNeg (sTimes o m.2.2 q))))

/-- **A division step after `m` takes `(x₀, y₀)` on to `(y, x % y)`.** -/
theorem divide_takes {o : Ops} (ho : o.Right) {m : Mat} {x₀ y₀ x y : Nat} {q : List Nat} (hm : MHeld m) (hq : Held (2 ^ 64) q)
    (t : Takes m x₀ y₀ x y) (e : value (2 ^ 64) q = x / y) :
    Takes (divide o m q) x₀ y₀ y (x % y) ∧ MHeld (divide o m q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  obtain ⟨t1, t2, d⟩ := t
  obtain ⟨v1, s1⟩ := sTimes_right ho h3 hq
  obtain ⟨v2, s2⟩ := sTimes_right ho h4 hq
  obtain ⟨a1, r1⟩ := sAdd_right ho h1 (b := sNeg (sTimes o m.2.1 q)) s1
  obtain ⟨a2, r2⟩ := sAdd_right ho h2 (b := sNeg (sTimes o m.2.2 q)) s2
  refine ⟨⟨t2, ?_, ?_⟩, h3, h4, r1, r2⟩
  · simp only [divide]
    rw [a1, a2, ti_sNeg, ti_sNeg, v1, v2, e]
    have := Int.emod_def (x : Int) y
    have hx : ((x % y : Nat) : Int) = (x : Int) % y := by push_cast; rfl
    have hq : ((x / y : Nat) : Int) = (x : Int) / y := by push_cast; rfl
    rw [hx, Int.emod_def, ← hq, ← t1, ← t2]
    grind
  · simp only [divide]
    rw [a1, a2, ti_sNeg, ti_sNeg, v1, v2]
    rcases d with d | d
    · right; grind
    · left; grind

/-- `Cofactors::after`: the product `s · f`. -/
def after (o : Ops) (s f : Mat) : Mat :=
  ((sAdd o (sMul o s.1.1 f.1.1) (sMul o s.1.2 f.2.1), sAdd o (sMul o s.1.1 f.1.2) (sMul o s.1.2 f.2.2)),
   (sAdd o (sMul o s.2.1 f.1.1) (sMul o s.2.2 f.2.1), sAdd o (sMul o s.2.1 f.1.2) (sMul o s.2.2 f.2.2)))

/-- **`s` after `f` takes `(x, y)` where `f` took it, and on to where `s` takes that.** -/
theorem after_takes {o : Ops} (ho : o.Right) {s f : Mat} {x y x₁ y₁ x₂ y₂ : Nat} (hs : MHeld s) (hf : MHeld f)
    (tf : Takes f x y x₁ y₁) (ts : Takes s x₁ y₁ x₂ y₂) : Takes (after o s f) x y x₂ y₂ ∧ MHeld (after o s f) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨p1, q1⟩ := sMul_right ho s1 f1
  obtain ⟨p2, q2⟩ := sMul_right ho s2 f3
  obtain ⟨p3, q3⟩ := sMul_right ho s1 f2
  obtain ⟨p4, q4⟩ := sMul_right ho s2 f4
  obtain ⟨p5, q5⟩ := sMul_right ho s3 f1
  obtain ⟨p6, q6⟩ := sMul_right ho s4 f3
  obtain ⟨p7, q7⟩ := sMul_right ho s3 f2
  obtain ⟨p8, q8⟩ := sMul_right ho s4 f4
  obtain ⟨e1, r1⟩ := sAdd_right ho q1 q2
  obtain ⟨e2, r2⟩ := sAdd_right ho q3 q4
  obtain ⟨e3, r3⟩ := sAdd_right ho q5 q6
  obtain ⟨e4, r4⟩ := sAdd_right ho q7 q8
  obtain ⟨tf1, tf2, df⟩ := tf
  obtain ⟨ts1, ts2, ds⟩ := ts
  refine ⟨⟨?_, ?_, ?_⟩, r1, r2, r3, r4⟩
  · simp only [after]; rw [e1, e2, p1, p2, p3, p4, ← ts1, ← tf1, ← tf2]; grind
  · simp only [after]; rw [e3, e4, p5, p6, p7, p8, ← ts2, ← tf1, ← tf2]; grind
  · simp only [after]
    rw [e1, e2, e3, e4, p1, p2, p3, p4, p5, p6, p7, p8]
    have : (ti s.1.1 * ti f.1.1 + ti s.1.2 * ti f.2.1) * (ti s.2.1 * ti f.1.2 + ti s.2.2 * ti f.2.2)
        - (ti s.1.1 * ti f.1.2 + ti s.1.2 * ti f.2.2) * (ti s.2.1 * ti f.1.1 + ti s.2.2 * ti f.2.1)
        = (ti s.1.1 * ti s.2.2 - ti s.1.2 * ti s.2.1) * (ti f.1.1 * ti f.2.2 - ti f.1.2 * ti f.2.1) := by grind
    rw [this]
    rcases ds with ds | ds <;> rcases df with df | df <;> rw [ds, df] <;> simp

/-! ## A half-gcd of the top limbs, put onto the whole numbers: `reduce_by_top` -/

/-- `reduce_by_top`'s number of one row: the row on the limbs below `k` of both numbers, and `high`, what the half-gcd made of the limbs from `k` on,
above them; the row turned where that is below 0. -/
def full (o : Ops) (k : Nat) (x0 y0 : List Nat) (row : Sg × Sg) (high : List Nat) : (Sg × Sg) × List Nat :=
  let top := if high = [] then [] else List.replicate k 0 ++ high
  let low := sAdd o (sTimes o row.1 x0) (sTimes o row.2 y0)
  let v := sAdd o low (sNew false top)
  (if v.1 then (sNeg row.1, sNeg row.2) else row, v.2)

theorem value_top {k : Nat} {high : List Nat} :
    value (2 ^ 64) (if high = [] then [] else List.replicate k 0 ++ high) = (2 ^ 64) ^ k * value (2 ^ 64) high := by
  split
  · rename_i e; subst e; simp [value]
  · rw [value_append, value_zeros, List.length_replicate, Nat.zero_add]

theorem top_held {k : Nat} {high : List Nat} (h : Held (2 ^ 64) high) :
    Held (2 ^ 64) (if high = [] then [] else List.replicate k 0 ++ high) := by
  split
  · exact ⟨.nil, by simp [Normal]⟩
  · rename_i e
    refine ⟨Limbs.append.2 ⟨Limbs.zeros (by decide) _, h.1⟩, ?_⟩
    obtain ⟨ys, z, rfl⟩ : ∃ ys z, high = ys ++ [z] := ⟨_, _, (List.dropLast_concat_getLast e).symm⟩
    have := h.2
    simp only [Normal, List.getLast?_append, List.getLast?_singleton, Option.some_or] at this ⊢
    exact this

/-- **A row's number is the row on the whole numbers**, `x0 + β^k·x1` and `y0 + β^k·y1`, where `high` is it on `x1` and `y1`; turned where that's
below 0. -/
theorem ti_false (m : List Nat) : ti (false, m) = (value (2 ^ 64) m : Int) := rfl

theorem ti_true (m : List Nat) : ti (true, m) = -(value (2 ^ 64) m : Int) := rfl

theorem full_right {o : Ops} (ho : o.Right) {k : Nat} {x0 y0 high : List Nat} {row : Sg × Sg} {x1 y1 : Nat}
    (h1 : SHeld row.1) (h2 : SHeld row.2) (hx : Held (2 ^ 64) x0) (hy : Held (2 ^ 64) y0) (hh : Held (2 ^ 64) high)
    (e : ti row.1 * x1 + ti row.2 * y1 = value (2 ^ 64) high) :
    let r := full o k x0 y0 row high
    ti r.1.1 * (value (2 ^ 64) x0 + (2 ^ 64) ^ k * x1 : Nat) + ti r.1.2 * (value (2 ^ 64) y0 + (2 ^ 64) ^ k * y1 : Nat) = value (2 ^ 64) r.2
      ∧ (ti r.1.1 = ti row.1 ∧ ti r.1.2 = ti row.2 ∨ ti r.1.1 = -ti row.1 ∧ ti r.1.2 = -ti row.2)
      ∧ SHeld r.1.1 ∧ SHeld r.1.2 ∧ Held (2 ^ 64) r.2 := by
  obtain ⟨t1, s1⟩ := sTimes_right ho h1 hx
  obtain ⟨t2, s2⟩ := sTimes_right ho h2 hy
  obtain ⟨l, sl⟩ := sAdd_right ho s1 s2
  have ht : SHeld (sNew false (if high = [] then [] else List.replicate k 0 ++ high)) := top_held hh
  obtain ⟨v, sv⟩ := sAdd_right ho sl ht
  simp only [full]
  generalize sAdd o (sAdd o (sTimes o row.1 x0) (sTimes o row.2 y0)) (sNew false (if high = [] then [] else List.replicate k 0 ++ high)) = w at *
  rw [l, t1, t2, ti_sNew, ti_false, value_top] at v
  -- `v`: the row on the low limbs, and `β^k` times it on the high ones
  have whole : ti row.1 * ((value (2 ^ 64) x0 + (2 ^ 64) ^ k * x1 : Nat) : Int) + ti row.2 * ((value (2 ^ 64) y0 + (2 ^ 64) ^ k * y1 : Nat) : Int)
      = ti w := by
    rw [v, Int.natCast_mul, Int.natCast_pow, ← e, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
    grind
  obtain ⟨sw, mw⟩ := w
  cases sw
  · simp only [Bool.false_eq_true, ite_false] at whole ⊢
    exact ⟨by rw [whole, ti_false], .inl (by simp), h1, h2, sv⟩
  · simp only [ite_true] at whole ⊢
    refine ⟨?_, .inr ⟨ti_sNeg _, ti_sNeg _⟩, h1, h2, sv⟩
    rw [ti_sNeg, ti_sNeg, ti_true] at *
    rw [Int.neg_mul, Int.neg_mul, ← Int.neg_add, whole, Int.neg_neg]

/-- `reduce_by_top`: `half` (the half-gcd) of the limbs from `k` on, put onto the whole numbers (`full`), the larger first; the identity where the
larger would be larger than `x` was. -/
def reduceByTop (o : Ops) (half : List Nat → List Nat → Mat × List Nat × List Nat) (x y : List Nat) (k : Nat) : Mat × List Nat × List Nat :=
  let h := half (x.drop k) (y.drop k)
  let (x0, y0) := (norm (x.take k), norm (y.take k))
  let a := full o k x0 y0 h.1.1 h.2.1
  let b := full o k x0 y0 h.1.2 h.2.2
  let r : Mat × List Nat × List Nat := if cmpMag a.2 b.2 = .lt then ((b.1, a.1), b.2, a.2) else ((a.1, b.1), a.2, b.2)
  if cmpMag r.2.1 x = .gt then (identity, x, y) else r

/-- What a half-gcd gives: a matrix that takes the numbers to the two that it gives, which are held as objects' and the larger first. -/
def HalfRight (x y : List Nat) (r : Mat × List Nat × List Nat) : Prop :=
  Takes r.1 (value (2 ^ 64) x) (value (2 ^ 64) y) (value (2 ^ 64) r.2.1) (value (2 ^ 64) r.2.2) ∧ MHeld r.1
    ∧ Held (2 ^ 64) r.2.1 ∧ Held (2 ^ 64) r.2.2 ∧ value (2 ^ 64) r.2.2 ≤ value (2 ^ 64) r.2.1

theorem value_take_drop' (xs : List Nat) (k : Nat) :
    value (2 ^ 64) xs = value (2 ^ 64) (norm (xs.take k)) + (2 ^ 64) ^ k * value (2 ^ 64) (xs.drop k) := by
  rw [value_norm, value_take_drop xs k]
  by_cases h : k ≤ xs.length
  · rw [List.length_take_of_le h]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [value]

theorem take_held {xs : List Nat} (h : Held (2 ^ 64) xs) (k : Nat) : Held (2 ^ 64) (norm (xs.take k)) :=
  ⟨(h.1.take k).norm, norm_normal _⟩

theorem drop_held {xs : List Nat} (h : Held (2 ^ 64) xs) (k : Nat) : Held (2 ^ 64) (xs.drop k) := by
  refine ⟨h.1.drop k, ?_⟩
  have n := h.2
  simp only [Normal] at n ⊢
  intro e
  apply n
  rcases Nat.lt_or_ge k xs.length with l | g
  · rw [← List.take_append_drop k xs, List.getLast?_append, e]; simp
  · rw [List.drop_eq_nil_of_le g] at e; simp at e

/-- **`reduce_by_top` takes the whole numbers where the half-gcd took their top limbs.** -/
theorem reduceByTop_takes {o : Ops} (ho : o.Right) {half : List Nat → List Nat → Mat × List Nat × List Nat} {x y : List Nat} {k : Nat}
    (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y) (le : value (2 ^ 64) y ≤ value (2 ^ 64) x)
    (hh : HalfRight (x.drop k) (y.drop k) (half (x.drop k) (y.drop k))) :
    HalfRight x y (reduceByTop o half x y k) := by
  obtain ⟨⟨t1, t2, det⟩, ⟨m1, m2, m3, m4⟩, g1, g2, -⟩ := hh
  simp only [reduceByTop]
  generalize half (x.drop k) (y.drop k) = h at *
  have x0 := take_held hx k
  have y0 := take_held hy k
  obtain ⟨ea, ra, a1, a2, ha⟩ := full_right ho (k := k) m1 m2 x0 y0 g1 t1
  obtain ⟨eb, rb, b1, b2, hb⟩ := full_right ho (k := k) m3 m4 x0 y0 g2 t2
  rw [← value_take_drop', ← value_take_drop'] at ea eb
  generalize full o k (norm (x.take k)) (norm (y.take k)) h.1.1 h.2.1 = a at *
  generalize full o k (norm (x.take k)) (norm (y.take k)) h.1.2 h.2.2 = b at *
  have order := cmpMag_right (by decide : 0 < 2 ^ 64) ha.1 hb.1 ha.2 hb.2
  -- the determinant of the rows as they are, each perhaps turned
  have d : ti a.1.1 * ti b.1.2 - ti a.1.2 * ti b.1.1 = 1 ∨ ti a.1.1 * ti b.1.2 - ti a.1.2 * ti b.1.1 = -1 := by
    rcases ra with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases rb with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [p, q, u, v] <;>
      rcases det with e | e <;> first | (left; grind) | (right; grind)
  have ordered : HalfRight x y (if cmpMag a.2 b.2 = .lt then ((b.1, a.1), b.2, a.2) else ((a.1, b.1), a.2, b.2)) := by
    rw [order]
    split
    · rename_i lt
      refine ⟨⟨eb, ea, ?_⟩, ⟨b1, b2, a1, a2⟩, hb, ha, ?_⟩
      · rcases d with e | e
        · right; grind
        · left; grind
      · rw [Nat.compare_eq_lt] at lt; dsimp only; omega
    · rename_i nlt
      refine ⟨⟨ea, eb, d⟩, ⟨a1, a2, b1, b2⟩, ha, hb, ?_⟩
      rw [Nat.compare_eq_lt] at nlt; dsimp only; omega
  generalize (if cmpMag a.2 b.2 = .lt then ((b.1, a.1), b.2, a.2) else ((a.1, b.1), a.2, b.2)) = r at ordered ⊢
  split
  · obtain ⟨t, hm⟩ := identity_takes (value (2 ^ 64) x) (value (2 ^ 64) y)
    exact ⟨t, hm, hx, hy, le⟩
  · exact ordered

/-! ## `sum_of`: `p·pm + q·qm`, for the base case's matrix -/

/-- `sum_of`'s step on the limbs `p` and `q`: `s = pm·p + c1`, `t = qm·q + c2 + (s mod β)`; the limb of `t`, and both carries. -/
def sumStep (β pm qm p q c1 c2 : Nat) : Nat × Nat × Nat :=
  let s := pm * p + c1
  let t := qm * q + c2 + s % β
  (t % β, s / β, t / β)

theorem sumStep_right {β pm qm p q c1 c2 : Nat} (hβ : 1 < β) (hpm : pm < β) (hqm : qm < β) (hp : p < β) (hq : q < β) (h1 : c1 < β)
    (h2 : c2 < β) :
    let r := sumStep β pm qm p q c1 c2
    r.1 + β * (r.2.1 + r.2.2) = pm * p + qm * q + c1 + c2 ∧ r.1 < β ∧ r.2.1 < β ∧ r.2.2 < β := by
  simp only [sumStep]
  have h0 : 0 < β := by omega
  have sq : (β - 1) * (β - 1) + 2 * (β - 1) < β * β := by
    obtain ⟨k, rfl⟩ : ∃ k, β = k + 1 := ⟨β - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; grind
  have m1 : pm * p ≤ (β - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)
  have m2 : qm * q ≤ (β - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize hs : pm * p + c1 = s
  have es := Nat.div_add_mod s β
  have ls := Nat.mod_lt s h0
  generalize hb : s % β = b at *
  generalize hT : qm * q + c2 + b = t
  have et := Nat.div_add_mod t β
  have lt := Nat.mod_lt t h0
  have ra : s / β < β := by rw [Nat.div_lt_iff_lt_mul h0]; omega
  have rc : t / β < β := by rw [Nat.div_lt_iff_lt_mul h0]; omega
  generalize s / β = a at *
  generalize t / β = c at *
  generalize t % β = d at *
  refine ⟨?_, lt, ra, rc⟩
  grind

/-- `sum_of`'s loop, on lists of one length (the code takes 0 for the limbs past the end of one). -/
def sumLoop (β pm qm : Nat) : List Nat → List Nat → Nat → Nat → List Nat × Nat × Nat
  | p :: ps, q :: qs, c1, c2 =>
    let r := sumStep β pm qm p q c1 c2
    let rest := sumLoop β pm qm ps qs r.2.1 r.2.2
    (r.1 :: rest.1, rest.2)
  | _, _, c1, c2 => ([], c1, c2)

theorem sumLoop_right {β pm qm : Nat} (hβ : 1 < β) (hpm : pm < β) (hqm : qm < β) {ps qs : List Nat} (h : ps.length = qs.length)
    (lp : Limbs β ps) (lq : Limbs β qs) {c1 c2 : Nat} (h1 : c1 < β) (h2 : c2 < β) :
    let r := sumLoop β pm qm ps qs c1 c2
    value β r.1 + β ^ ps.length * (r.2.1 + r.2.2) = pm * value β ps + qm * value β qs + c1 + c2
      ∧ r.1.length = ps.length ∧ Limbs β r.1 ∧ r.2.1 < β ∧ r.2.2 < β := by
  induction ps generalizing qs c1 c2 with
  | nil =>
    cases qs with
    | nil => simp [sumLoop, value, Limbs.nil, h1, h2]
    | cons q qs => simp at h
  | cons p ps ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      obtain ⟨hp, lps⟩ := Limbs.cons.1 lp
      obtain ⟨hq, lqs⟩ := Limbs.cons.1 lq
      obtain ⟨e, l1, l2, l3⟩ := sumStep_right hβ hpm hqm hp hq h1 h2
      simp only [sumLoop]
      generalize sumStep β pm qm p q c1 c2 = st at *
      obtain ⟨v, n, l, a2, a3⟩ := ih (qs := qs) (by simpa using h) lps lqs l2 l3
      generalize sumLoop β pm qm ps qs st.2.1 st.2.2 = r at *
      refine ⟨?_, by simp [n], Limbs.cons.2 ⟨l1, l⟩, a2, a3⟩
      simp only [value, List.length_cons, Nat.pow_succ]
      grind

/-- `sum_of`: `p·pm + q·qm`, the last two carries' sum in two limbs above, without the zeros above. -/
def sumOf (p : List Nat) (pm : Nat) (q : List Nat) (qm : Nat) : List Nat :=
  let n := max p.length q.length
  let r := sumLoop (2 ^ 64) pm qm (padTo n p) (padTo n q) 0 0
  norm (r.1 ++ [(r.2.1 + r.2.2) % 2 ^ 64, (r.2.1 + r.2.2) / 2 ^ 64])

/-- **`sum_of` is `p·pm + q·qm`.** -/
theorem sumOf_right {pm qm : Nat} (hpm : pm < 2 ^ 64) (hqm : qm < 2 ^ 64) {p q : List Nat} (lp : Limbs (2 ^ 64) p) (lq : Limbs (2 ^ 64) q) :
    value (2 ^ 64) (sumOf p pm q qm) = value (2 ^ 64) p * pm + value (2 ^ 64) q * qm ∧ Held (2 ^ 64) (sumOf p pm q qm) := by
  have hβ : 1 < 2 ^ 64 := by decide
  have h0 : (0 : Nat) < 2 ^ 64 := by decide
  obtain ⟨vp, np, lpp⟩ := padTo_right (n := max p.length q.length) h0 lp (by omega)
  obtain ⟨vq, nq, lpq⟩ := padTo_right (n := max p.length q.length) h0 lq (by omega)
  obtain ⟨e, len, l, c1, c2⟩ := sumLoop_right hβ hpm hqm (by omega) lpp lpq (c1 := 0) (c2 := 0) h0 h0 (pm := pm) (qm := qm)
  rw [vp, vq, np] at e
  rw [np] at len
  simp only [sumOf]
  generalize sumLoop (2 ^ 64) pm qm (padTo (max p.length q.length) p) (padTo (max p.length q.length) q) 0 0 = r at *
  generalize max p.length q.length = n at *
  refine ⟨?_, (Limbs.append.2 ⟨l, Limbs.cons.2 ⟨Nat.mod_lt _ h0, Limbs.cons.2 ⟨by omega, .nil⟩⟩⟩).norm, norm_normal _⟩
  rw [value_norm, value_append, len]
  simp only [value, Nat.mul_zero, Nat.add_zero]
  have := Nat.div_add_mod (r.2.1 + r.2.2) (2 ^ 64)
  generalize (2 : Nat) ^ 64 = β at *
  grind

/-! ## The base case: `half_gcd_base` -/

/-- `1` where `e`, else `-1`. -/
def sgn (e : Bool) : Int := if e then 1 else -1

theorem ti_sNew_sgn (neg : Bool) (m : List Nat) : ti (sNew neg m) = sgn (!neg) * value (2 ^ 64) m := by
  rw [ti_sNew]; cases neg
  · rw [ti_false]; simp [sgn]
  · rw [ti_true]; simp [sgn]

/-- `half_gcd_base`'s matrix: `[[a, -b], [-c, d]]` where `even`, else `[[-a, b], [c, -d]]`. -/
def baseMat (a b c d : List Nat) (even : Bool) : Mat := ((sNew (!even) a, sNew even b), (sNew even c, sNew (!even) d))

theorem takes_baseMat {a b c d : List Nat} {even : Bool} {X Y x y : Nat} :
    Takes (baseMat a b c d even) X Y x y ↔
      (sgn even * value (2 ^ 64) a * X - sgn even * value (2 ^ 64) b * Y = x
        ∧ -(sgn even * value (2 ^ 64) c * X) + sgn even * value (2 ^ 64) d * Y = y
        ∧ (value (2 ^ 64) a * value (2 ^ 64) d - value (2 ^ 64) b * value (2 ^ 64) c = (1 : Int)
          ∨ value (2 ^ 64) a * value (2 ^ 64) d - value (2 ^ 64) b * value (2 ^ 64) c = (-1 : Int))) := by
  simp only [Takes, baseMat, ti_sNew_sgn, Bool.not_not]
  have s1 : sgn (!even) = -sgn even := by cases even <;> simp [sgn]
  have s2 : sgn even * sgn even = 1 := by cases even <;> simp [sgn]
  rw [s1]
  generalize sgn even = s at *
  have d : s * value (2 ^ 64) a * (s * value (2 ^ 64) d) - -s * value (2 ^ 64) b * (-s * value (2 ^ 64) c)
      = (s * s) * (value (2 ^ 64) a * value (2 ^ 64) d - value (2 ^ 64) b * value (2 ^ 64) c) := by grind
  rw [d, s2, Int.one_mul]
  constructor
  · rintro ⟨e1, e2, e3⟩; exact ⟨by grind, by grind, e3⟩
  · rintro ⟨e1, e2, e3⟩; exact ⟨by grind, by grind, e3⟩

theorem baseMat_held {a b c d : List Nat} {even : Bool} (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) (hc : Held (2 ^ 64) c)
    (hd : Held (2 ^ 64) d) : MHeld (baseMat a b c d even) := ⟨ha, hb, hc, hd⟩

/-- `half_gcd_base`'s loop: while the smaller has more than `stop` limbs, a run of Lehmer's steps, its matrix put after the one so far
(`sum_of`), the rows exchanged where the step exchanged the numbers; else a division, the remainder taken for what it is (`Four::divide`). -/
def baseLoop (o : Ops) (qs : List Nat → List Nat → List Nat) (stop : Nat) :
    (fuel : Nat) → (List Nat × List Nat × List Nat × List Nat × Bool) → List Nat → List Nat →
      (List Nat × List Nat × List Nat × List Nat × Bool) × List Nat × List Nat
  | 0, m, x, y => (m, x, y)
  | fuel + 1, (a, b, c, d, even), x, y =>
    if y.length ≤ stop then ((a, b, c, d, even), x, y) else
    match lehmerStep (qs x y) x y with
    | some (x', y', sw) =>
      let r := cosequence (qs x y) start
      let (ua, ub, va, vb, e) := (r.1.1, r.1.2, r.2.1.1, r.2.1.2, r.2.2)
      let (a', c') := (sumOf a ua c va, sumOf a ub c vb)
      let (b', d') := (sumOf b ua d va, sumOf b ub d vb)
      baseLoop o qs stop fuel (if sw then (c', d', a', b', !(even == e)) else (a', b', c', d', even == e)) x' y'
    | none =>
      let q := (o.divrem x y).1
      baseLoop o qs stop fuel (c, d, o.add a (o.mul q c), o.add b (o.mul q d), !even) y
        (limbsOf (2 ^ 64) (value (2 ^ 64) x % value (2 ^ 64) y))

theorem sgn_beq (e f : Bool) : sgn (e == f) = sgn e * sgn f := by cases e <;> cases f <;> simp [sgn]

theorem sgn_not (e : Bool) : sgn (!e) = -sgn e := by cases e <;> simp [sgn]

/-- **`half_gcd_base`'s loop keeps its matrix taking the numbers it started from to the numbers it has.** -/
theorem baseLoop_right {o : Ops} (ho : o.Right) (qs : List Nat → List Nat → List Nat) {stop fuel : Nat} {a b c d x y : List Nat}
    {even : Bool} {X Y : Nat} (t : Takes (baseMat a b c d even) X Y (value (2 ^ 64) x) (value (2 ^ 64) y))
    (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) (hc : Held (2 ^ 64) c) (hd : Held (2 ^ 64) d)
    (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y) (le : value (2 ^ 64) y ≤ value (2 ^ 64) x) :
    let r := baseLoop o qs stop fuel (a, b, c, d, even) x y
    Takes (baseMat r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2) X Y (value (2 ^ 64) r.2.1) (value (2 ^ 64) r.2.2)
      ∧ Held (2 ^ 64) r.1.1 ∧ Held (2 ^ 64) r.1.2.1 ∧ Held (2 ^ 64) r.1.2.2.1 ∧ Held (2 ^ 64) r.1.2.2.2.1
      ∧ Held (2 ^ 64) r.2.1 ∧ Held (2 ^ 64) r.2.2 ∧ value (2 ^ 64) r.2.2 ≤ value (2 ^ 64) r.2.1 := by
  induction fuel generalizing a b c d x y even with
  | zero => exact ⟨t, ha, hb, hc, hd, hx, hy, le⟩
  | succ fuel ih =>
    simp only [baseLoop]
    split
    · exact ⟨t, ha, hb, hc, hd, hx, hy, le⟩
    have pos : 0 < value (2 ^ 64) y := by
      rename_i c'
      have := hy.2.le_value (β := 2 ^ 64) (by intro e; rw [e] at c'; simp at c')
      have : 0 < (2 ^ 64) ^ (y.length - 1) := Nat.pow_pos (by decide)
      omega
    obtain ⟨t1, t2, det⟩ := takes_baseMat.1 t
    split
    · rename_i x' y' sw e
      obtain ⟨⟨-, le', -, -, l1, l2, n1, n2⟩, mat⟩ := lehmerStep_right hx.1 hy.1 e
      have sd := start_det (qs x y)
      generalize cosequence (qs x y) start = r at *
      obtain ⟨⟨ua, ub⟩, ⟨va, vb⟩, f⟩ := r
      simp only at mat sd ⊢
      obtain ⟨vals, b1, b2, b3, b4⟩ := mat
      obtain ⟨ea, sa⟩ := sumOf_right (by omega : ua < 2 ^ 64) (by omega : va < 2 ^ 64) ha.1 hc.1
      obtain ⟨ec, sc⟩ := sumOf_right (by omega : ub < 2 ^ 64) (by omega : vb < 2 ^ 64) ha.1 hc.1
      obtain ⟨eb, sb⟩ := sumOf_right (by omega : ua < 2 ^ 64) (by omega : va < 2 ^ 64) hb.1 hd.1
      obtain ⟨ed, sdd⟩ := sumOf_right (by omega : ub < 2 ^ 64) (by omega : vb < 2 ^ 64) hb.1 hd.1
      generalize sumOf a ua c va = a' at *
      generalize sumOf a ub c vb = c' at *
      generalize sumOf b ua d va = b' at *
      generalize sumOf b ub d vb = d' at *
      -- the step: `sgn f` times `ua·x - va·y` and `vb·y - ub·x`, and the determinant of its cosequences
      have cd : (ua * vb : Int) - ub * va = sgn f := by cases f <;> simpa [sgn] using sd
      have p : (if f then (ua : Int) * value (2 ^ 64) x - va * value (2 ^ 64) y else va * value (2 ^ 64) y - ua * value (2 ^ 64) x)
          = sgn f * (ua * value (2 ^ 64) x - va * value (2 ^ 64) y) := by cases f <;> simp [sgn] <;> omega
      have q : (if f then (vb : Int) * value (2 ^ 64) y - ub * value (2 ^ 64) x else ub * value (2 ^ 64) x - vb * value (2 ^ 64) y)
          = sgn f * (vb * value (2 ^ 64) y - ub * value (2 ^ 64) x) := by cases f <;> simp [sgn] <;> omega
      rw [p, q] at vals
      have ff : sgn f * sgn f = 1 := by cases f <;> simp [sgn]
      have ee : sgn even * sgn even = 1 := by cases even <;> simp [sgn]
      have ea' : (value (2 ^ 64) a' : Int) = value (2 ^ 64) a * ua + value (2 ^ 64) c * va := by rw [ea]; push_cast; rfl
      have ec' : (value (2 ^ 64) c' : Int) = value (2 ^ 64) a * ub + value (2 ^ 64) c * vb := by rw [ec]; push_cast; rfl
      have eb' : (value (2 ^ 64) b' : Int) = value (2 ^ 64) b * ua + value (2 ^ 64) d * va := by rw [eb]; push_cast; rfl
      have ed' : (value (2 ^ 64) d' : Int) = value (2 ^ 64) b * ub + value (2 ^ 64) d * vb := by rw [ed]; push_cast; rfl
      have det' : (value (2 ^ 64) a' : Int) * value (2 ^ 64) d' - value (2 ^ 64) b' * value (2 ^ 64) c'
          = sgn f * (value (2 ^ 64) a * value (2 ^ 64) d - value (2 ^ 64) b * value (2 ^ 64) c) := by
        rw [ea', eb', ec', ed', ← cd]; grind
      cases sw
      · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at vals ⊢
        obtain ⟨vx, vy⟩ := vals
        apply ih _ sa sb sc sdd ⟨l1, n1⟩ ⟨l2, n2⟩ le'
        rw [takes_baseMat, sgn_beq]
        refine ⟨?_, ?_, ?_⟩
        · rw [vx, ea', eb', ← t1, ← t2]; grind
        · rw [vy, ec', ed', ← t1, ← t2]; grind
        · rw [det']; rcases det with e | e <;> rw [e] <;> cases f <;> simp [sgn]
      · simp only [ite_true, Prod.mk.injEq] at vals ⊢
        obtain ⟨vx, vy⟩ := vals
        apply ih _ sc sdd sa sb ⟨l1, n1⟩ ⟨l2, n2⟩ le'
        rw [takes_baseMat, sgn_not, sgn_beq]
        refine ⟨?_, ?_, ?_⟩
        · rw [vx, ec', ed', ← t1, ← t2]; grind
        · rw [vy, ea', eb', ← t1, ← t2]; grind
        · have : (value (2 ^ 64) c' : Int) * value (2 ^ 64) b' - value (2 ^ 64) d' * value (2 ^ 64) a'
              = -((value (2 ^ 64) a' : Int) * value (2 ^ 64) d' - value (2 ^ 64) b' * value (2 ^ 64) c') := by grind
          rw [this, det']; rcases det with e | e <;> rw [e] <;> cases f <;> simp [sgn]
    · obtain ⟨add, -, mul, divrem⟩ := ho
      obtain ⟨eq, hq, -, -⟩ := divrem x y hx hy pos
      obtain ⟨er, hr⟩ := limbsOf_right (β := 2 ^ 64) (by decide) (value (2 ^ 64) x % value (2 ^ 64) y)
      obtain ⟨m1, s1⟩ := mul _ c hq hc
      obtain ⟨m2, s2⟩ := mul _ d hq hd
      obtain ⟨a1, sa⟩ := add a _ ha s1
      obtain ⟨a2, sb⟩ := add b _ hb s2
      apply ih _ hc hd sa sb hy hr (by rw [er]; exact Nat.le_of_lt (Nat.mod_lt _ pos))
      rw [takes_baseMat, sgn_not, er, a1, a2, m1, m2, eq]
      have dm := Nat.div_add_mod (value (2 ^ 64) x) (value (2 ^ 64) y)
      generalize value (2 ^ 64) x / value (2 ^ 64) y = Q at *
      generalize value (2 ^ 64) x % value (2 ^ 64) y = R at *
      refine ⟨?_, ?_, ?_⟩
      · rw [← t2]; grind
      · have dmi : (value (2 ^ 64) x : Int) = value (2 ^ 64) y * Q + R := by rw [← dm]; push_cast; rfl
        push_cast
        grind
      · push_cast
        rcases det with e | e
        · right; grind
        · left; grind

/-- `half_gcd_base`: its loop from the identity, and the matrix that it leaves. -/
def halfGcdBase (o : Ops) (qs : List Nat → List Nat → List Nat) (x y : List Nat) (stop : Nat) : Mat × List Nat × List Nat :=
  let r := baseLoop o qs stop (value (2 ^ 64) x + value (2 ^ 64) y + 1) ([1], [], [], [1], true) x y
  (baseMat r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.1.2.2.2.2, r.2.1, r.2.2)

theorem halfGcdBase_right {o : Ops} (ho : o.Right) (qs : List Nat → List Nat → List Nat) {x y : List Nat} {stop : Nat}
    (hx : Held (2 ^ 64) x) (hy : Held (2 ^ 64) y) (le : value (2 ^ 64) y ≤ value (2 ^ 64) x) : HalfRight x y (halfGcdBase o qs x y stop) := by
  have one : Held (2 ^ 64) [1] := ⟨Limbs.cons.2 ⟨by decide, .nil⟩, by simp [Normal]⟩
  have zero : Held (2 ^ 64) [] := ⟨.nil, by simp [Normal]⟩
  have t : Takes (baseMat [1] [] [] [1] true) (value (2 ^ 64) x) (value (2 ^ 64) y) (value (2 ^ 64) x) (value (2 ^ 64) y) := by
    rw [takes_baseMat]; simp [sgn, value]
  obtain ⟨t', h1, h2, h3, h4, hx', hy', le'⟩ := baseLoop_right ho qs (stop := stop) (fuel := value (2 ^ 64) x + value (2 ^ 64) y + 1) t one zero zero
    one hx hy le
  exact ⟨t', baseMat_held h1 h2 h3 h4, hx', hy', le'⟩

/-! ## `half_gcd` -/

/-- What a half-gcd gives from `(X, Y)` on: its matrix takes them to the two that it gives, which are held as objects' and the larger first. -/
def HalfFrom (X Y : Nat) (r : Mat × List Nat × List Nat) : Prop :=
  Takes r.1 X Y (value (2 ^ 64) r.2.1) (value (2 ^ 64) r.2.2) ∧ MHeld r.1 ∧ Held (2 ^ 64) r.2.1 ∧ Held (2 ^ 64) r.2.2
    ∧ value (2 ^ 64) r.2.2 ≤ value (2 ^ 64) r.2.1

/-- `half_gcd`'s loop after its first half-gcd: while the smaller has more than `stop` limbs, a division step, then a half-gcd of the top limbs of
both (`reduce_by_top` from limb `2·stop - len(x)` on, or from 1) put after the matrix so far. -/
def halfLoop (o : Ops) (half : List Nat → List Nat → Mat × List Nat × List Nat) (stop : Nat) :
    (fuel : Nat) → Mat → List Nat → List Nat → Mat × List Nat × List Nat
  | 0, m, x, y => (m, x, y)
  | fuel + 1, m, x, y =>
    if y.length ≤ stop then (m, x, y) else
    let qr := o.divrem x y
    let m := divide o m qr.1
    if qr.2.length ≤ stop then (m, y, qr.2) else
    let h := reduceByTop o half y qr.2 (max (2 * stop - y.length) 1)
    halfLoop o half stop fuel (after o h.1 m) h.2.1 h.2.2

theorem drop_le {x y : List Nat} (hx : Limbs (2 ^ 64) x) (hy : Limbs (2 ^ 64) y) (le : value (2 ^ 64) y ≤ value (2 ^ 64) x) (k : Nat) :
    value (2 ^ 64) (y.drop k) ≤ value (2 ^ 64) (x.drop k) := by
  rw [value_drop hx, value_drop hy]; exact Nat.div_le_div_right le

theorem halfLoop_right {o : Ops} (ho : o.Right) {half : List Nat → List Nat → Mat × List Nat × List Nat}
    (hh : ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x → HalfRight x y (half x y))
    {stop fuel : Nat} {m : Mat} {x y : List Nat} {X Y : Nat} (h : HalfFrom X Y (m, x, y)) :
    HalfFrom X Y (halfLoop o half stop fuel m x y) := by
  induction fuel generalizing m x y with
  | zero => exact h
  | succ fuel ih =>
    obtain ⟨t, hm, hx, hy, le⟩ := h
    dsimp only at t hm hx hy le
    simp only [halfLoop]
    split
    · exact ⟨t, hm, hx, hy, le⟩
    rename_i c
    have pos : 0 < value (2 ^ 64) y := by
      have := hy.2.le_value (β := 2 ^ 64) (by intro e; rw [e] at c; simp at c)
      have : 0 < (2 ^ 64) ^ (y.length - 1) := Nat.pow_pos (by decide)
      omega
    have ho' := ho
    obtain ⟨-, -, -, divrem⟩ := ho'
    obtain ⟨eq, hq, er, hr⟩ := divrem x y hx hy pos
    generalize o.divrem x y = qr at *
    obtain ⟨q, r⟩ := qr
    dsimp only at eq hq er hr ⊢
    obtain ⟨td, hd⟩ := divide_takes ho hm hq t eq
    rw [← er] at td
    have rle : value (2 ^ 64) r ≤ value (2 ^ 64) y := by rw [er]; exact Nat.le_of_lt (Nat.mod_lt _ pos)
    split
    · exact ⟨td, hd, hy, hr, rle⟩
    · obtain ⟨th, hm2, hx2, hy2, le2⟩ := reduceByTop_takes ho (half := half) (k := max (2 * stop - y.length) 1) hy hr rle
        (hh _ _ (drop_held hy _) (drop_held hr _) (drop_le hy.1 hr.1 rle _))
      obtain ⟨ta, ha⟩ := after_takes ho hm2 hd td th
      exact ih ⟨ta, ha, hx2, hy2, le2⟩

/-- `half_gcd` (`fuel`, more than the numbers' limbs, is the depth of its recursion): the identity for numbers whose smaller one has no more than
`len(x)/2 + 1` limbs; `half_gcd_base` below `base` limbs; else a half-gcd of the top half put onto the numbers, and `half_gcd`'s loop. -/
def halfGcd (o : Ops) (qs : List Nat → List Nat → List Nat) (base : Nat) : (fuel : Nat) → List Nat → List Nat → Mat × List Nat × List Nat
  | 0, x, y => (identity, x, y)
  | fuel + 1, x, y =>
    if y.length ≤ x.length / 2 + 1 then (identity, x, y) else
    if x.length < base then halfGcdBase o qs x y (x.length / 2 + 1) else
    let h := reduceByTop o (halfGcd o qs base fuel) x y (x.length / 2)
    halfLoop o (halfGcd o qs base fuel) (x.length / 2 + 1) (value (2 ^ 64) h.2.1 + 1) h.1 h.2.1 h.2.2

/-- **A half-gcd's matrix takes the numbers to the two that it gives,** whatever steps it took. -/
theorem halfGcd_right {o : Ops} (ho : o.Right) (qs : List Nat → List Nat → List Nat) (base : Nat) {fuel : Nat} :
    ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x → HalfRight x y (halfGcd o qs base fuel x y) := by
  induction fuel with
  | zero =>
    intro x y hx hy le
    obtain ⟨t, hm⟩ := identity_takes (value (2 ^ 64) x) (value (2 ^ 64) y)
    exact ⟨t, hm, hx, hy, le⟩
  | succ fuel ih =>
    intro x y hx hy le
    simp only [halfGcd]
    split
    · obtain ⟨t, hm⟩ := identity_takes (value (2 ^ 64) x) (value (2 ^ 64) y)
      exact ⟨t, hm, hx, hy, le⟩
    split
    · exact halfGcdBase_right ho qs hx hy le
    have first := reduceByTop_takes ho (half := halfGcd o qs base fuel) (k := x.length / 2) hx hy le
      (ih _ _ (drop_held hx _) (drop_held hy _) (drop_le hx.1 hy.1 le _))
    generalize reduceByTop o (halfGcd o qs base fuel) x y (x.length / 2) = h at first ⊢
    exact halfLoop_right ho ih first

/-! ## `half_gcds`: `gcd_by`'s rounds -/

/-- `half_gcds` (`fuel`, more than the larger number, is more than its rounds): while the smaller has `half` limbs or more, a half-gcd of the top
third of both put onto them (`reduce_by_top` from limb `⌊len(x)/3⌋·2` on, with `half_gcd`, whose recursion is no deeper than the limbs) where the
smaller is long enough for one, then a division. -/
def halfGcds (o : Ops) (qs : List Nat → List Nat → List Nat) (half base : Nat) : (fuel : Nat) → List Nat → List Nat → List Nat × List Nat
  | 0, x, y => (x, y)
  | fuel + 1, x, y =>
    if y.length < half then (x, y) else
    let p := if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
      then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)
    if p.2 = [] then halfGcds o qs half base fuel p.1 p.2 else halfGcds o qs half base fuel p.2 (o.divrem p.1 p.2).2

/-- **`half_gcds` keeps the gcd,** and leaves the larger first. -/
theorem halfGcds_right {o : Ops} (ho : o.Right) (qs : List Nat → List Nat → List Nat) (half base : Nat) {fuel : Nat} :
    ∀ x y, Held (2 ^ 64) x → Held (2 ^ 64) y → value (2 ^ 64) y ≤ value (2 ^ 64) x →
      Nat.gcd (value (2 ^ 64) (halfGcds o qs half base fuel x y).1) (value (2 ^ 64) (halfGcds o qs half base fuel x y).2)
          = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
        ∧ value (2 ^ 64) (halfGcds o qs half base fuel x y).2 ≤ value (2 ^ 64) (halfGcds o qs half base fuel x y).1
        ∧ Held (2 ^ 64) (halfGcds o qs half base fuel x y).1 ∧ Held (2 ^ 64) (halfGcds o qs half base fuel x y).2 := by
  induction fuel with
  | zero => intro x y hx hy le; exact ⟨rfl, le, hx, hy⟩
  | succ fuel ih =>
    intro x y hx hy le
    simp only [halfGcds]
    split
    · exact ⟨rfl, le, hx, hy⟩
    -- the half-gcd, where there is one: the gcd stays, and the larger is first
    have first : Nat.gcd (value (2 ^ 64) (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
          then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)).1)
        (value (2 ^ 64) (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
          then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)).2) = Nat.gcd (value (2 ^ 64) x) (value (2 ^ 64) y)
        ∧ value (2 ^ 64) (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
          then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)).2
          ≤ value (2 ^ 64) (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
          then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)).1
        ∧ Held (2 ^ 64) (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
          then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)).1
        ∧ Held (2 ^ 64) (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
          then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)).2 := by
      split
      · obtain ⟨t, -, h1, h2, l⟩ := reduceByTop_takes ho (half := halfGcd o qs base x.length) (k := x.length / 3 * 2) hx hy le
          (halfGcd_right ho qs base _ _ (drop_held hx _) (drop_held hy _) (drop_le hx.1 hy.1 le _))
        exact ⟨t.gcd, l, h1, h2⟩
      · exact ⟨rfl, le, hx, hy⟩
    generalize (if x.length / 3 * 2 + (x.length - x.length / 3 * 2) / 2 + 1 < y.length
      then (reduceByTop o (halfGcd o qs base x.length) x y (x.length / 3 * 2)).2 else (x, y)) = p at first ⊢
    obtain ⟨g, l, h1, h2⟩ := first
    split
    · obtain ⟨g', r⟩ := ih p.1 p.2 h1 h2 l
      exact ⟨by rw [g', g], r⟩
    · rename_i ne
      have pos : 0 < value (2 ^ 64) p.2 := by
        have := h2.2.le_value (β := 2 ^ 64) ne
        have : 0 < (2 ^ 64) ^ (p.2.length - 1) := Nat.pow_pos (by decide)
        omega
      have ho' := ho
      obtain ⟨-, -, -, divrem⟩ := ho'
      obtain ⟨-, -, er, hr⟩ := divrem p.1 p.2 h1 h2 pos
      obtain ⟨g', r⟩ := ih p.2 (o.divrem p.1 p.2).2 h2 hr (by rw [er]; exact Nat.le_of_lt (Nat.mod_lt _ pos))
      refine ⟨?_, r⟩
      rw [g', er, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, g]

/-- **`gcd_mag_into` is `Nat.gcd`, given the arithmetic:** the twos, a word or two, Lehmer's steps whatever the top limbs give, and the half-gcds
whatever steps they take, for any sums, differences, products and divisions of magnitudes that are right (`Ops.Right`) and any remainder by a limb
that's right (`Rest`). (That the code's own are such an `Ops` isn't shown here: `addMag_right`, `subMag_right`, `product_right` and `divMag_right`
are each about one of them.) -/
theorem gcdMag_proved {o : Ops} (ho : o.Right) (qs : List Nat → List Nat → List Nat) (half base : Nat) {rest : List Nat → Nat → Nat}
    (hr : Rest rest) {a b : List Nat} (ha : Held (2 ^ 64) a) (hb : Held (2 ^ 64) b) :
    gcdMag rest (fun x y => gcdBy qs (fun x y => halfGcds o qs half base (value (2 ^ 64) x + 2) x y) rest (limbsOf (2 ^ 64) x)
      (limbsOf (2 ^ 64) y)) a b = Nat.gcd (value (2 ^ 64) a) (value (2 ^ 64) b) :=
  gcdMag_lehmer qs hr (fun x y hx hy le => halfGcds_right ho qs half base x y hx hy le) ha hb

end BigNumbers
