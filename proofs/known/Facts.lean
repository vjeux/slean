/-!
# What is known of a word

A word of `w` bits is a number below `2 ^ w`. Of a variable is known the least and the greatest number that it may be, and whether it's odd,
if that's known. Each rule here says what is known of what an instruction gives, or where a condition holds, and is proved.
-/

namespace Known

/-- What is known of a number. -/
structure Fact where
  lo : Nat
  hi : Nat
  odd : Option Bool := none
  deriving DecidableEq, Repr

/-- Whether `n` is as `f` says. -/
def Fact.Of (f : Fact) (n : Nat) : Prop := f.lo ≤ n ∧ n ≤ f.hi ∧ ∀ b, f.odd = some b → n % 2 = b.toNat

/-- Of any word of `w` bits. -/
def any (w : Nat) : Fact := { lo := 0, hi := 2 ^ w - 1 }

/-- Whether all that `less` says is so by `f`. -/
def Fact.says (f less : Fact) : Bool := less.lo ≤ f.lo && f.hi ≤ less.hi && (less.odd.isNone || less.odd == f.odd)

theorem says_right {f less : Fact} (h : f.says less = true) (hf : f.Of n) : less.Of n := by
  simp only [Fact.says, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Nat.le_trans h1 hf.1, Nat.le_trans hf.2.1 h2, fun b hb => ?_⟩
  rcases h3 with h3 | h3
  · rw [h3] at hb; cases hb
  · exact hf.2.2 b (h3 ▸ hb)

/-- The least number that's as odd as is known, and the greatest one. -/
def Fact.fit (f : Fact) : Fact :=
  match f.odd with
  | none => f
  | some b => { f with lo := if f.lo % 2 = b.toNat then f.lo else f.lo + 1, hi := if f.hi % 2 = b.toNat then f.hi else f.hi - 1 }

theorem fit_right {f : Fact} (h : f.Of n) : f.fit.Of n := by
  unfold Fact.fit
  cases ho : f.odd with
  | none => exact h
  | some b =>
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := h3 b ho
    refine ⟨?_, ?_, fun c hc => h3 c (by rw [ho] at *; exact hc)⟩
    · show (if f.lo % 2 = b.toNat then f.lo else f.lo + 1) ≤ n
      split <;> cases b <;> simp_all <;> omega
    · show n ≤ (if f.hi % 2 = b.toNat then f.hi else f.hi - 1)
      split <;> cases b <;> simp_all <;> omega

/-- One number alone is as odd as it is. -/
def Fact.point (f : Fact) : Fact := if f.lo = f.hi then { f with odd := some (f.lo % 2 == 1) } else f

theorem point_right {f : Fact} (h : f.Of n) : f.point.Of n := by
  unfold Fact.point
  split
  · next e =>
    refine ⟨h.1, h.2.1, fun b hb => ?_⟩
    simp only [Option.some.injEq] at hb; subst hb
    have : n = f.lo := by have h1 := h.1; have h2 := h.2.1; omega
    subst this
    rcases Nat.mod_two_eq_zero_or_one f.lo with h | h <;> simp [h]
  · exact h

/-- What `f` says, as narrow as it is by itself. -/
def Fact.tidy (f : Fact) : Fact := f.fit.point

theorem tidy_right {f : Fact} (h : f.Of n) : f.tidy.Of n := point_right (fit_right h)

/-- Of a number that is as `f` and as `g` say. -/
def Fact.both (f g : Fact) : Fact := Fact.tidy { lo := max f.lo g.lo, hi := min f.hi g.hi, odd := f.odd <|> g.odd }

theorem both_right {f g : Fact} (hf : f.Of n) (hg : g.Of n) : (f.both g).Of n := by
  refine tidy_right ⟨Nat.max_le.2 ⟨hf.1, hg.1⟩, Nat.le_min.2 ⟨hf.2.1, hg.2.1⟩, fun b hb => ?_⟩
  cases ho : f.odd with
  | none => exact hg.2.2 b (by simpa [ho] using hb)
  | some c => exact hf.2.2 b (by simpa [ho] using hb)

/-- Whether no number is as `f` says. -/
def Fact.none (f : Fact) : Bool := f.hi < f.lo

theorem none_right {f : Fact} (h : f.none = true) (hf : f.Of n) : False := by
  simp only [Fact.none, decide_eq_true_eq] at h; exact absurd (Nat.le_trans hf.1 hf.2.1) (by omega)

/-- Of a number that is as `f` or as `g` says. -/
def Fact.either (f g : Fact) : Fact := { lo := min f.lo g.lo, hi := max f.hi g.hi, odd := if f.odd = g.odd then f.odd else .none }

theorem either_left {f g : Fact} (hf : f.Of n) : (f.either g).Of n := by
  refine ⟨Nat.le_trans (Nat.min_le_left ..) hf.1, Nat.le_trans hf.2.1 (Nat.le_max_left ..), fun b hb => ?_⟩
  simp only [Fact.either] at hb; split at hb
  · exact hf.2.2 b hb
  · cases hb

theorem either_right {f g : Fact} (hg : g.Of n) : (f.either g).Of n := by
  refine ⟨Nat.le_trans (Nat.min_le_right ..) hg.1, Nat.le_trans hg.2.1 (Nat.le_max_right ..), fun b hb => ?_⟩
  simp only [Fact.either] at hb; split at hb
  · next h => exact hg.2.2 b (h ▸ hb)
  · cases hb

/-- The number `k` alone. -/
def exact (k : Nat) : Fact := { lo := k, hi := k, odd := some (k % 2 == 1) }

theorem exact_right : (exact k).Of k := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, fun b hb => ?_⟩
  simp only [exact, Option.some.injEq] at hb; subst hb
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem any_right (h : n < 2 ^ w) : (any w).Of n := ⟨Nat.zero_le _, by simp only [any]; omega, fun _ h => by simp [any] at h⟩

/-- Whether two numbers differ in being odd. -/
def apart (f g : Fact) : Option Bool := match f.odd, g.odd with | some a, some b => some (a != b) | _, _ => .none

theorem apart_add {f g : Fact} (hm : f.Of m) (hn : g.Of n) (h : apart f g = some b) : (m + n) % 2 = b.toNat := by
  unfold apart at h; split at h
  · next a c ha hc =>
    have h1 := hm.2.2 a ha; have h2 := hn.2.2 c hc
    simp only [Option.some.injEq] at h; subst h
    cases a <;> cases c <;> simp_all <;> omega
  · cases h

/-- What a sum is, and whether it had no room in `w` bits, if that's known. -/
def sum (w : Nat) (f g : Fact) : Fact × Option Bool :=
  let odd := apart f g
  if f.hi + g.hi < 2 ^ w then ({ lo := f.lo + g.lo, hi := f.hi + g.hi, odd }, some false)
  else if 2 ^ w ≤ f.lo + g.lo then ({ lo := f.lo + g.lo - 2 ^ w, hi := f.hi + g.hi - 2 ^ w, odd := if w = 0 then .none else odd }, some true)
  else ({ any w with odd := if w = 0 then .none else odd }, .none)

theorem pow_even (h : w ≠ 0) : 2 ^ w % 2 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; rw [Nat.pow_succ]; omega

theorem mod_mod_two (h : w ≠ 0) : n % 2 ^ w % 2 = n % 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem sum_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (hw : m < 2 ^ w) (hw' : n < 2 ^ w) :
    (sum w f g).1.Of ((m + n) % 2 ^ w) ∧ ∀ b, (sum w f g).2 = some b → b = decide (2 ^ w ≤ m + n) := by
  have hp : ∀ b, apart f g = some b → (m + n) % 2 = b.toNat := fun b => apart_add hm hn
  obtain ⟨h1, h2, _⟩ := hm; obtain ⟨h3, h4, _⟩ := hn
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod : ∀ b, (if w = 0 then .none else apart f g) = some b → (m + n) % 2 ^ w % 2 = b.toNat := fun b hb => by
    split at hb
    · cases hb
    · next h0 => rw [mod_mod_two h0]; exact hp b hb
  simp only [sum]
  split
  · next h => rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨⟨by simp only; omega, by simp only; omega, hp⟩, by simp; omega⟩
  · split
    · next h =>
      refine ⟨⟨?_, ?_, hmod⟩, by simp; omega⟩ <;> rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] <;> simp only <;> omega
    · exact ⟨⟨Nat.zero_le _, by have := Nat.mod_lt (m + n) hpos; simp only [any]; omega, hmod⟩, by simp⟩

/-- What a difference is, and whether it's below 0, if that's known. -/
def less (w : Nat) (f g : Fact) : Fact × Option Bool :=
  let odd := if w = 0 then .none else apart f g
  if g.hi ≤ f.lo then ({ lo := f.lo - g.hi, hi := f.hi - g.lo, odd }, some false)
  else ({ any w with odd }, if f.hi < g.lo then some true else .none)

theorem less_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (hw : m < 2 ^ w) (hw' : n < 2 ^ w) :
    (less w f g).1.Of ((2 ^ w - n + m) % 2 ^ w) ∧ ∀ b, (less w f g).2 = some b → b = decide (m < n) := by
  have hp : ∀ b, apart f g = some b → (m + n) % 2 = b.toNat := fun b => apart_add hm hn
  obtain ⟨h1, h2, _⟩ := hm; obtain ⟨h3, h4, _⟩ := hn
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod : ∀ b, (if w = 0 then .none else apart f g) = some b → (2 ^ w - n + m) % 2 ^ w % 2 = b.toNat := fun b hb => by
    split at hb
    · cases hb
    · next h0 =>
      rw [mod_mod_two h0, ← hp b hb]
      have := pow_even h0; omega
  simp only [less]
  split
  · next h =>
    refine ⟨⟨?_, ?_, hmod⟩, by simp; omega⟩ <;> rw [show 2 ^ w - n + m = m - n + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] <;>
      simp only <;> omega
  · refine ⟨⟨Nat.zero_le _, by have := Nat.mod_lt (2 ^ w - n + m) hpos; simp only [any]; omega, hmod⟩, fun b hb => ?_⟩
    by_cases hlt : f.hi < g.lo
    · simp only [hlt, ite_true, Option.some.injEq] at hb; subst hb; simp; omega
    · simp only [hlt, ite_false] at hb; cases hb

/-- What `a &&& b` is. -/
def and (f g : Fact) : Fact :=
  { lo := 0, hi := min f.hi g.hi, odd := match f.odd, g.odd with
    | some a, some b => some (a && b)
    | some false, _ | _, some false => some false
    | _, _ => .none }

theorem and_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) : (and f g).Of (m &&& n) := by
  refine ⟨Nat.zero_le _, Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left hm.2.1, Nat.le_trans Nat.and_le_right hn.2.1⟩, fun b hb => ?_⟩
  have h : (m &&& n) % 2 = (m % 2) &&& (n % 2) := by rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod]; ac_nf
  rw [h]
  have h1 := Nat.mod_two_eq_zero_or_one m; have h2 := Nat.mod_two_eq_zero_or_one n
  simp only [and] at hb
  cases hf : f.odd with
  | none => cases hg : g.odd with
    | none => simp [hf, hg] at hb
    | some c => cases c <;> simp [hf, hg] at hb; subst hb; have := hn.2.2 false hg; simp_all
  | some a => cases hg : g.odd with
    | none => cases a <;> simp [hf, hg] at hb; subst hb; have := hm.2.2 false hf; simp_all
    | some c =>
      simp only [hf, hg, Option.some.injEq] at hb; subst hb
      have h3 := hm.2.2 a hf; have h4 := hn.2.2 c hg
      cases a <;> cases c <;> simp_all

/-- What `a >>> k` is. -/
def shr (f : Fact) (k : Nat) : Fact := { lo := f.lo / 2 ^ k, hi := f.hi / 2 ^ k, odd := if k = 0 then f.odd else .none }

theorem shr_right {f : Fact} (h : f.Of n) : (shr f k).Of (n / 2 ^ k) := by
  refine ⟨Nat.div_le_div_right h.1, Nat.div_le_div_right h.2.1, fun b hb => ?_⟩
  simp only [shr] at hb; split at hb
  · next hk => subst hk; simpa using h.2.2 b hb
  · cases hb

/-- What the lowest `r` bits of a number are. -/
def reduce (r : Nat) (f : Fact) : Fact := if f.hi < 2 ^ r then f else { any r with odd := if r = 0 then .none else f.odd }

theorem reduce_right {f : Fact} (h : f.Of n) : (reduce r f).Of (n % 2 ^ r) := by
  unfold reduce
  split
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2.1 ‹_›)]; exact h
  · have hr := any_right (Nat.mod_lt n (Nat.two_pow_pos r))
    refine ⟨hr.1, hr.2.1, fun b hb => ?_⟩
    simp only at hb; split at hb
    · cases hb
    · next h0 => rw [mod_mod_two h0]; exact h.2.2 b hb

/-- What a comparison of two numbers says, if that's known: whether they are equal, and whether the first is below the second. -/
def eq (f g : Fact) : Option Bool :=
  if f.hi < g.lo || g.hi < f.lo || apart f g == some true then some false
  else if f.lo == f.hi && g.lo == g.hi && f.lo == g.lo then some true else .none

def lt (f g : Fact) : Option Bool := if f.hi < g.lo then some true else if g.hi ≤ f.lo then some false else .none

theorem eq_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (h : eq f g = some b) : b = decide (m = n) := by
  have h1 := hm.1; have h2 := hm.2.1; have h3 := hn.1; have h4 := hn.2.1
  simp only [eq] at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    refine (decide_eq_false ?_).symm
    rintro rfl
    rcases hc with (hc | hc) | hc
    · omega
    · omega
    · have := apart_add hm hn hc; simp at this; omega
  · split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact (decide_eq_true (by omega)).symm
    · cases h

theorem lt_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (h : lt f g = some b) : b = decide (m < n) := by
  have h1 := hm.1; have h2 := hm.2.1; have h3 := hn.1; have h4 := hn.2.1
  simp only [lt] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact (decide_eq_true (by omega)).symm
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact (decide_eq_false (by omega)).symm
    · cases h

/-- What is known of a byte that a comparison gives. -/
def bit (b : Option Bool) : Fact := match b with | some b => exact b.toNat | .none => { lo := 0, hi := 1 }

theorem bit_right {b : Option Bool} {c : Bool} (h : ∀ d, b = some d → d = c) : (bit b).Of c.toNat := by
  cases b with
  | none => refine ⟨Nat.zero_le _, by cases c <;> simp [bit], fun _ h => by simp [bit] at h⟩
  | some d => rw [h d rfl]; exact exact_right

/-- What is known of two numbers more where they are equal, aren't, or the first is below the second, or not. -/
def whenEq (f g : Fact) (yes : Bool) : Fact × Fact :=
  if yes then (f.both g, f.both g) else
    let but (f g : Fact) := if g.lo = g.hi then (if f.lo = g.lo then f.both { f with lo := f.lo + 1 } else if f.hi = g.lo then f.both { f with hi := f.hi - 1 } else f) else f
    (but f g, but g f)

theorem but_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (h : m ≠ n) :
    (if g.lo = g.hi then (if f.lo = g.lo then f.both { f with lo := f.lo + 1 } else if f.hi = g.lo then f.both { f with hi := f.hi - 1 } else f) else f).Of m := by
  have h1 := hm.1; have h2 := hm.2.1; have h3 := hn.1; have h4 := hn.2.1
  split
  · split
    · exact both_right hm ⟨by simp only; omega, h2, hm.2.2⟩
    · split
      · exact both_right hm ⟨h1, by simp only; omega, hm.2.2⟩
      · exact hm
  · exact hm

theorem whenEq_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (h : yes = decide (m = n)) :
    (whenEq f g yes).1.Of m ∧ (whenEq f g yes).2.Of n := by
  subst h
  by_cases e : m = n
  · subst e; simp only [whenEq, decide_true, ite_true]; exact ⟨both_right hm hn, both_right hm hn⟩
  · simp only [whenEq, e, decide_false, Bool.false_eq_true, ite_false]; exact ⟨but_right hm hn e, but_right hn hm (Ne.symm e)⟩

def whenLt (f g : Fact) (yes : Bool) : Fact × Fact :=
  if yes then (f.both { f with hi := g.hi - 1 }, g.both { g with lo := f.lo + 1 }) else (f.both { f with lo := g.lo }, g.both { g with hi := f.hi })

theorem whenLt_right {f g : Fact} (hm : f.Of m) (hn : g.Of n) (h : yes = decide (m < n)) :
    (whenLt f g yes).1.Of m ∧ (whenLt f g yes).2.Of n := by
  have h1 := hm.1; have h2 := hm.2.1; have h3 := hn.1; have h4 := hn.2.1
  subst h
  by_cases e : m < n
  · simp only [whenLt, e, decide_true, ite_true]
    exact ⟨both_right hm ⟨h1, by simp only; omega, hm.2.2⟩, both_right hn ⟨by simp only; omega, h4, hn.2.2⟩⟩
  · simp only [whenLt, e, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨both_right hm ⟨by simp only; omega, h2, hm.2.2⟩, both_right hn ⟨h3, by simp only; omega, hn.2.2⟩⟩

end Known
