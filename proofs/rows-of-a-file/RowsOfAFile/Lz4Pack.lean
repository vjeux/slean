import RowsOfAFile.Lz4
import RowsOfAFile.Words

/-!
# Both ways to pack say what they were given

`best` and `quick` of `form/lz4_pack.rs`.
-/

namespace RowsOfAFile

open Out

/-- `a - b` where nothing beside it says that it can be taken away. -/
def sub (a b : Nat) : Out Nat := if b ≤ a then ok (a - b) else panics

theorem sub_is {a b : Nat} (h : b ≤ a) : sub a b = ok (a - b) := by rw [sub, ite_eq_left h]

/-- `four`. -/
def four (b : Bytes) (at_ : Nat) : Out Nat := le <$> cut b at_ 4

/-- `hash`: `four(b, at).wrapping_mul(2_654_435_761) >> (32 - BITS)`. -/
def hashOf (bits v : Nat) : Nat := (v * 2654435761 % 2 ^ 32) >>> (32 - bits)

theorem hashOf_lt {bits v : Nat} (h : bits ≤ 32) : hashOf bits v < 2 ^ bits := by
  unfold hashOf
  rw [Nat.shiftRight_eq_div_pow]
  have := Nat.mod_lt (v * 2654435761) (Nat.two_pow_pos 32)
  refine Nat.div_lt_of_lt_mul ?_
  rwa [← Nat.pow_add, show 32 - bits + bits = 32 by omega]

/-- `vec![u32::MAX; n]`, `vec![0u32; n]`. -/
def filled (n v : Nat) : Words := ⟨n, fun _ => v⟩

/-! ## `same` -/

/-- `while b < end && bytes[a] == bytes[b]`. -/
def sameBytes (b : Bytes) (end_ p q : Nat) : Out Nat :=
  if q < end_ then do
    let x ← byteAt b p
    let y ← byteAt b q
    if x = y then sameBytes b end_ (p + 1) (q + 1) else ok q
  else ok q
termination_by end_ - q

/-- `while b + 8 <= end`: by words, and then by bytes. What's given back is where they differ, or the end. -/
def sameWords (b : Bytes) (end_ p q : Nat) : Out Nat :=
  if q + 8 ≤ end_ then do
    let x ← wordAt b p
    let y ← wordAt b q
    if x ^^^ y ≠ 0 then ok (q + trailingZeros (x ^^^ y) / 8) else sameWords b end_ (p + 8) (q + 8)
  else sameBytes b end_ p q
termination_by end_ - q

/-- `same`. -/
def same (b : Bytes) (p q end_ : Nat) : Out Nat := do
  let r ← sameWords b end_ p q
  ok (r - q)

theorem xor_split {k a m x y : Nat} (ha : a < 2 ^ k) (hm : m < 2 ^ k) : (a + 2 ^ k * x) ^^^ (m + 2 ^ k * y) = (a ^^^ m) + 2 ^ k * (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ham : a ^^^ m < 2 ^ k := Nat.xor_lt_two_pow ha hm
  rw [Nat.testBit_xor, Nat.add_comm a, Nat.add_comm m, Nat.add_comm (a ^^^ m), Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hm, Nat.testBit_two_pow_mul_add _ ham]
  split <;> simp [Nat.testBit_xor]

theorem xor_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (·.testBit i) h
  simpa [Nat.testBit_xor] using this

/-- Each number but 0 is odd, so many times doubled. -/
theorem odd_part {v : Nat} (h : v ≠ 0) : ∃ j m, v = 2 ^ j * (2 * m + 1) := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    by_cases o : v % 2 = 1
    · exact ⟨0, v / 2, by simp; omega⟩
    · obtain ⟨j, m, e⟩ := ih (v / 2) (by omega) (by omega)
      exact ⟨j + 1, m, by rw [Nat.pow_succ, Nat.mul_right_comm, ← e]; omega⟩

/-- **The lowest bit in which two numbers differ is in the first byte in which they do.** -/
theorem first_differs {x y : Bytes} (l : x.length = y.length) (h : le x ^^^ le y ≠ 0) :
    ∃ k j m, j < 8 ∧ k < x.length ∧ le x ^^^ le y = 2 ^ (8 * k + j) * (2 * m + 1) ∧ (∀ i, i < k → x[i]? = y[i]?) ∧ x[k]? ≠ y[k]? := by
  induction x generalizing y with
  | nil => cases y with
    | nil => simp [le] at h
    | cons => simp at l
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons c y =>
      have ha := a.toNat_lt
      have hc := c.toNat_lt
      have e : le (a :: x) ^^^ le (c :: y) = (a.toNat ^^^ c.toNat) + 2 ^ 8 * (le x ^^^ le y) := xor_split ha hc
      by_cases d : a = c
      · subst d
        rw [Nat.xor_self, Nat.zero_add] at e
        obtain ⟨k, j, m, h1, h2, h3, h4, h5⟩ := ih (by simpa using l) (fun z => h (by rw [e, z]))
        refine ⟨k + 1, j, m, h1, by simp; omega, ?_, fun i hi => ?_, by simpa using h5⟩
        · rw [e, h3, ← Nat.mul_assoc, ← Nat.pow_add, show 8 + (8 * k + j) = 8 * (k + 1) + j by omega]
        · cases i with
          | zero => rfl
          | succ i => simpa using h4 i (by omega)
      · have ne : a.toNat ^^^ c.toNat ≠ 0 := fun z => d (UInt8.toNat.inj (xor_zero z))
        have lt : a.toNat ^^^ c.toNat < 2 ^ 8 := Nat.xor_lt_two_pow ha hc
        obtain ⟨j, m, o⟩ := odd_part ne
        have j8 : j < 8 := by
          rcases Nat.lt_or_ge j 8 with g | g
          · exact g
          · have := Nat.pow_le_pow_right (n := 2) (by decide) g
            have : 2 ^ j ≤ 2 ^ j * (2 * m + 1) := Nat.le_mul_of_pos_right _ (by omega)
            omega
        refine ⟨0, j, m + 2 ^ (7 - j) * (le x ^^^ le y), j8, by simp, ?_, by simp, by simpa using d⟩
        have two : 2 ^ 8 = 2 ^ j * (2 * 2 ^ (7 - j)) := by rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        rw [e, o, two, Nat.mul_zero, Nat.zero_add]
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.add_assoc]
        congr 1
        rw [Nat.add_comm]

theorem byteAt_eq {b : Bytes} {i : Nat} (h : i < b.length) : byteAt b i = ok b[i].toNat := byteAt_is (List.getElem?_eq_getElem h)

/-- **`same` counts the bytes that are the same,** all of them before the end. -/
theorem sameBytes_is {b : Bytes} {end_ p q : Nat} (h1 : p ≤ q) (h2 : q ≤ end_) (h3 : end_ ≤ b.length) :
    ∃ r, sameBytes b end_ p q = ok r ∧ q ≤ r ∧ r ≤ end_ ∧ (∀ i, i < r - q → b[q + i]? = b[p + i]?) ∧ (r = end_ ∨ b[r]? ≠ b[p + (r - q)]?) := by
  induction hk : end_ - q using Nat.strongRecOn generalizing p q with
  | _ k ih =>
    rw [sameBytes]
    split
    · next lt =>
      rw [byteAt_eq (by omega : p < b.length), byteAt_eq (by omega : q < b.length)]
      simp only [ok_then]
      split
      · next e =>
        obtain ⟨r, e1, r1, r2, r3, r4⟩ := ih (end_ - (q + 1)) (by omega) (p := p + 1) (q := q + 1) (by omega) (by omega) rfl
        refine ⟨r, e1, by omega, r2, fun i hi => ?_, ?_⟩
        · cases i with
          | zero => rw [Nat.add_zero, Nat.add_zero, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), UInt8.toNat.inj e]
          | succ i =>
            have := r3 i (by omega)
            rwa [show q + 1 + i = q + (i + 1) by omega, show p + 1 + i = p + (i + 1) by omega] at this
        · rcases r4 with g | g
          · exact .inl g
          · right; rwa [show p + 1 + (r - (q + 1)) = p + (r - q) by omega] at g
      · next ne =>
        refine ⟨q, rfl, Nat.le_refl _, by omega, by simp, .inr ?_⟩
        rw [Nat.sub_self, Nat.add_zero, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        intro g
        exact ne (congrArg UInt8.toNat (Option.some.inj g)).symm
    · exact ⟨q, rfl, Nat.le_refl _, h2, by simp, .inl (by omega)⟩

theorem sameWords_is {b : Bytes} {end_ p q : Nat} (h1 : p ≤ q) (h2 : q ≤ end_) (h3 : end_ ≤ b.length) :
    ∃ r, sameWords b end_ p q = ok r ∧ q ≤ r ∧ r ≤ end_ ∧ (∀ i, i < r - q → b[q + i]? = b[p + i]?) ∧ (r = end_ ∨ b[r]? ≠ b[p + (r - q)]?) := by
  induction hk : end_ - q using Nat.strongRecOn generalizing p q with
  | _ k ih =>
    rw [sameWords]
    split
    · next lt =>
      have at_ : ∀ s i, i < 8 → ((b.drop s).take 8)[i]? = b[s + i]? := fun s i hi => by rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      have ln : ∀ s, s + 8 ≤ b.length → ((b.drop s).take 8).length = 8 := fun s hs => by simp; omega
      simp only [wordAt, cut_of (by omega : p + 8 ≤ b.length), cut_of (by omega : q + 8 ≤ b.length), map_ok, ok_then]
      split
      · next ne =>
        obtain ⟨k, j, m, j8, k8, e, s, d⟩ := first_differs (by rw [ln p (by omega), ln q (by omega)]) ne
        rw [ln p (by omega)] at k8
        have tz : trailingZeros (le ((b.drop p).take 8) ^^^ le ((b.drop q).take 8)) / 8 = k := by
          rw [e, trailingZeros, trailingZeros_go (by omega)]; omega
        rw [tz]
        refine ⟨q + k, rfl, by omega, by omega, fun i hi => ?_, .inr ?_⟩
        · have := s i (by omega)
          rw [at_ p i (by omega), at_ q i (by omega)] at this
          exact this.symm
        · rw [at_ p k k8, at_ q k k8] at d
          rw [show q + k - q = k by omega]
          exact fun g => d g.symm
      · next z =>
        have z : le ((b.drop p).take 8) = le ((b.drop q).take 8) := xor_zero (by omega)
        have all8 : ∀ i, i < 8 → b[q + i]? = b[p + i]? := by
          -- (words are the same where all their bytes are)
          intro i hi
          have inj : ∀ (x y : Bytes), x.length = y.length → le x = le y → x = y := by
            intro x
            induction x with
            | nil => intro y l _; cases y with
              | nil => rfl
              | cons => simp at l
            | cons a x ih =>
              intro y l e
              cases y with
              | nil => simp at l
              | cons c y =>
                have := a.toNat_lt; have := c.toNat_lt
                simp only [le] at e
                rw [UInt8.toNat.inj (show a.toNat = c.toNat by omega), ih y (by simpa using l) (by omega)]
          have := inj _ _ (by rw [ln p (by omega), ln q (by omega)]) z
          rw [← at_ q i hi, ← at_ p i hi, this]
        obtain ⟨r, e1, r1, r2, r3, r4⟩ := ih (end_ - (q + 8)) (by omega) (p := p + 8) (q := q + 8) (by omega) (by omega) rfl
        refine ⟨r, e1, by omega, r2, fun i hi => ?_, ?_⟩
        · by_cases c : i < 8
          · exact all8 i c
          · have := r3 (i - 8) (by omega)
            rwa [show q + 8 + (i - 8) = q + i by omega, show p + 8 + (i - 8) = p + i by omega] at this
        · rcases r4 with g | g
          · exact .inl g
          · right; rwa [show p + 8 + (r - (q + 8)) = p + (r - q) by omega] at g
    · exact sameBytes_is h1 h2 h3

theorem same_is {b : Bytes} {end_ p q : Nat} (h1 : p ≤ q) (h2 : q ≤ end_) (h3 : end_ ≤ b.length) :
    ∃ n, same b p q end_ = ok n ∧ q + n ≤ end_ ∧ (∀ i, i < n → b[q + i]? = b[p + i]?) ∧ ∀ m, q + m ≤ end_ → (∀ i, i < m → b[q + i]? = b[p + i]?) → m ≤ n := by
  obtain ⟨r, e, r1, r2, r3, r4⟩ := sameWords_is h1 h2 h3
  refine ⟨r - q, by rw [same, e]; rfl, by omega, r3, fun m m1 m2 => ?_⟩
  rcases r4 with g | g
  · omega
  · rcases Nat.lt_or_ge (r - q) m with c | c
    · have := m2 (r - q) c
      rw [show q + (r - q) = r by omega] at this
      exact absurd this g
    · exact c

/-! ## `quick` -/

/-- `while start > from && a > 0 && b[a - 1] == b[start - 1]`. -/
def backwards (b : Bytes) (from_ : Nat) : (a start : Nat) → Out (Nat × Nat)
  | 0, start => ok (0, start)
  | a + 1, start =>
    if start > from_ then do
      let x ← byteAt b a
      let y ← byteAt b (start - 1)
      if x = y then backwards b from_ a (start - 1) else ok (a + 1, start)
    else ok (a + 1, start)

/-- The loop of `quick`, and the last sequence: what's put behind what there is. (`FARTHEST` is 65,535.) Each round goes on by a place at least. `hash` is what's worked out of `four`. -/
def quickLoop (b : Bytes) (hash : Nat → Nat) (end_ starts : Nat) : (rounds at_ from_ : Nat) → Words → Out Bytes
  | 0, _, _, _ => panics
  | rounds + 1, at_, from_, last =>
    if at_ < starts then do
      let h := hash (← four b at_)
      let known ← last.get h
      let last ← last.set h at_
      -- `known >= at || at - known > FARTHEST || four(b, known) != four(b, at)`
      let goes ← (if known ≥ at_ then ok false else if at_ - known > 65535 then ok false else do ok ((← four b known) = (← four b at_)))
      if goes = false then do
        let far ← sub at_ from_
        quickLoop b hash end_ starts rounds (at_ + (1 + far / 64)) from_ last
      else do
        let (a, start) ← backwards b from_ known at_
        let more ← same b known at_ end_
        let length := (← sub at_ start) + more
        let plain ← slice b from_ start
        let back ← sub start a
        let at_ := start + length
        let last ← (if at_ < starts then do
            let h := hash (← four b (← sub at_ 2))
            last.set h (at_ - 2)
          else ok last)
        let rest ← quickLoop b hash end_ starts rounds at_ at_ last
        ok (putSeq plain (some (back, length)) ++ rest)
    else do ok (putSeq (← slice b from_ b.length) none)

/-- `quick`. (`NO_START` is 12, `END` 5, `BITS` 13.) -/
def quick (b : Bytes) : Out Bytes :=
  if b.length ≤ 12 then ok (putSeq b none) else quickLoop b (hashOf 13) (b.length - 5) (b.length - 12) (b.length + 1) 0 0 (filled (2 ^ 13) (2 ^ 32 - 1))

theorem four_is {b : Bytes} {at_ : Nat} (h : at_ + 4 ≤ b.length) : four b at_ = ok (le ((b.drop at_).take 4)) := by rw [four, cut_of h]; rfl

theorem le_inj {x y : Bytes} (l : x.length = y.length) (e : le x = le y) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => simp at l
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons c y =>
      have := a.toNat_lt; have := c.toNat_lt
      simp only [le] at e
      rw [UInt8.toNat.inj (show a.toNat = c.toNat by omega), ih (by simpa using l) (by omega)]

theorem four_same {b : Bytes} {p q : Nat} (hp : p + 4 ≤ b.length) (hq : q + 4 ≤ b.length) (e : le ((b.drop p).take 4) = le ((b.drop q).take 4)) : ∀ i, i < 4 → b[q + i]? = b[p + i]? := by
  intro i hi
  have := le_inj (by simp; omega) e
  have g := congrArg (·[i]?) this
  simp only [List.getElem?_take_of_lt hi, List.getElem?_drop] at g
  exact g.symm

theorem backwards_is {b : Bytes} {from_ a start : Nat} (h1 : a ≤ start) (h2 : from_ ≤ start) (h3 : start ≤ b.length) :
    ∃ a' start', backwards b from_ a start = ok (a', start') ∧ from_ ≤ start' ∧ start' ≤ start ∧ a' ≤ start' ∧ start' - a' = start - a ∧ ∀ i, i < start - start' → b[start' + i]? = b[a' + i]? := by
  induction a generalizing start with
  | zero => exact ⟨0, start, rfl, h2, Nat.le_refl _, h1, rfl, by simp⟩
  | succ a ih =>
    rw [backwards]
    split
    · next c =>
      rw [byteAt_eq (by omega : a < b.length), byteAt_eq (by omega : start - 1 < b.length)]
      simp only [ok_then]
      split
      · next e =>
        obtain ⟨a', s', e1, r1, r2, r3, r4, r5⟩ := ih (start := start - 1) (by omega) (by omega) (by omega)
        refine ⟨a', s', e1, r1, by omega, r3, by omega, fun i hi => ?_⟩
        by_cases d : i < start - 1 - s'
        · exact r5 i d
        · have i1 : s' + i = start - 1 := by omega
          have i2 : a' + i = a := by omega
          rw [i1, i2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), UInt8.toNat.inj e]
      · exact ⟨a + 1, start, rfl, h2, Nat.le_refl _, h1, rfl, by simp⟩
    · exact ⟨a + 1, start, rfl, h2, Nat.le_refl _, h1, rfl, by simp⟩

theorem slice_is {b : Bytes} {x y : Nat} (h1 : x ≤ y) (h2 : y ≤ b.length) : slice b x y = ok ((b.drop x).take (y - x)) := by rw [slice, ite_eq_left ⟨h1, h2⟩]

/-- **What `quick` puts says `b`** from the place on up to which it has put something, whatever its table says. -/
theorem quickLoop_is {b : Bytes} {hash : Nat → Nat} {end_ starts rounds at_ from_ : Nat} {last : Words} (hh : ∀ v, hash v < 2 ^ 13) (he : end_ + 5 = b.length) (hs : starts + 12 = b.length) (hl : last.len = 2 ^ 13) (h1 : from_ ≤ at_) (h2 : from_ ≤ b.length) (hr : starts < at_ + rounds) (hr1 : 1 ≤ rounds) :
    ∃ l plain, quickLoop b hash end_ starts rounds at_ from_ last = ok (block l plain) ∧ Told b from_ l plain := by
  induction rounds generalizing at_ from_ last with
  | zero => omega
  | succ rounds ih =>
    rw [quickLoop]
    split
    · next lt =>
      have hh' : ∀ v, hash v < last.len := fun v => by rw [hl]; exact hh v
      rw [four_is (by omega : at_ + 4 ≤ b.length)]
      simp only [ok_then]
      rw [Words.get, ite_eq_left (hh' _)]
      simp only [ok_then]
      obtain ⟨last1, e1, -, s1⟩ := Words.set_is (w := last) (i := hash (le ((b.drop at_).take 4))) at_ (hh' _)
      rw [e1]
      simp only [ok_then]
      generalize last.at_ (hash (le ((b.drop at_).take 4))) = known
      -- does it take the place?
      have takes : ∃ goes : Bool, (if known ≥ at_ then ok false else if at_ - known > 65535 then ok false else do ok (decide ((← four b known) = le ((b.drop at_).take 4)))) = ok goes ∧ (goes = true → known < at_ ∧ at_ - known ≤ 65535 ∧ ∀ i, i < 4 → b[at_ + i]? = b[known + i]?) := by
        split
        · exact ⟨false, rfl, nofun⟩
        · split
          · exact ⟨false, rfl, nofun⟩
          · rw [four_is (by omega : known + 4 ≤ b.length)]
            simp only [ok_then]
            exact ⟨_, rfl, fun e => ⟨by omega, by omega, four_same (by omega) (by omega) (by simpa using e)⟩⟩
      obtain ⟨goes, g1, g2⟩ := takes
      rw [g1]
      simp only [ok_then]
      cases goes with
      | false =>
        simp only [↓reduceIte]
        rw [sub_is h1]
        simp only [ok_then]
        exact ih (by rw [s1.1]; exact hl) (by omega) h2 (by omega) (by omega)
      | true =>
        obtain ⟨k1, k2, k3⟩ := g2 rfl
        simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨a, start, e2, r1, r2, r3, r4, r5⟩ := backwards_is (b := b) (from_ := from_) (a := known) (start := at_) (by omega) h1 (by omega)
        obtain ⟨n, e3, n1, n2, n3⟩ := same_is (b := b) (end_ := end_) (p := known) (q := at_) (by omega) (by omega) (by omega)
        have n4 := n3 4 (by omega) k3
        rw [e2]
        simp only [ok_then]
        rw [e3]
        simp only [ok_then]
        rw [sub_is r2]
        simp only [ok_then]
        rw [slice_is r1 (by omega), sub_is r3]
        simp only [ok_then]
        have table : ∃ last2 : Words, (if start + (at_ - start + n) < starts then do last1.set (hash (← four b (← sub (start + (at_ - start + n)) 2))) (start + (at_ - start + n) - 2) else ok last1) = ok last2 ∧ last2.len = 2 ^ 13 := by
          split
          · rw [sub_is (by omega)]
            simp only [ok_then]
            rw [four_is (by omega)]
            simp only [ok_then]
            obtain ⟨last2, e4, -, s2⟩ := Words.set_is (w := last1) (i := hash (le ((b.drop (start + (at_ - start + n) - 2)).take 4))) (start + (at_ - start + n) - 2) (by rw [s1.1]; exact hh' _)
            exact ⟨last2, e4, by rw [s2.1, s1.1]; exact hl⟩
          · exact ⟨last1, rfl, by rw [s1.1]; exact hl⟩
        obtain ⟨last2, e4, l2⟩ := table
        rw [e4]
        simp only [ok_then]
        obtain ⟨l, plain, e5, t⟩ := ih (at_ := start + (at_ - start + n)) (from_ := start + (at_ - start + n)) (last := last2) l2 (Nat.le_refl _) (by omega) (by omega) (by omega)
        rw [e5]
        have lp : ((b.drop from_).take (start - from_)).length = start - from_ := by simp; omega
        refine ⟨⟨(b.drop from_).take (start - from_), start - a, at_ - start + n⟩ :: l, plain, by simp [block, List.append_assoc], ?_⟩
        simp only [Told, lp]
        rw [show from_ + (start - from_) = start by omega]
        refine ⟨trivial, by omega, by omega, by omega, by omega, by omega, fun i hi => ?_, t⟩
        rw [show start - (start - a) = a by omega]
        by_cases d : i < at_ - start
        · exact r5 i d
        · have := n2 (i - (at_ - start)) (by omega)
          rwa [show at_ + (i - (at_ - start)) = start + i by omega, show known + (i - (at_ - start)) = a + i by omega] at this
    · rw [slice_is h2 (Nat.le_refl _)]
      refine ⟨[], (b.drop from_).take (b.length - from_), by simp [block], h2, ?_⟩
      rw [List.take_of_length_le (by simp)]

/-- **`quick` makes a block that says what it was given.** -/
theorem quick_is (b : Bytes) : ∃ l plain, quick b = ok (block l plain) ∧ Told b 0 l plain := by
  unfold quick
  split
  · exact ⟨[], b, by simp [block], Nat.zero_le _, rfl⟩
  · exact quickLoop_is (fun v => hashOf_lt (by decide)) (by omega) (by omega) rfl (Nat.le_refl _) (Nat.zero_le _) (by omega) (by omega)

/-! ## `best` -/

/-- One place of `before` more, `looks` times at most: the longest match that's found among those before the place `at_`, how far back it begins and how long it is. `found` is `(back, long)`; `u32::MAX` says that there's none. (`FARTHEST` is 65,535, `SHORTEST` 4.) -/
def lookLoop (b : Bytes) (before : Words) (at_ end_ : Nat) : (looks from_ back long : Nat) → Out (Nat × Nat)
  | 0, _, back, long => ok (back, long)
  | looks + 1, from_, back, long =>
    if from_ ≠ 2 ^ 32 - 1 ∧ long < end_ - at_ then do
      let far ← sub at_ from_
      if far > 65535 then ok (back, long) else do
      let x ← byteAt b (from_ + long)
      let y ← byteAt b (at_ + long)
      let found ← (if x = y then do
          let length ← same b from_ at_ end_
          ok (if length ≥ 4 ∧ length > long then (far, length) else (back, long))
        else ok (back, long))
      let from_ ← before.get from_
      lookLoop b before at_ end_ looks from_ found.1 found.2
    else ok (back, long)

/-- `match at.checked_sub(1).map(|p| longest[p])`: the match of the place before, one shorter. -/
def oneShorter (backs longs : Words) (at_ : Nat) : Out (Nat × Nat) :=
  if at_ = 0 then ok (0, 0) else do
  let back ← backs.get (at_ - 1)
  let long ← longs.get (at_ - 1)
  ok (if long > 4 then (back, long - 1) else (0, 0))

/-- `for at in 0..starts`: `n` places from the `at_`-th on. `longest` is two tables here, how far back and how long. -/
def findLoop (b : Bytes) (hash : Nat → Nat) (end_ : Nat) : (n at_ : Nat) → (last before backs longs : Words) → Out (Words × Words)
  | 0, _, _, _, backs, longs => ok (backs, longs)
  | n + 1, at_, last, before, backs, longs => do
    let h := hash (← four b at_)
    let from_ ← last.get h
    let before ← before.set at_ from_
    let last ← last.set h at_
    let found ← oneShorter backs longs at_
    let found ← lookLoop b before at_ end_ 512 from_ found.1 found.2
    let backs ← backs.set at_ found.1
    let longs ← longs.set at_ found.2
    findLoop b hash end_ n (at_ + 1) last before backs longs

/-- What's worked out from the end: of each place what the rest takes, how many plain bytes there are first, and how long a match is taken there. -/
structure Costs where
  cost : Words
  plain : Words
  take : Words

/-- `more`. -/
def more (n : Nat) : Nat := if n < 15 then 0 else 1 + (n - 15) / 255

/-- `try_one`, at the place `at_`. -/
def tryOne (c : Costs) (at_ n : Nat) : Out Costs := do
  let with_ := (← c.cost.get (at_ + n)) + 3 + more (n - 4)
  let now ← c.cost.get at_
  if with_ ≤ now then do ok ⟨← c.cost.set at_ with_, ← c.plain.set at_ 0, ← c.take.set at_ n⟩ else ok c

/-- `(SHORTEST..length.min(40)).rev().for_each(try_one)`: `k` more, the next one 3 + `k` long. -/
def tryShorter (at_ : Nat) : (k : Nat) → Costs → Out Costs
  | 0, c => ok c
  | k + 1, c => do
    let c ← tryOne c at_ (k + 4)
    tryShorter at_ k c

/-- `if length >= SHORTEST`. -/
def tryAll (longs : Words) (starts at_ : Nat) (c : Costs) : Out Costs :=
  if at_ ≥ starts then ok c else do
  let length ← longs.get at_
  if length ≥ 4 then do
    let c ← tryOne c at_ length
    tryShorter at_ (min length 40 - 4) c
  else ok c

/-- `for at in (0..b.len()).rev()`: the places below `at_`. -/
def costLoop (longs : Words) (starts : Nat) : (at_ : Nat) → Costs → Out Costs
  | 0, c => ok c
  | at_ + 1, c => do
    let run ← c.plain.get (at_ + 1)
    let next ← c.cost.get (at_ + 1)
    let cost ← c.cost.set at_ (next + 1 + (more (run + 1) - more run))
    let plain ← c.plain.set at_ (run + 1)
    let c ← tryAll longs starts at_ ⟨cost, plain, c.take⟩
    costLoop longs starts at_ c

/-- The last loop of `best`, and the last sequence: what's put behind what there is. Each round goes on by a place at least. -/
def putLoop (b : Bytes) (backs take : Words) : (rounds at_ from_ : Nat) → Out Bytes
  | 0, _, _ => panics
  | rounds + 1, at_, from_ =>
    if at_ < b.length then do
      let n ← take.get at_
      if n = 0 then putLoop b backs take rounds (at_ + 1) from_ else do
      let plain ← slice b from_ at_
      let back ← backs.get at_
      let rest ← putLoop b backs take rounds (at_ + n) (at_ + n)
      ok (putSeq plain (some (back, n)) ++ rest)
    else do ok (putSeq (← slice b from_ b.length) none)

/-- `best`. (`BITS` is 16.) -/
def best (b : Bytes) : Out Bytes :=
  if b.length ≤ 12 then ok (putSeq b none) else do
  let starts := b.length - 12
  let longest ← findLoop b (hashOf 16) (b.length - 5) starts 0 (filled (2 ^ 16) (2 ^ 32 - 1)) (filled starts (2 ^ 32 - 1)) (filled starts 0) (filled starts 0)
  let c ← costLoop longest.2 starts b.length ⟨filled (b.length + 1) 0, filled (b.length + 1) 0, filled b.length 0⟩
  putLoop b longest.1 c.take (b.length + 1) 0 0

/-- The bytes from the place `at_` on are, `long` of them, those that are `back` before; and there's no match where it's too short for one. -/
def Match (b : Bytes) (end_ at_ back long : Nat) : Prop := 4 ≤ long → 1 ≤ back ∧ back ≤ 65535 ∧ back ≤ at_ ∧ at_ + long ≤ end_ ∧ ∀ i, i < long → b[at_ + i]? = b[at_ - back + i]?

/-- What stands in the tables of places: none, or one before. -/
def Earlier (before : Words) (at_ : Nat) : Prop := ∀ p, p < at_ → before.at_ p = 2 ^ 32 - 1 ∨ before.at_ p < p

theorem lookLoop_is {b : Bytes} {before : Words} {at_ end_ looks from_ back long : Nat} (he : end_ ≤ b.length) (ha : at_ ≤ end_) (hb : at_ ≤ before.len) (ear : Earlier before at_) (hf : from_ = 2 ^ 32 - 1 ∨ from_ < at_) (small : long ≤ end_ - at_) (near : back ≤ 65535)
    (m : Match b end_ at_ back long) : ∃ f : Nat × Nat, lookLoop b before at_ end_ looks from_ back long = ok f ∧ f.2 ≤ end_ - at_ ∧ f.1 ≤ 65535 ∧ Match b end_ at_ f.1 f.2 := by
  induction looks generalizing from_ back long with
  | zero => exact ⟨(back, long), rfl, small, near, m⟩
  | succ looks ih =>
    rw [lookLoop]
    split
    · next c =>
      have hf : from_ < at_ := by omega
      rw [sub_is (by omega)]
      simp only [ok_then]
      split
      · exact ⟨(back, long), rfl, small, near, m⟩
      · next far =>
        rw [byteAt_eq (by omega : from_ + long < b.length), byteAt_eq (by omega : at_ + long < b.length)]
        simp only [ok_then]
        have found : ∃ f : Nat × Nat, (if b[from_ + long].toNat = b[at_ + long].toNat then do
              let length ← same b from_ at_ end_
              ok (if length ≥ 4 ∧ length > long then (at_ - from_, length) else (back, long))
            else ok (back, long)) = ok f ∧ f.2 ≤ end_ - at_ ∧ f.1 ≤ 65535 ∧ Match b end_ at_ f.1 f.2 := by
          split
          · obtain ⟨n, e, n1, n2, -⟩ := same_is (b := b) (end_ := end_) (p := from_) (q := at_) (by omega) ha he
            rw [e]
            simp only [ok_then]
            refine ⟨_, rfl, ?_⟩
            split
            · refine ⟨by simp only; omega, by simp only; omega, fun h4 => ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, fun i hi => ?_⟩⟩
              simp only
              rw [show at_ - (at_ - from_) = from_ by omega]
              exact n2 i hi
            · exact ⟨small, near, m⟩
          · exact ⟨_, rfl, small, near, m⟩
        obtain ⟨f, e, f1, f2, f3⟩ := found
        rw [e]
        simp only [ok_then]
        rw [Words.get, ite_eq_left (by omega)]
        simp only [ok_then]
        exact ih (from_ := before.at_ from_) (back := f.1) (long := f.2) (by have := ear from_ hf; omega) f1 f2 f3
    · exact ⟨(back, long), rfl, small, near, m⟩

theorem oneShorter_is {b : Bytes} {backs longs : Words} {at_ end_ : Nat} (h1 : at_ ≤ backs.len) (h2 : at_ ≤ longs.len) (ha : at_ ≤ end_) (found : ∀ p, p < at_ → longs.at_ p ≤ end_ - p ∧ backs.at_ p ≤ 65535 ∧ Match b end_ p (backs.at_ p) (longs.at_ p)) :
    ∃ f : Nat × Nat, oneShorter backs longs at_ = ok f ∧ f.2 ≤ end_ - at_ ∧ f.1 ≤ 65535 ∧ Match b end_ at_ f.1 f.2 := by
  unfold oneShorter
  split
  · exact ⟨(0, 0), rfl, Nat.zero_le _, by decide, fun h => absurd h (by decide)⟩
  · next z =>
    rw [Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
    simp only [ok_then]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨g1, g2, g3⟩ := found (at_ - 1) (by omega)
    split
    · refine ⟨by simp only; omega, g2, fun h4 => ?_⟩
      simp only at h4 ⊢
      obtain ⟨k1, k2, k3, k4, k5⟩ := g3 (by omega)
      refine ⟨k1, k2, by omega, by omega, fun i hi => ?_⟩
      have := k5 (i + 1) (by omega)
      rwa [show at_ - 1 + (i + 1) = at_ + i by omega, show at_ - 1 - backs.at_ (at_ - 1) + (i + 1) = at_ - backs.at_ (at_ - 1) + i by omega] at this
    · exact ⟨Nat.zero_le _, by simp, fun h => absurd h (by simp)⟩

/-- **Each place's longest match is one.** -/
theorem findLoop_is {b : Bytes} {hash : Nat → Nat} {end_ starts n at_ : Nat} {last before backs longs : Words} (hh : ∀ v, hash v < 2 ^ 16) (big : b.length < 2 ^ 32) (he : end_ + 5 = b.length) (hs : starts + 12 = b.length) (hn : at_ + n = starts)
    (l1 : last.len = 2 ^ 16) (l2 : before.len = starts) (l3 : backs.len = starts) (l4 : longs.len = starts) (tab : ∀ h, last.at_ h = 2 ^ 32 - 1 ∨ last.at_ h < at_) (ear : Earlier before at_)
    (found : ∀ p, p < at_ → longs.at_ p ≤ end_ - p ∧ backs.at_ p ≤ 65535 ∧ Match b end_ p (backs.at_ p) (longs.at_ p)) :
    ∃ r : Words × Words, findLoop b hash end_ n at_ last before backs longs = ok r ∧ r.1.len = starts ∧ r.2.len = starts ∧ ∀ p, p < starts → r.2.at_ p ≤ end_ - p ∧ Match b end_ p (r.1.at_ p) (r.2.at_ p) := by
  induction n generalizing at_ last before backs longs with
  | zero =>
    have : at_ = starts := by omega
    subst this
    exact ⟨(backs, longs), rfl, l3, l4, fun p hp => ⟨(found p hp).1, (found p hp).2.2⟩⟩
  | succ n ih =>
    have hh' : ∀ v, hash v < last.len := fun v => by rw [l1]; exact hh v
    rw [findLoop, four_is (by omega : at_ + 4 ≤ b.length)]
    simp only [ok_then]
    have hhl := hh' (le ((b.drop at_).take 4))
    generalize hash (le ((b.drop at_).take 4)) = h at hhl
    have hf := tab h
    rw [Words.get, ite_eq_left hhl]
    simp only [ok_then]
    obtain ⟨before1, e1, a1, s1⟩ := Words.set_is (w := before) (i := at_) (last.at_ h) (by omega)
    obtain ⟨last1, e2, a2, s2⟩ := Words.set_is (w := last) (i := h) at_ hhl
    rw [Nat.mod_eq_of_lt (by omega)] at a1 a2
    rw [e1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    obtain ⟨f, e3, f1, f2, f3⟩ := oneShorter_is (b := b) (backs := backs) (longs := longs) (at_ := at_) (end_ := end_) (by omega) (by omega) (by omega) found
    rw [e3]
    simp only [ok_then]
    obtain ⟨g, e4, g1, g2, g3⟩ := lookLoop_is (b := b) (before := before1) (at_ := at_) (end_ := end_) (looks := 512) (from_ := last.at_ h) (back := f.1) (long := f.2) (by omega) (by omega) (by rw [s1.1]; omega)
      (fun p hp => by rw [s1.2 p (.inl hp)]; exact ear p hp) hf f1 f2 f3
    rw [e4]
    simp only [ok_then]
    obtain ⟨backs1, e5, a5, s5⟩ := Words.set_is (w := backs) (i := at_) g.1 (by omega)
    obtain ⟨longs1, e6, a6, s6⟩ := Words.set_is (w := longs) (i := at_) g.2 (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at a5 a6
    rw [e5]
    simp only [ok_then]
    rw [e6]
    simp only [ok_then]
    refine ih (at_ := at_ + 1) (last := last1) (before := before1) (backs := backs1) (longs := longs1) (by omega) (by rw [s2.1]; exact l1) (by rw [s1.1]; exact l2) (by rw [s5.1]; exact l3) (by rw [s6.1]; exact l4) (fun k => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · by_cases c : k = h
      · subst c; rw [a2]; exact .inr (by omega)
      · rw [s2.2 k (by omega)]; have := tab k; omega
    · by_cases c : p = at_
      · subst c; rw [a1]; exact hf
      · rw [s1.2 p (by omega)]; exact ear p (by omega)
    · by_cases c : p = at_
      · subst c; rw [a5, a6]; exact ⟨g1, g2, g3⟩
      · rw [s5.2 p (by omega), s6.2 p (by omega)]; exact found p (by omega)

/-! ### Which matches it takes -/

/-- Whatever a place costs, it takes no match there, or some of its longest one: four bytes at least. -/
def Takes (longs take : Words) (starts n : Nat) : Prop := ∀ p, n ≤ p → p < take.len → take.at_ p = 0 ∨ p < starts ∧ 4 ≤ take.at_ p ∧ take.at_ p ≤ longs.at_ p

/-- The tables have room for all places. -/
def Costs.Fits (c : Costs) (n : Nat) : Prop := c.cost.len = n + 1 ∧ c.plain.len = n + 1 ∧ c.take.len = n

theorem tryOne_is {c : Costs} {longs : Words} {at_ n size starts : Nat} (h : c.Fits size) (ha : at_ + n ≤ size) (hs : at_ < starts) (h4 : 4 ≤ n) (hn : n ≤ longs.at_ at_) (big : size < 2 ^ 32) (t : Takes longs c.take starts at_) :
    ∃ c', tryOne c at_ n = ok c' ∧ c'.Fits size ∧ Takes longs c'.take starts at_ ∧ ∀ p, p ≠ at_ → c'.take.at_ p = c.take.at_ p := by
  obtain ⟨f1, f2, f3⟩ := h
  unfold tryOne
  rw [Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
  simp only [ok_then]
  split
  · obtain ⟨x, e1, -, s1⟩ := Words.set_is (w := c.cost) (i := at_) (c.cost.at_ (at_ + n) + 3 + more (n - 4)) (by omega)
    obtain ⟨y, e2, -, s2⟩ := Words.set_is (w := c.plain) (i := at_) 0 (by omega)
    obtain ⟨z, e3, a3, s3⟩ := Words.set_is (w := c.take) (i := at_) n (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at a3
    rw [e1, e2, e3]
    refine ⟨⟨x, y, z⟩, rfl, ⟨by simp only; rw [s1.1]; exact f1, by simp only; rw [s2.1]; exact f2, by simp only; rw [s3.1]; exact f3⟩, fun p h1 h2 => ?_, fun p hp => s3.2 p (by omega)⟩
    simp only at h2 ⊢
    by_cases d : p = at_
    · subst d; rw [a3]; exact .inr ⟨hs, h4, hn⟩
    · rw [s3.2 p (by omega)]; exact t p h1 (by rw [s3.1] at h2; exact h2)
  · exact ⟨c, rfl, ⟨f1, f2, f3⟩, t, fun _ _ => rfl⟩

theorem tryShorter_is {c : Costs} {longs : Words} {at_ k size starts : Nat} (h : c.Fits size) (ha : k = 0 ∨ at_ + (k + 3) ≤ size) (hs : at_ < starts) (hn : k = 0 ∨ k + 3 ≤ longs.at_ at_) (big : size < 2 ^ 32) (t : Takes longs c.take starts at_) :
    ∃ c', tryShorter at_ k c = ok c' ∧ c'.Fits size ∧ Takes longs c'.take starts at_ ∧ ∀ p, p ≠ at_ → c'.take.at_ p = c.take.at_ p := by
  induction k generalizing c with
  | zero => exact ⟨c, rfl, h, t, fun _ _ => rfl⟩
  | succ k ih =>
    rw [tryShorter]
    obtain ⟨c1, e1, f1, t1, o1⟩ := tryOne_is (longs := longs) (n := k + 4) h (by omega) hs (by omega) (by omega) big t
    rw [e1]
    obtain ⟨c2, e2, f2, t2, o2⟩ := ih f1 (by omega) (by omega) t1
    exact ⟨c2, e2, f2, t2, fun p hp => by rw [o2 p hp, o1 p hp]⟩

theorem costLoop_is {c : Costs} {longs : Words} {at_ size starts : Nat} (h : c.Fits size) (ha : at_ ≤ size) (hl : longs.len = starts) (hlong : ∀ p, p < starts → p + longs.at_ p ≤ size) (big : size < 2 ^ 32) (t : Takes longs c.take starts at_)
    (zero : ∀ p, p < at_ → c.take.at_ p = 0) : ∃ c', costLoop longs starts at_ c = ok c' ∧ c'.Fits size ∧ Takes longs c'.take starts 0 := by
  induction at_ generalizing c with
  | zero => exact ⟨c, rfl, h, t⟩
  | succ at_ ih =>
    obtain ⟨f1, f2, f3⟩ := h
    rw [costLoop, Words.get, ite_eq_left (by omega), Words.get, ite_eq_left (by omega)]
    simp only [ok_then]
    obtain ⟨x, e1, -, s1⟩ := Words.set_is (w := c.cost) (i := at_) (c.cost.at_ (at_ + 1) + 1 + (more (c.plain.at_ (at_ + 1) + 1) - more (c.plain.at_ (at_ + 1)))) (by omega)
    obtain ⟨y, e2, -, s2⟩ := Words.set_is (w := c.plain) (i := at_) (c.plain.at_ (at_ + 1) + 1) (by omega)
    rw [e1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    have fits : (Costs.mk x y c.take).Fits size := ⟨by simp only; rw [s1.1]; exact f1, by simp only; rw [s2.1]; exact f2, f3⟩
    have t0 : Takes longs c.take starts at_ := fun p h1 h2 => by
      by_cases d : p = at_
      · subst d; exact .inl (zero p (by omega))
      · exact t p (by omega) h2
    have all : ∃ c', tryAll longs starts at_ ⟨x, y, c.take⟩ = ok c' ∧ c'.Fits size ∧ Takes longs c'.take starts at_ ∧ ∀ p, p < at_ → c'.take.at_ p = 0 := by
      unfold tryAll
      split
      · exact ⟨_, rfl, fits, t0, fun p hp => zero p (by omega)⟩
      · next lt =>
        rw [Words.get, ite_eq_left (by omega)]
        simp only [ok_then]
        have := hlong at_ (by omega)
        split
        · next l4 =>
          obtain ⟨c1, e3, g1, g2, g3⟩ := tryOne_is (longs := longs) (c := ⟨x, y, c.take⟩) (n := longs.at_ at_) fits this (by omega) l4 (Nat.le_refl _) big t0
          rw [e3]
          simp only [ok_then]
          obtain ⟨c2, e4, k1, k2, k3⟩ := tryShorter_is (longs := longs) (k := min (longs.at_ at_) 40 - 4) g1 (by omega) (by omega) (by omega) big g2
          exact ⟨c2, e4, k1, k2, fun p hp => by rw [k3 p (by omega), g3 p (by omega)]; exact zero p (by omega)⟩
        · exact ⟨_, rfl, fits, t0, fun p hp => zero p (by omega)⟩
    obtain ⟨c1, e3, g1, g2, g3⟩ := all
    rw [e3]
    exact ih g1 (by omega) g2 g3

/-- **What `best` puts says `b`** from the place on up to which it has put something. -/
theorem putLoop_is {b : Bytes} {backs longs take : Words} {end_ starts rounds at_ from_ : Nat} (he : end_ ≤ b.length) (l1 : backs.len = starts) (l2 : take.len = b.length) (t : Takes longs take starts 0)
    (found : ∀ p, p < starts → Match b end_ p (backs.at_ p) (longs.at_ p)) (h1 : from_ ≤ at_) (h2 : from_ ≤ b.length) (hr : b.length < at_ + rounds) (hr1 : 1 ≤ rounds) : ∃ l plain, putLoop b backs take rounds at_ from_ = ok (block l plain) ∧ Told b from_ l plain := by
  induction rounds generalizing at_ from_ with
  | zero => omega
  | succ rounds ih =>
    rw [putLoop]
    split
    · next lt =>
      rw [Words.get, ite_eq_left (by omega)]
      simp only [ok_then]
      split
      · exact ih (by omega) h2 (by omega) (by omega)
      · next ne =>
        obtain ⟨p1, p2, p3⟩ := (t at_ (Nat.zero_le _) (by omega)).resolve_left ne
        obtain ⟨m1, m2, m3, m4, m5⟩ := found at_ p1 (by omega)
        rw [slice_is h1 (by omega)]
        simp only [ok_then]
        rw [Words.get, ite_eq_left (by omega)]
        simp only [ok_then]
        obtain ⟨l, plain, e, told⟩ := ih (at_ := at_ + take.at_ at_) (from_ := at_ + take.at_ at_) (Nat.le_refl _) (by omega) (by omega) (by omega)
        rw [e]
        have lp : ((b.drop from_).take (at_ - from_)).length = at_ - from_ := by simp; omega
        refine ⟨⟨(b.drop from_).take (at_ - from_), backs.at_ at_, take.at_ at_⟩ :: l, plain, by simp [block, List.append_assoc], ?_⟩
        simp only [Told, lp]
        rw [show from_ + (at_ - from_) = at_ by omega]
        exact ⟨trivial, m1, m2, m3, p2, by omega, fun i hi => m5 i (by omega), told⟩
    · rw [slice_is h2 (Nat.le_refl _)]
      refine ⟨[], (b.drop from_).take (b.length - from_), by simp [block], h2, ?_⟩
      rw [List.take_of_length_le (by simp)]

/-- **`best` makes a block that says what it was given.** -/
theorem best_is {b : Bytes} (big : b.length < 2 ^ 32) : ∃ l plain, best b = ok (block l plain) ∧ Told b 0 l plain := by
  unfold best
  split
  · exact ⟨[], b, by simp [block], Nat.zero_le _, rfl⟩
  · next c =>
    simp only
    obtain ⟨r, e, r1, r2, r3⟩ := findLoop_is (b := b) (hash := hashOf 16) (end_ := b.length - 5) (starts := b.length - 12) (n := b.length - 12) (at_ := 0) (last := filled (2 ^ 16) (2 ^ 32 - 1)) (before := filled (b.length - 12) (2 ^ 32 - 1))
      (backs := filled (b.length - 12) 0) (longs := filled (b.length - 12) 0) (fun v => hashOf_lt (by decide)) big (by omega) (by omega) (by omega) rfl rfl rfl rfl (fun _ => .inl rfl) (fun p hp => by omega) (fun p hp => by omega)
    rw [e]
    simp only [ok_then]
    obtain ⟨c', e2, f, t⟩ := costLoop_is (c := ⟨filled (b.length + 1) 0, filled (b.length + 1) 0, filled b.length 0⟩) (longs := r.2) (at_ := b.length) (size := b.length) (starts := b.length - 12) ⟨rfl, rfl, rfl⟩ (Nat.le_refl _) r2
      (fun p hp => by have := (r3 p hp).1; omega) big (fun p h1 h2 => by simp only [filled] at h2; omega) (fun _ _ => rfl)
    rw [e2]
    simp only [ok_then]
    exact putLoop_is (longs := r.2) (end_ := b.length - 5) (starts := b.length - 12) (by omega) r1 f.2.2 t (fun p hp => (r3 p hp).2) (Nat.le_refl _) (Nat.zero_le _) (by omega) (by omega)

/-! ## The two together -/

/-- **What either of the two has packed comes back,** in the room that `margin` says, whatever else is in it. -/
theorem packed_comes_back {b p junk : Bytes} (big : b.length < 2 ^ 32) (h : best b = ok p ∨ quick b = ok p) (room : junk.length + p.length = b.length + margin p.length) :
    ∃ r, unpacked (junk ++ p) p.length b.length = ok r ∧ r.length = (junk ++ p).length ∧ r.take b.length = b := by
  rcases h with h | h
  · obtain ⟨l, plain, e, t⟩ := best_is big
    rw [h] at e; cases e
    exact unpacked_is t room
  · obtain ⟨l, plain, e, t⟩ := quick_is b
    rw [h] at e; cases e
    exact unpacked_is t room

/-- **No byte that's packed stands for more than 255:** so a reader may refuse a piece that says more (`MOST_FROM_ONE`). -/
theorem block_long {b : Bytes} {from_ : Nat} {l : List Seq} {last : Bytes} (h : Told b from_ l last) : b.length - from_ ≤ 255 * (block l last).length := by
  induction l generalizing from_ with
  | nil =>
    obtain ⟨h1, h2⟩ := h
    have ll : last.length = b.length - from_ := by rw [h2]; simp
    simp only [block, List.map_nil, List.flatten_nil, List.nil_append, length_putSeq]
    omega
  | cons s l ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have := ih h8
    have e : (block (s :: l) last).length = (putSeq s.plain (some (s.back, s.n))).length + (block l last).length := by simp [block]
    have c := length_putSeq s.plain (some (s.back, s.n))
    simp only [ext_is] at c
    rw [e]
    generalize (putSeq s.plain (some (s.back, s.n))).length = x at *
    generalize (block l last).length = y at *
    split at c <;> split at c <;> omega

theorem packed_is_long_enough {b p : Bytes} (big : b.length < 2 ^ 32) (h : best b = ok p ∨ quick b = ok p) : b.length / 255 ≤ p.length := by
  have key : ∀ l plain, Told b 0 l plain → b.length / 255 ≤ (block l plain).length := fun l plain t => by have := block_long t; omega
  rcases h with h | h
  · obtain ⟨l, plain, e, t⟩ := best_is big
    rw [h] at e; cases e
    exact key l plain t
  · obtain ⟨l, plain, e, t⟩ := quick_is b
    rw [h] at e; cases e
    exact key l plain t

end RowsOfAFile
