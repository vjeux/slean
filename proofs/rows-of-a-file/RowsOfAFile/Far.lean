import RowsOfAFile.Numbers

/-!
# The far numbers of a piece

`Far` of `write.rs`; `Read::{bytes, far32, far64}` of `rows.rs`; `far::width` of `layout.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## As they're written -/

/-- `Vec::dedup`: of the same ones that follow each other only one stays. -/
def dedup : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedup (b :: l) else a :: dedup (b :: l)

/-- `Far::done`: in order, each once. -/
def done (l : List Nat) : List Nat := dedup (l.mergeSort (· ≤ ·))

/-- In order, and none twice. -/
def Rising (l : List Nat) : Prop := l.Pairwise (· < ·)

theorem mem_dedup (l : List Nat) (x : Nat) : x ∈ dedup l ↔ x ∈ l := by
  induction l using dedup.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a l ih =>
    rw [dedup, ite_eq_left rfl, ih]; simp
  | case4 a b l h ih =>
    rw [dedup, ite_eq_right h, List.mem_cons, ih]; simp

theorem rising_dedup {l : List Nat} (h : l.Pairwise (· ≤ ·)) : Rising (dedup l) := by
  induction l using dedup.induct with
  | case1 => exact .nil
  | case2 a => exact List.pairwise_singleton _ _
  | case3 a l ih => rw [dedup, ite_eq_left rfl]; exact ih h.of_cons
  | case4 a b l n ih =>
    rw [dedup, ite_eq_right n]
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h.of_cons⟩
    rw [mem_dedup] at hx
    have h1 := List.rel_of_pairwise_cons h (List.mem_cons_self (a := b) (l := l))
    rcases List.mem_cons.mp hx with e | m
    · omega
    · have := List.rel_of_pairwise_cons h.of_cons m; omega

theorem length_dedup (l : List Nat) : (dedup l).length ≤ l.length := by
  induction l using dedup.induct with
  | case1 => simp [dedup]
  | case2 a => simp [dedup]
  | case3 a l ih => rw [dedup, ite_eq_left rfl]; simp only [List.length_cons] at *; omega
  | case4 a b l n ih => rw [dedup, ite_eq_right n]; simp only [List.length_cons] at *; omega

theorem rising_done (l : List Nat) : Rising (done l) := by
  refine rising_dedup ?_
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
  simpa using this

theorem mem_done (l : List Nat) (x : Nat) : x ∈ done l ↔ x ∈ l := by simp [done, mem_dedup]
theorem length_done (l : List Nat) : (done l).length ≤ l.length := by
  have := length_dedup (l.mergeSort (· ≤ ·))
  simpa [done] using this

/-- `Far::place`: where the number is among them. (`binary_search`, which finds it if it's there, as they're in order; else it says so and panics.) -/
def place (far : List Nat) (v : Nat) : Nat := far.idxOf v

theorem place_is {far : List Nat} {v : Nat} (h : v ∈ far) : place far v < far.length ∧ far[place far v]? = some v := by
  have l : place far v < far.length := List.idxOf_lt_length_iff.mpr h
  exact ⟨l, by rw [List.getElem?_eq_getElem l]; simp [place]⟩

/-- `far::width`. -/
def width (count : Nat) : Nat := 1 + (if count > 2 ^ 8 then 1 else 0) + (if count > 2 ^ 16 then 1 else 0)

theorem width_is (n : Nat) : 1 ≤ width n ∧ width n ≤ 3 ∧ (n ≤ 2 ^ 24 → n ≤ 256 ^ width n) := by
  unfold width
  split <;> split <;> refine ⟨by omega, by omega, fun h => ?_⟩ <;> simp only [Nat.reduceAdd, Nat.reducePow] at * <;> omega

/-- `far::SHORT`, `far::LONG`. -/
def SHORT : List Nat := [1, 2, 3, 4]
def LONG : List Nat := [1, 2, 4, 8]

/-- Which of the four lengths a number gets: the first one that has room for it. -/
def how (lengths : List Nat) (more : Nat) : Nat := lengths.findIdx fun n => n = 8 || more >>> (8 * n) = 0

/-- How much each is above the one before it, less one, and the first one itself. -/
def steps : Option Nat → List Nat → List Nat
  | _, [] => []
  | none, v :: l => v :: steps (some v) l
  | some last, v :: l => (v - last - 1) :: steps (some v) l

/-- The bytes that say how long each is, two bits each, four of them in a byte: `b[at + i / 4] |= how << (2 * (i % 4))`. -/
def says : List Nat → Bytes
  | [] => []
  | [a] => [UInt8.ofNat a]
  | [a, b] => [UInt8.ofNat (a ||| b <<< 2)]
  | [a, b, c] => [UInt8.ofNat (a ||| b <<< 2 ||| c <<< 4)]
  | a :: b :: c :: d :: l => UInt8.ofNat (a ||| b <<< 2 ||| c <<< 4 ||| d <<< 6) :: says l

/-- A number in as many bytes as it gets. -/
def one (lengths : List Nat) (more : Nat) : Bytes := bytes (lengths.getD (how lengths more) 0) more

/-- `Far::put_all`. -/
def putAll (lengths : List Nat) (far : List Nat) : Bytes :=
  let more := steps none far
  says (more.map (how lengths)) ++ (more.map (one lengths)).flatten

/-- `Far::put`. -/
def putFar (far : List Nat) (lengths : List Nat) : Bytes := putNumber far.length ++ putAll lengths far

/-! ## As they're read -/

/-- How many bytes there are behind a piece's own. -/
def SPARE : Nat := 16

/-- `Read::bytes`: the next `n` bytes, which are the piece's own. -/
def own (b : Bytes) (p n : Nat) : Out Bytes := if p + n + SPARE ≤ b.length then ok ((b.drop p).take n) else no

/-- The numbers of one group in `Read::far32`: `k` of them, the first one its `i`-th, which begins `from_` bytes behind the group; `its` are the 16 bytes from there on. What's written, and `from_`, `last` and `all` at the end. -/
def group32 (its : Bytes) (says : Nat) : (k i from_ last all : Nat) → Out (List Nat × Nat × Nat × Nat)
  | 0, _, from_, last, all => ok ([], from_, last, all)
  | k + 1, i, from_, last, all => do
    let how := says >>> (2 * i) &&& 3
    let more ← le <$> cut its from_ 4
    let more := more &&& (2 ^ 32 - 1) >>> (24 - 8 * how)
    let last := (last + more + 1) % 2 ^ 64
    let (words, from_, end_, all) ← group32 its says k (i + 1) (from_ + how + 1) last (all ||| last)
    ok (last % 2 ^ 32 :: words, from_, end_, all)

/-- The groups in `Read::far32`, `n` numbers in all, the first group at `p`. -/
def groups32 (b : Bytes) : (n : Nat) → (says : Bytes) → (p last all : Nat) → Out (List Nat × Nat × Nat)
  | _, [], p, _, all => ok ([], p, all)
  | n, s :: says, p, last, all => do
    let its ← get b p 16
    let (words, from_, last, all) ← group32 its s.toNat (min n 4) 0 0 last all
    let (more, p, all) ← groups32 b (n - 4) says (p + from_) last all
    ok (words ++ more, p, all)

/-- `Read::far32`: the numbers, and where they end. -/
def far32 (b : Bytes) (p n : Nat) : Out (List Nat × Nat) := do
  let says ← own b p ((n + 3) / 4)
  let (words, p, all) ← groups32 b n says (p + (n + 3) / 4) (2 ^ 64 - 1) 0
  if all >>> 32 = 0 then ok (words, p) else no

/-- `Read::far64`, from the `i`-th number on, `n` of them. -/
def far64From (b says : Bytes) : (n i p last : Nat) → Out (List Nat × Nat)
  | 0, _, p, _ => ok ([], p)
  | n + 1, i, p, last => do
    let s ← match says[i / 4]? with | some s => ok s.toNat | none => panics
    let long := LONG.getD (s >>> (2 * (i % 4)) &&& 3) 0
    let more ← le <$> get b p 8
    let more := more &&& (2 ^ 64 - 1) >>> (64 - 8 * long)
    let next := (last + more + 1) % 2 ^ 64
    if i > 0 ∧ next ≤ last then no else
    let (words, p) ← far64From b says n (i + 1) (p + long) next
    ok (next :: words, p)

/-- `Read::far64`. -/
def far64 (b : Bytes) (p n : Nat) : Out (List Nat × Nat) := do
  let says ← own b p ((n + 3) / 4)
  far64From b says n 0 (p + (n + 3) / 4) (2 ^ 64 - 1)

/-! ## What was written is what's read -/

theorem Stands.own {b : Bytes} {p : Nat} {x : Bytes} (h : Stands b p x) (l : p + x.length + SPARE ≤ b.length) : own b p x.length = ok x := by
  rw [RowsOfAFile.own, ite_eq_left l, h.drop]

theorem own_calm (b : Bytes) (p n : Nat) : Calm (own b p n) := by unfold own; split <;> nofun
theorem own_ok {b x : Bytes} {p n : Nat} (h : own b p n = ok x) : p + n + 16 ≤ b.length ∧ x = (b.drop p).take n ∧ x.length = n := by
  unfold own SPARE at h; split at h
  · next l => cases h; exact ⟨l, rfl, by simp; omega⟩
  · cases h

/-- The numbers that come of the steps. -/
def sums : Nat → List Nat → List Nat
  | _, [] => []
  | last, m :: ms => (last + m + 1) % 2 ^ 64 :: sums ((last + m + 1) % 2 ^ 64) ms

/-- The last one of these. -/
def final (last : Nat) (ms : List Nat) : Nat := ms.foldl (fun last m => (last + m + 1) % 2 ^ 64) last

theorem sums_steps_some {last : Nat} {l : List Nat} (h : Rising (last :: l)) (b : ∀ x ∈ last :: l, x < 2 ^ 64) : sums last (steps (some last) l) = l := by
  induction l generalizing last with
  | nil => rfl
  | cons v l ih =>
    have h1 : last < v := List.rel_of_pairwise_cons h List.mem_cons_self
    have h2 := b v (by simp)
    simp only [steps, sums]
    rw [show (last + (v - last - 1) + 1) % 2 ^ 64 = v by omega, ih h.of_cons fun x hx => b x (by simp [hx])]

/-- **The steps give the numbers back.** -/
theorem sums_steps {l : List Nat} (h : Rising l) (b : ∀ x ∈ l, x < 2 ^ 64) : sums (2 ^ 64 - 1) (steps none l) = l := by
  cases l with
  | nil => rfl
  | cons v l =>
    have h2 := b v (by simp)
    simp only [steps, sums]
    rw [show (2 ^ 64 - 1 + v + 1) % 2 ^ 64 = v by omega, sums_steps_some h b]

theorem length_steps (o : Option Nat) (l : List Nat) : (steps o l).length = l.length := by
  induction l generalizing o with
  | nil => cases o <;> rfl
  | cons v l ih => cases o <;> simp [steps, ih]

theorem steps_lt {n : Nat} {o : Option Nat} {l : List Nat} (b : ∀ x ∈ l, x < n) : ∀ x ∈ steps o l, x < n := by
  induction l generalizing o with
  | nil => cases o <;> simp [steps]
  | cons v l ih =>
    have h1 := b v (by simp)
    have h2 := fun o => ih (o := o) fun x hx => b x (by simp [hx])
    intro x hx
    cases o with
    | none => rcases List.mem_cons.mp hx with rfl | m; exact h1; exact h2 _ x m
    | some last => rcases List.mem_cons.mp hx with rfl | m; omega; exact h2 _ x m

theorem how_short_is (m : Nat) : how SHORT m = if m < 2 ^ 8 then 0 else if m < 2 ^ 16 then 1 else if m < 2 ^ 24 then 2 else if m < 2 ^ 32 then 3 else 4 := by
  have h1 : (m / 256 = 0) = (m < 256) := by rw [Nat.div_eq_zero_iff]; simp
  have h2 : (m / 65536 = 0) = (m < 65536) := by rw [Nat.div_eq_zero_iff]; simp
  have h3 : (m / 16777216 = 0) = (m < 16777216) := by rw [Nat.div_eq_zero_iff]; simp
  have h4 : (m / 4294967296 = 0) = (m < 4294967296) := by rw [Nat.div_eq_zero_iff]; simp
  simp only [how, SHORT, List.findIdx_cons, List.findIdx_nil, Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow, h1, h2, h3, h4, Nat.reduceEqDiff]
  simp only [cond_eq_ite, decide_eq_true_eq, decide_false, Bool.false_or]
  by_cases a1 : m < 256 <;> by_cases a2 : m < 65536 <;> by_cases a3 : m < 16777216 <;> by_cases a4 : m < 4294967296 <;> simp [a1, a2, a3, a4] <;> omega

theorem how_long_is (m : Nat) : how LONG m = if m < 2 ^ 8 then 0 else if m < 2 ^ 16 then 1 else if m < 2 ^ 32 then 2 else 3 := by
  have h1 : (m / 256 = 0) = (m < 256) := by rw [Nat.div_eq_zero_iff]; simp
  have h2 : (m / 65536 = 0) = (m < 65536) := by rw [Nat.div_eq_zero_iff]; simp
  have h4 : (m / 4294967296 = 0) = (m < 4294967296) := by rw [Nat.div_eq_zero_iff]; simp
  simp only [how, LONG, List.findIdx_cons, Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow, h1, h2, h4, Nat.reduceEqDiff]
  simp only [cond_eq_ite, decide_eq_true_eq, decide_false, Bool.false_or]
  by_cases a1 : m < 256 <;> by_cases a2 : m < 65536 <;> by_cases a4 : m < 4294967296 <;> simp [a1, a2, a4] <;> omega

theorem how_short {m : Nat} (h : m < 2 ^ 32) : how SHORT m < 4 ∧ SHORT.getD (how SHORT m) 0 = how SHORT m + 1 ∧ m < 256 ^ (how SHORT m + 1) := by
  rw [how_short_is]
  iterate 3 (split; exact ⟨by decide, by decide, by simp; omega⟩)
  exact ⟨by decide, by decide, by simp; omega⟩

theorem how_long {m : Nat} (h : m < 2 ^ 64) : how LONG m < 4 ∧ 1 ≤ LONG.getD (how LONG m) 0 ∧ LONG.getD (how LONG m) 0 ≤ 8 ∧ m < 256 ^ LONG.getD (how LONG m) 0 := by
  rw [how_long_is]
  repeat (split; exact ⟨by decide, by decide, by decide, by simp [LONG]; omega⟩)
  exact ⟨by decide, by decide, by decide, by simp [LONG]; omega⟩

theorem mask32 {h : Nat} (l : h < 4) : (2 ^ 32 - 1) >>> (24 - 8 * h) = 2 ^ (8 * (h + 1)) - 1 := by
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem mask64 {n : Nat} (l : n ≤ 8) : (2 ^ 64 - 1) >>> (64 - 8 * n) = 2 ^ (8 * n) - 1 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Of the bytes that are read the first ones are those that were written. -/
theorem low_bytes {b x : Bytes} {p n : Nat} (h : Stands b p x) (l : x.length ≤ n) : le ((b.drop p).take n) &&& (2 ^ (8 * x.length) - 1) = le x := by
  rw [and_low, Nat.pow_mul, show (2 ^ 8) ^ x.length = 256 ^ x.length from rfl, ← le_take, List.take_take, Nat.min_eq_left l, h.drop]

/-- The bits that say how long a group's numbers are, from the `i`-th one on. -/
def Says (s : Nat) (i : Nat) (hows : List Nat) : Prop := ∀ j, j < hows.length → s >>> (2 * (i + j)) &&& 3 = hows.getD j 0

theorem Says.head {s i h : Nat} {hows : List Nat} (g : Says s i (h :: hows)) : s >>> (2 * i) &&& 3 = h ∧ Says s (i + 1) hows := by
  refine ⟨by simpa using g 0 (by simp), fun j hj => ?_⟩
  have := g (j + 1) (by simpa using hj)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem says_four {a b c d : Nat} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) : Says (UInt8.ofNat (a ||| b <<< 2 ||| c <<< 4 ||| d <<< 6)).toNat 0 [a, b, c, d] := by
  have key : ∀ a b c d : Fin 4, ∀ j : Fin 4, (UInt8.ofNat (a.val ||| b.val <<< 2 ||| c.val <<< 4 ||| d.val <<< 6)).toNat >>> (2 * (0 + j.val)) &&& 3 = [a.val, b.val, c.val, d.val].getD j.val 0 := by decide
  intro j hj
  exact key ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨j, by simpa using hj⟩

theorem says_first {a b c d k : Nat} {hows : List Nat} (h : Says (UInt8.ofNat (a ||| b <<< 2 ||| c <<< 4 ||| d <<< 6)).toNat 0 [a, b, c, d]) (e : hows = [a, b, c, d].take k) :
    Says (UInt8.ofNat (a ||| b <<< 2 ||| c <<< 4 ||| d <<< 6)).toNat 0 hows := by
  subst e
  intro j hj
  have l : j < k ∧ j < 4 := by simp only [List.length_take, List.length_cons, List.length_nil] at hj; omega
  rw [h j (by simpa using l.2)]
  simp [l.1]

/-- The first four's byte, whether there are four or not; and those behind them. -/
theorem says_cons {x : Nat} {l : List Nat} (h : ∀ y ∈ x :: l, y < 4) : ∃ s, says (x :: l) = s :: says (l.drop 3) ∧ Says s.toNat 0 ((x :: l).take 4) := by
  match l with
  | [] =>
    have := says_four (a := x) (b := 0) (c := 0) (d := 0) (h x (by simp)) (by decide) (by decide) (by decide)
    refine ⟨_, rfl, ?_⟩
    have g := says_first (k := 1) (hows := [x]) this rfl
    simpa using g
  | [b] =>
    have := says_four (a := x) (b := b) (c := 0) (d := 0) (h x (by simp)) (h b (by simp)) (by decide) (by decide)
    refine ⟨_, rfl, ?_⟩
    have g := says_first (k := 2) (hows := [x, b]) this rfl
    simpa using g
  | [b, c] =>
    have := says_four (a := x) (b := b) (c := c) (d := 0) (h x (by simp)) (h b (by simp)) (h c (by simp)) (by decide)
    refine ⟨_, rfl, ?_⟩
    have g := says_first (k := 3) (hows := [x, b, c]) this rfl
    simpa using g
  | b :: c :: d :: l =>
    exact ⟨_, rfl, says_four (h x (by simp)) (h b (by simp)) (h c (by simp)) (h d (by simp))⟩

theorem length_says (l : List Nat) : (says l).length = (l.length + 3) / 4 := by
  induction l using says.induct with
  | case1 => rfl
  | case2 => simp [says]
  | case3 => simp [says]
  | case4 => simp [says]
  | case5 a b c d l ih => simp only [says, List.length_cons, ih]; omega

/-- All of them or-ed. -/
def orAll (all : Nat) (l : List Nat) : Nat := l.foldl (· ||| ·) all

theorem orAll_lt {all n : Nat} {l : List Nat} : orAll all l < 2 ^ n ↔ all < 2 ^ n ∧ ∀ x ∈ l, x < 2 ^ n := by
  induction l generalizing all with
  | nil => simp [orAll]
  | cons a l ih =>
    simp only [orAll, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [show List.foldl (· ||| ·) (all ||| a) l = orAll (all ||| a) l from rfl, ih]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h1, Nat.lt_of_le_of_lt Nat.right_le_or h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.or_lt_two_pow h1 h2, h3⟩

theorem length_one (lengths : List Nat) (m : Nat) : (one lengths m).length = lengths.getD (how lengths m) 0 := by simp [one]

/-- What a group of numbers comes to: their bytes stand from `from_` on among the 16. -/
theorem group32_is {its : Bytes} {s i from_ last all : Nat} {ms : List Nat} (l16 : its.length = 16) (h : ∀ m ∈ ms, m < 2 ^ 32) (st : Stands its from_ (ms.map (one SHORT)).flatten)
    (sy : Says s i (ms.map (how SHORT))) (hi : from_ ≤ 4 * i) (n : i + ms.length ≤ 4) :
    group32 its s ms.length i from_ last all = ok ((sums last ms).map (· % 2 ^ 32), from_ + (ms.map (one SHORT)).flatten.length, final last ms, orAll all (sums last ms)) := by
  induction ms generalizing i from_ last all with
  | nil => simp [group32, sums, orAll, final]
  | cons m ms ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨f4, len, big⟩ := how_short h1
    simp only [List.map_cons, List.flatten_cons, List.length_cons] at st sy n ⊢
    obtain ⟨sy1, sy2⟩ := sy.head
    obtain ⟨st1, st2⟩ := st.split
    have lo : (one SHORT m).length = how SHORT m + 1 := by rw [length_one, len]
    simp only [group32]
    rw [cut_of (by omega)]
    simp only [map_ok, ok_then, sy1]
    have e : le ((its.drop from_).take 4) &&& (2 ^ 32 - 1) >>> (24 - 8 * how SHORT m) = m := by
      rw [mask32 f4, ← lo, low_bytes st1 (by omega), one, len, le_bytes_of_lt big]
    rw [e]
    rw [ih h2 (by rw [lo] at st2; rwa [← Nat.add_assoc] at st2) sy2 (by omega) (by omega)]
    simp only [ok_then, sums, List.map_cons, List.length_append, lo, orAll, List.foldl_cons, final]
    congr 3
    omega

theorem sums_append (last : Nat) (a b : List Nat) : sums last (a ++ b) = sums last a ++ sums (final last a) b := by
  induction a generalizing last with
  | nil => simp [sums, final]
  | cons m a ih => simp only [List.cons_append, sums, ih, final, List.foldl_cons]

/-- **What `Far::put_all` wrote is what `far32` reads,** group by group. -/
theorem groups32_is {b : Bytes} {ms : List Nat} {p last all : Nat} (h : ∀ m ∈ ms, m < 2 ^ 32) (st : Stands b p (ms.map (one SHORT)).flatten) (l : p + (ms.map (one SHORT)).flatten.length + 16 ≤ b.length) :
    groups32 b ms.length (says (ms.map (how SHORT))) p last all = ok ((sums last ms).map (· % 2 ^ 32), p + (ms.map (one SHORT)).flatten.length, orAll all (sums last ms)) := by
  induction hn : ms.length using Nat.strongRecOn generalizing ms p last all with
  | _ n ih =>
    subst hn
    cases ms with
    | nil => simp [groups32, says, sums, orAll]
    | cons m ms =>
      have lt : ∀ y ∈ (m :: ms).map (how SHORT), y < 4 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (how_short (h x hx)).1
      simp only [List.map_cons] at lt
      obtain ⟨s, e, sy⟩ := says_cons lt
      -- (the first four, and those behind them)
      have cut4 : m :: ms = (m :: ms).take 4 ++ ms.drop 3 := by rw [show ms.drop 3 = (m :: ms).drop 4 from rfl, List.take_append_drop]
      have min4 : min (m :: ms).length 4 = ((m :: ms).take 4).length := by rw [List.length_take, Nat.min_comm]
      rw [List.map_cons, e, ← List.map_drop, groups32, min4]
      have st' := st; have l' := l
      rw [cut4, List.map_append, List.flatten_append] at st' l'
      rw [List.length_append] at l'
      obtain ⟨st1, st2⟩ := st'.split
      have l4 : (((m :: ms).take 4).map (one SHORT)).flatten.length ≤ 16 := by
        have : ∀ x : List Nat, (∀ m ∈ x, m < 2 ^ 32) → (x.map (one SHORT)).flatten.length ≤ 4 * x.length := by
          intro x hx
          induction x with
          | nil => simp
          | cons a x ihx =>
            obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hx
            have := (how_short h1).1; have := (how_short h1).2.1; have := ihx h2; have := length_one SHORT a
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega
        have := this ((m :: ms).take 4) fun x hx => h x (List.mem_of_mem_take hx)
        simp only [List.length_take] at this; omega
      have w : Stands ((b.drop p).take 16) 0 (((m :: ms).take 4).map (one SHORT)).flatten := by
        refine ⟨[], ((b.drop p).take 16).drop (((m :: ms).take 4).map (one SHORT)).flatten.length, ?_, rfl⟩
        have := st1.drop
        rw [List.nil_append]
        conv => lhs; rw [← List.take_append_drop (((m :: ms).take 4).map (one SHORT)).flatten.length ((b.drop p).take 16)]
        rw [List.take_take, Nat.min_eq_left l4, this]
      rw [get_of (by omega)]
      simp only [ok_then]
      rw [group32_is (by simp; omega) (fun x hx => h x (List.mem_of_mem_take hx)) w (by rw [← List.map_cons, ← List.map_take] at sy; exact sy) (Nat.zero_le _) (by simp; omega)]
      simp only [ok_then, Nat.zero_add]
      rw [show (m :: ms).length - 4 = (ms.drop 3).length by simp]
      rw [ih (ms.drop 3).length (by simp; omega) (fun x hx => h x (by simp [List.mem_of_mem_drop hx])) st2 (by omega) rfl]
      simp only [ok_then]
      conv => rhs; rw [cut4, sums_append, List.map_append, List.map_append, List.flatten_append, List.length_append]
      simp only [orAll, List.foldl_append, Nat.add_assoc]

/-- **`far32` gives the numbers that `Far` has,** and goes on behind them. -/
theorem far32_is {b : Bytes} {far : List Nat} {p : Nat} (r : Rising far) (h : ∀ x ∈ far, x < 2 ^ 32) (st : Stands b p (putAll SHORT far)) (l : p + (putAll SHORT far).length + SPARE ≤ b.length) :
    far32 b p far.length = ok (far, p + (putAll SHORT far).length) := by
  unfold putAll at st l ⊢
  simp only [List.length_append] at st l ⊢
  have hm := steps_lt (o := none) h
  have ls : (says ((steps none far).map (how SHORT))).length = (far.length + 3) / 4 := by rw [length_says, List.length_map, length_steps]
  obtain ⟨st1, st2⟩ := st.split
  rw [far32, ← ls, st1.own (by omega)]
  simp only [ok_then]
  have := groups32_is (last := 2 ^ 64 - 1) (all := 0) hm st2 (by unfold SPARE at l; omega)
  rw [length_steps] at this
  rw [this]
  simp only [ok_then]
  have h64 : ∀ x ∈ far, x < 2 ^ 64 := fun x hx => Nat.lt_trans (h x hx) (by decide)
  rw [sums_steps r h64]
  have z : orAll 0 far >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (orAll_lt.mpr ⟨by decide, h⟩)
  rw [ite_eq_left z, Nat.add_assoc]
  congr 2
  have : far.map (· % 2 ^ 32) = far.map id := List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)
  simpa using this

/-- What the byte before says of the `j`-th number of a list. -/
theorem says_at {l : List Nat} {j : Nat} (h : ∀ y ∈ l, y < 4) (hj : j < l.length) : ∃ s, (says l)[j / 4]? = some s ∧ s.toNat >>> (2 * (j % 4)) &&& 3 = l.getD j 0 := by
  induction hn : l.length using Nat.strongRecOn generalizing l j with
  | _ n ih =>
    subst hn
    cases l with
    | nil => simp at hj
    | cons x l =>
      obtain ⟨s, e, sy⟩ := says_cons h
      by_cases h4 : j < 4
      · refine ⟨s, by rw [e, Nat.div_eq_of_lt h4]; rfl, ?_⟩
        have := sy j (by simp only [List.length_take]; omega)
        rw [Nat.zero_add] at this
        rw [Nat.mod_eq_of_lt h4, this]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h4]
      · have dl : (l.drop 3).length = l.length - 3 := by simp
        simp only [List.length_cons] at hj
        obtain ⟨s', h1, h2⟩ := ih (l.drop 3).length (by simp; omega) (l := l.drop 3) (j := j - 4) (fun y hy => h y (by simp [List.mem_of_mem_drop hy])) (by omega) rfl
        refine ⟨s', ?_, ?_⟩
        · rw [e, show j / 4 = (j - 4) / 4 + 1 by omega, List.getElem?_cons_succ, h1]
        · rw [show j % 4 = (j - 4) % 4 by omega, h2]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [show 3 + (j - 4) = j - 1 by omega, show j = (j - 1) + 1 by omega, List.getElem?_cons_succ, Nat.add_sub_cancel]

theorem far64From_is {b : Bytes} {ms all : List Nat} {i p last : Nat} (h : ∀ m ∈ all, m < 2 ^ 64) (e : ms = all.drop i) (st : Stands b p (ms.map (one LONG)).flatten)
    (l : p + (ms.map (one LONG)).flatten.length + 8 ≤ b.length) (up : ∀ k, k < ms.length → i + k > 0 → final last (ms.take k) < final last (ms.take (k + 1))) :
    far64From b (says (all.map (how LONG))) ms.length i p last = ok (sums last ms, p + (ms.map (one LONG)).flatten.length) := by
  induction ms generalizing i p last with
  | nil => simp [far64From, sums]
  | cons m ms ih =>
    have hi : i < all.length := by
      have := congrArg List.length e
      simp only [List.length_cons, List.length_drop] at this; omega
    have hm : all[i]? = some m := by
      have := congrArg (·[0]?) e
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
      exact this.symm
    have h1 := h m (List.mem_of_getElem? hm)
    obtain ⟨f4, one1, le8, big⟩ := how_long h1
    have lt : ∀ y ∈ all.map (how LONG), y < 4 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (how_long (h x hx)).1
    obtain ⟨s, h2, h3⟩ := says_at lt (by simpa using hi)
    have h4 : (all.map (how LONG)).getD i 0 = how LONG m := by simp [hm]
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at st l ⊢
    obtain ⟨st1, st2⟩ := st.split
    have lo : (one LONG m).length = LONG.getD (how LONG m) 0 := length_one LONG m
    simp only [far64From, h2, ok_then, h3, h4]
    rw [get_of (by omega)]
    simp only [map_ok, ok_then]
    have e1 : le ((b.drop p).take 8) &&& (2 ^ 64 - 1) >>> (64 - 8 * LONG.getD (how LONG m) 0) = m := by
      rw [mask64 le8, ← lo, low_bytes st1 (by omega), one, le_bytes_of_lt big]
    rw [e1]
    have no : ¬ (i > 0 ∧ (last + m + 1) % 2 ^ 64 ≤ last) := by
      rintro ⟨h5, h6⟩
      have := up 0 (by simp) (by omega)
      simp only [List.take_zero, Nat.zero_add, List.take_succ_cons, final, List.foldl_nil, List.foldl_cons] at this
      omega
    rw [ite_eq_right no]
    rw [← lo]
    have := ih (i := i + 1) (p := p + (one LONG m).length) (last := (last + m + 1) % 2 ^ 64) (by rw [← List.drop_drop, ← e]; rfl) st2 (by omega) (by
      intro k hk _
      have := up (k + 1) (by simp; omega) (by omega)
      simpa [final] using this)
    rw [this]
    simp only [ok_then, sums]
    congr 2; omega

theorem final_steps {last : Nat} {l : List Nat} (h : Rising (last :: l)) (b : ∀ x ∈ last :: l, x < 2 ^ 64) (k : Nat) (hk : k < l.length) :
    final last ((steps (some last) l).take k) < final last ((steps (some last) l).take (k + 1)) := by
  induction l generalizing last k with
  | nil => simp at hk
  | cons v l ih =>
    have h1 : last < v := List.rel_of_pairwise_cons h List.mem_cons_self
    have h2 := b v (by simp)
    have e : (last + (v - last - 1) + 1) % 2 ^ 64 = v := by omega
    cases k with
    | zero => simp only [steps, List.take_zero, Nat.zero_add, List.take_succ_cons, final, List.foldl_nil, List.foldl_cons, e]; exact h1
    | succ k =>
      have := ih h.of_cons (fun x hx => b x (by simp [hx])) k (by simpa using hk)
      simpa only [steps, List.take_succ_cons, final, List.foldl_cons, e] using this

/-- **`far64` gives the numbers that `Far` has,** and goes on behind them. -/
theorem far64_is {b : Bytes} {far : List Nat} {p : Nat} (r : Rising far) (h : ∀ x ∈ far, x < 2 ^ 64) (st : Stands b p (putAll LONG far)) (l : p + (putAll LONG far).length + SPARE ≤ b.length) :
    far64 b p far.length = ok (far, p + (putAll LONG far).length) := by
  unfold putAll at st l ⊢
  simp only [List.length_append] at st l ⊢
  have hm := steps_lt (o := none) h
  have ls : (says ((steps none far).map (how LONG))).length = (far.length + 3) / 4 := by rw [length_says, List.length_map, length_steps]
  obtain ⟨st1, st2⟩ := st.split
  rw [far64, ← ls, st1.own (by omega)]
  simp only [ok_then]
  have := far64From_is (ms := steps none far) (i := 0) (last := 2 ^ 64 - 1) hm (by simp) st2 (by unfold SPARE at l; omega) (by
    intro k hk h0
    cases far with
    | nil => simp [steps] at hk
    | cons v far =>
      have h2 := h v (by simp)
      cases k with
      | zero => omega
      | succ k =>
        have := final_steps r h k (by simpa [steps, length_steps] using hk)
        simp only [steps, List.take_succ_cons, final, List.foldl_cons] at this ⊢
        rwa [show (2 ^ 64 - 1 + v + 1) % 2 ^ 64 = v by omega])
  rw [length_steps] at this
  rw [this, sums_steps r h, Nat.add_assoc]

/-! ## Whatever the bytes are -/

theorem group32_ok (its : Bytes) (s : Nat) (l16 : its.length = 16) (k i from_ last all : Nat) (hf : from_ ≤ 4 * i) (hi : i + k ≤ 4) :
    ∃ words from' last' all', group32 its s k i from_ last all = ok (words, from', last', all') ∧ words.length = k ∧ (∀ x ∈ words, x < 2 ^ 32) ∧ from_ ≤ from' ∧ from' ≤ 16 := by
  induction k generalizing i from_ last all with
  | zero => exact ⟨[], from_, last, all, rfl, rfl, by simp, Nat.le_refl _, by omega⟩
  | succ k ih =>
    rw [group32, cut_of (by omega)]
    simp only [map_ok, ok_then]
    have h3 : s >>> (2 * i) &&& 3 ≤ 3 := Nat.and_le_right
    obtain ⟨words, f, la, al, h1, h2, h4, h5, h6⟩ := ih (i + 1) (from_ + (s >>> (2 * i) &&& 3) + 1) ((last + (le ((its.drop from_).take 4) &&& (2 ^ 32 - 1) >>> (24 - 8 * (s >>> (2 * i) &&& 3))) + 1) % 2 ^ 64)
      (all ||| (last + (le ((its.drop from_).take 4) &&& (2 ^ 32 - 1) >>> (24 - 8 * (s >>> (2 * i) &&& 3))) + 1) % 2 ^ 64) (by omega) (by omega)
    rw [h1]
    exact ⟨_, f, la, al, rfl, by simp [h2], by simpa using ⟨by omega, h4⟩, by omega, h6⟩

theorem groups32_ok (b : Bytes) (n : Nat) (says : Bytes) (p last all : Nat) (hs : n ≤ 4 * says.length) : Calm (groups32 b n says p last all) ∧
    ∀ words q al, groups32 b n says p last all = ok (words, q, al) → words.length = n ∧ (∀ x ∈ words, x < 2 ^ 32) ∧ p ≤ q := by
  induction says generalizing n p last all with
  | nil =>
    refine ⟨nofun, fun words q al h => ?_⟩
    simp only [groups32] at h; cases h
    simp only [List.length_nil] at hs
    exact ⟨by simp; omega, by simp, Nat.le_refl _⟩
  | cons s says ih =>
    rw [groups32]
    cases g : get b p 16 with
    | no => exact ⟨nofun, nofun⟩
    | panics => exact absurd g (calm_get _ _ _)
    | ok its =>
      simp only [ok_then]
      obtain ⟨words, f, la, al, h1, h2, h3, h4, h5⟩ := group32_ok its s.toNat (get_ok g).2.2 (min n 4) 0 0 last all (Nat.zero_le _) (by omega)
      rw [h1]
      simp only [ok_then]
      simp only [List.length_cons] at hs
      obtain ⟨c, k⟩ := ih (n - 4) (p + f) la al (by omega)
      refine ⟨calm_then c fun a _ => nofun, fun ws q al' h => ?_⟩
      obtain ⟨⟨w, q', al''⟩, e1, e2⟩ := then_ok.mp h
      cases e2
      obtain ⟨k1, k2, k3⟩ := k _ _ _ e1
      refine ⟨by simp only [List.length_append, h2, k1]; omega, fun x hx => ?_, by dsimp only; omega⟩
      rcases List.mem_append.mp hx with m | m
      · exact h3 x m
      · exact k2 x m

/-- **Whatever the bytes are,** `far32` doesn't panic, and what it gives are `n` numbers of 32 bits. -/
theorem far32_ok (b : Bytes) (p n : Nat) : Calm (far32 b p n) ∧ ∀ words q, far32 b p n = ok (words, q) → words.length = n ∧ (∀ x ∈ words, x < 2 ^ 32) ∧ p ≤ q := by
  unfold far32
  cases g : own b p ((n + 3) / 4) with
  | no => exact ⟨nofun, nofun⟩
  | panics => exact absurd g (own_calm _ _ _)
  | ok says =>
    have ls := (own_ok g).2.2
    simp only [ok_then]
    obtain ⟨c, k⟩ := groups32_ok b n says (p + (n + 3) / 4) (2 ^ 64 - 1) 0 (by omega)
    refine ⟨calm_then c fun a _ => by split <;> nofun, fun words q h => ?_⟩
    obtain ⟨⟨w, q', al⟩, e1, e2⟩ := then_ok.mp h
    dsimp only at e2
    split at e2
    · cases e2
      obtain ⟨k1, k2, k3⟩ := k _ _ _ e1
      exact ⟨k1, k2, by omega⟩
    · cases e2

theorem far64From_ok (b says : Bytes) (n i p last : Nat) (hs : i + n ≤ 4 * says.length) : Calm (far64From b says n i p last) ∧
    ∀ words q, far64From b says n i p last = ok (words, q) → words.length = n ∧ (∀ x ∈ words, x < 2 ^ 64) ∧ p ≤ q := by
  induction n generalizing i p last with
  | zero => exact ⟨nofun, fun words q h => by cases h; exact ⟨rfl, by simp, Nat.le_refl _⟩⟩
  | succ n ih =>
    rw [far64From]
    have l : i / 4 < says.length := by omega
    rw [List.getElem?_eq_getElem l]
    simp only [ok_then]
    cases g : get b p 8 with
    | no => exact ⟨nofun, nofun⟩
    | panics => exact absurd g (calm_get _ _ _)
    | ok its =>
      simp only [map_ok, ok_then]
      split
      · exact ⟨nofun, nofun⟩
      · obtain ⟨c, k⟩ := ih (i + 1) (p + LONG.getD (says[i / 4].toNat >>> (2 * (i % 4)) &&& 3) 0) ((last + (le its &&& (2 ^ 64 - 1) >>> (64 - 8 * LONG.getD (says[i / 4].toNat >>> (2 * (i % 4)) &&& 3) 0)) + 1) % 2 ^ 64) (by omega)
        refine ⟨calm_then c fun a _ => nofun, fun ws q h => ?_⟩
        obtain ⟨⟨w, q'⟩, e1, e2⟩ := then_ok.mp h
        cases e2
        obtain ⟨k1, k2, k3⟩ := k _ _ e1
        exact ⟨by simp [k1], by simpa using ⟨by omega, k2⟩, by omega⟩

/-- **Whatever the bytes are,** `far64` doesn't panic, and what it gives are `n` numbers of 64 bits. -/
theorem far64_ok (b : Bytes) (p n : Nat) : Calm (far64 b p n) ∧ ∀ words q, far64 b p n = ok (words, q) → words.length = n ∧ (∀ x ∈ words, x < 2 ^ 64) ∧ p ≤ q := by
  unfold far64
  cases g : own b p ((n + 3) / 4) with
  | no => exact ⟨nofun, nofun⟩
  | panics => exact absurd g (own_calm _ _ _)
  | ok says =>
    have ls := (own_ok g).2.2
    simp only [ok_then]
    obtain ⟨c, k⟩ := far64From_ok b says n 0 (p + (n + 3) / 4) (2 ^ 64 - 1) (by omega)
    exact ⟨c, fun words q h => by obtain ⟨k1, k2, k3⟩ := k _ _ h; exact ⟨k1, k2, by omega⟩⟩

end RowsOfAFile
