/-! # The interner's functions, one by one (`engines/slean-ir/src/code.rs`)

A table is what each of its slots holds: 0 is free, and an entry is the upper half of a hash and an id plus one. -/

namespace Interner

/-- `hash >> 32`. -/
def hi (h : UInt64) : UInt64 := h >>> 32

/-- How many slots table `k` has: `2 << (at + 10)`. -/
def size (k : Nat) : Nat := 2 <<< (k + 10)

/-- `slots_of`: the `i`-th slot of table `k` in which an entry with the upper half of `h` can be. -/
def place (k : Nat) (h : UInt64) (i : Nat) : Nat := ((hi h).toNat + i) &&& (size k - 1)

/-- `hash >> 32 << 32 | u64::from(id + 1)`. -/
def entry (h : UInt64) (id : Nat) : UInt64 := hi h <<< 32 ||| (id + 1).toUInt64

/-- `entry as FnId - 1`. -/
def idOf (e : UInt64) : Nat := (e.toUInt32 - 1).toNat

def upd {α} (T : Nat → α) (p : Nat) (v : α) : Nat → α := fun q => if q = p then v else T q

/-- The first free slot for an entry with the upper half of `h`, of the next `n` from the `i`-th on. -/
def free (k : Nat) (T : Nat → UInt64) (h : UInt64) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i => if T (place k h i) = 0 then some (place k h i) else free k T h n (i + 1)

/-- `put`; none where no slot is free (`expect("a table with room")`). -/
def put (k : Nat) (T : Nat → UInt64) (e : UInt64) : Option (Nat → UInt64) :=
  (free k T e (size k) 0).map fun p => upd T p e

/-- Table `k` with the entries in the first `n` slots of `T`. -/
def copy (k : Nat) (T : Nat → UInt64) : Nat → Option (Nat → UInt64)
  | 0 => some fun _ => 0
  | n + 1 => (copy k T n).bind fun T' => if T n = 0 then some T' else put k T' (T n)

/-- `grown`: table `k`, with the entries of `before`, the one before it. -/
def grown (before : Nat → UInt64) : Nat → Option (Nat → UInt64)
  | 0 => some fun _ => 0
  | k + 1 => copy (k + 1) before (size k)

/-! ## Entries -/

theorem hi_toNat (h : UInt64) : (hi h).toNat = h.toNat / 2 ^ 32 := by
  simp [hi, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem hi_lt (h : UInt64) : (hi h).toNat < 2 ^ 32 := by
  rw [hi_toNat]; have := h.toNat_lt; omega

theorem entry_toNat {h : UInt64} {id : Nat} (hid : id + 1 < 2 ^ 32) :
    (entry h id).toNat = (hi h).toNat * 2 ^ 32 + (id + 1) := by
  have h1 := hi_lt h
  have h2 : ((id + 1).toUInt64).toNat = id + 1 := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have h3 : (hi h <<< 32).toNat = (hi h).toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft]
    show ((hi h).toNat <<< 32) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; omega
  rw [entry, UInt64.toNat_or, h2, h3, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

theorem hi_entry {h : UInt64} {id : Nat} (hid : id + 1 < 2 ^ 32) : hi (entry h id) = hi h := by
  apply UInt64.toNat_inj.1
  rw [hi_toNat, entry_toNat hid]; omega

theorem entry_ne {h : UInt64} {id : Nat} (hid : id + 1 < 2 ^ 32) : entry h id ≠ 0 := by
  intro h0
  have := congrArg UInt64.toNat h0
  rw [entry_toNat hid] at this
  have h1 : (0 : UInt64).toNat = 0 := rfl
  omega

theorem idOf_entry {h : UInt64} {id : Nat} (hid : id + 1 < 2 ^ 32) : idOf (entry h id) = id := by
  have h1 : ((entry h id).toUInt32).toNat = id + 1 := by
    rw [UInt64.toNat_toUInt32, entry_toNat hid]; omega
  have h2 : (1 : UInt32) ≤ (entry h id).toUInt32 := by
    rw [UInt32.le_iff_toNat_le, h1]
    show 1 ≤ id + 1; omega
  rw [idOf, UInt32.toNat_sub_of_le _ _ h2, h1]
  show id + 1 - 1 = id; omega

theorem place_entry {k : Nat} {h : UInt64} {id : Nat} (hid : id + 1 < 2 ^ 32) (i : Nat) :
    place k (entry h id) i = place k h i := by
  rw [place, place, hi_entry hid]

/-! ## Places -/

theorem size_eq (k : Nat) : size k = 2 ^ (k + 11) := by
  rw [size, Nat.shiftLeft_eq, Nat.mul_comm]; exact (Nat.pow_succ ..).symm

theorem size_pos (k : Nat) : 0 < size k := by rw [size_eq]; exact Nat.pow_pos (by omega)

theorem size_succ (k : Nat) : size (k + 1) = 2 * size k := by
  rw [size_eq, size_eq, Nat.mul_comm]; exact Nat.pow_succ (n := 2) (m := k + 11)

theorem place_eq (k : Nat) (h : UInt64) (i : Nat) : place k h i = ((hi h).toNat + i) % size k := by
  rw [place, size_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem place_lt (k : Nat) (h : UInt64) (i : Nat) : place k h i < size k := by
  rw [place_eq]; exact Nat.mod_lt _ (size_pos k)

theorem place_inj {k : Nat} {h : UInt64} {i j : Nat} (hi' : i < size k) (hj : j < size k)
    (h1 : place k h i = place k h j) : i = j := by
  rw [place_eq, place_eq] at h1
  have hs := size_pos k
  generalize (hi h).toNat = a at h1
  generalize size k = s at *
  have h2 := Nat.div_add_mod (a + i) s
  have h3 := Nat.div_add_mod (a + j) s
  rw [h1] at h2
  generalize (a + i) / s = x at h2
  generalize (a + j) / s = y at h3
  rcases Nat.lt_trichotomy x y with h4 | h4 | h4
  · have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h4); rw [Nat.mul_succ] at this; omega
  · subst h4; omega
  · have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h4); rw [Nat.mul_succ] at this; omega

@[simp] theorem upd_same {α} (T : Nat → α) (p v) : upd T p v p = v := by simp [upd]
theorem upd_ne {α} (T : Nat → α) {p q} (v) (h : q ≠ p) : upd T p v q = T q := by simp [upd, h]

/-! ## Finding a free slot -/

theorem free_some {k : Nat} {T : Nat → UInt64} {h : UInt64} {n i p : Nat} (hf : free k T h n i = some p) :
    ∃ j, i ≤ j ∧ j < i + n ∧ place k h j = p ∧ T p = 0 ∧ ∀ j', i ≤ j' → j' < j → T (place k h j') ≠ 0 := by
  induction n generalizing i with
  | zero => cases hf
  | succ n ih =>
    rw [free] at hf
    split at hf
    · cases hf; rename_i h0
      exact ⟨i, Nat.le_refl _, by omega, rfl, h0, fun j' h1 h2 => by omega⟩
    · rename_i h0
      obtain ⟨j, h1, h2, h3, h4, h5⟩ := ih hf
      refine ⟨j, by omega, by omega, h3, h4, fun j' h6 h7 => ?_⟩
      by_cases e : j' = i
      · subst e; exact h0
      · exact h5 j' (by omega) h7

theorem free_none {k : Nat} {T : Nat → UInt64} {h : UInt64} {n i : Nat} (hf : free k T h n i = none) :
    ∀ j, i ≤ j → j < i + n → T (place k h j) ≠ 0 := by
  induction n generalizing i with
  | zero => intro j _ _; omega
  | succ n ih =>
    rw [free] at hf
    split at hf
    · cases hf
    · rename_i h0; intro j h1 h2
      by_cases e : j = i
      · subst e; exact h0
      · exact ih hf j (by omega) (by omega)

/-- No more numbers below `m` than `m`. -/
theorem pigeons {m n : Nat} (f : Nat → Nat) (h1 : ∀ i, i < n → f i < m) (h2 : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ m := by
  induction m generalizing n f with
  | zero =>
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · exact absurd (h1 0 h) (by omega)
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      -- the last one's place is filled with what `f` gives `m`
      have := ih (n := n) (fun i => if f i = m then f n else f i) (fun i hi => by
        have h3 := h1 i (by omega); have h4 := h1 n (by omega)
        show (if f i = m then f n else f i) < m
        split
        · rename_i h5
          have : f n ≠ m := fun h6 => by have := h2 i n (by omega) (by omega) (by rw [h5, h6]); omega
          omega
        · omega) (fun i j hi hj h3 => by
        have h3 : (if f i = m then f n else f i) = if f j = m then f n else f j := h3
        split at h3 <;> split at h3
        · rename_i h4 h5; exact h2 i j (by omega) (by omega) (by rw [h4, h5])
        · have := h2 n j (by omega) (by omega) h3; omega
        · have := h2 i n (by omega) (by omega) h3; omega
        · exact h2 i j (by omega) (by omega) h3)
      omega

end Interner
