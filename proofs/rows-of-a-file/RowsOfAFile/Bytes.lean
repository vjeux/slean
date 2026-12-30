/-!
# Bytes, words, and what a function of the code comes to
-/

namespace RowsOfAFile

/-- Lean's library has these two under these names from v4.36 on. -/
theorem ite_eq_left {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h

/-- What a function of the code comes to: a result; `None`, or an error (there's no such piece, no such row); or a panic. -/
inductive Out (α : Type) where
  | ok (a : α)
  | no
  | panics
deriving Repr, DecidableEq

namespace Out

/-- `?`: what isn't a result goes on as it is. -/
def then_ {α β : Type} : Out α → (α → Out β) → Out β
  | ok a, f => f a
  | no, _ => no
  | panics, _ => panics

instance : Monad Out where
  pure := ok
  bind := then_

@[simp] theorem pure_is {α : Type} (a : α) : (pure a : Out α) = ok a := rfl
@[simp] theorem ok_then {α β : Type} (a : α) (f : α → Out β) : (ok a >>= f) = f a := rfl
@[simp] theorem no_then {α β : Type} (f : α → Out β) : ((no : Out α) >>= f) = no := rfl
@[simp] theorem panics_then {α β : Type} (f : α → Out β) : ((panics : Out α) >>= f) = panics := rfl
@[simp] theorem map_ok {α β : Type} (f : α → β) (a : α) : f <$> (ok a) = ok (f a) := rfl
@[simp] theorem map_no {α β : Type} (f : α → β) : f <$> (no : Out α) = no := rfl
@[simp] theorem map_panics {α β : Type} (f : α → β) : f <$> (panics : Out α) = panics := rfl

theorem then_ok {α β : Type} {x : Out α} {f : α → Out β} {b : β} : (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

/-- It doesn't panic. -/
def Calm {α : Type} (x : Out α) : Prop := x ≠ panics

theorem calm_ok {α : Type} (a : α) : Calm (ok a) := nofun
theorem calm_no {α : Type} : Calm (no : Out α) := nofun
theorem calm_then {α β : Type} {x : Out α} {f : α → Out β} (h : Calm x) (g : ∀ a, x = ok a → Calm (f a)) : Calm (x >>= f) := by
  cases x with
  | ok a => exact g a rfl
  | no => exact calm_no
  | panics => exact absurd rfl h
theorem calm_map {α β : Type} {x : Out α} {f : α → β} (h : Calm x) : Calm (f <$> x) := by
  cases x with
  | ok a => exact calm_ok _
  | no => exact calm_no
  | panics => exact absurd rfl h

/-- `Some` is a result, and `None` is none. -/
def of {α : Type} : Option α → Out α
  | some a => ok a
  | none => no

@[simp] theorem of_some {α : Type} (a : α) : of (some a) = ok a := rfl
@[simp] theorem of_none {α : Type} : of (none : Option α) = no := rfl
theorem calm_of {α : Type} (a : Option α) : Calm (of a) := by cases a <;> nofun

/-- `x.filter(|_| p)` and `p.then_some(..)`, with `?` behind. -/
def when (p : Bool) : Out Unit := if p then ok () else no

@[simp] theorem when_true : when true = ok () := rfl
@[simp] theorem when_false : when false = no := rfl
theorem calm_when (p : Bool) : Calm (when p) := by cases p <;> nofun
theorem when_ok {p : Bool} {u : Unit} : when p = ok u ↔ p = true := by cases p <;> simp

end Out

open Out

abbrev Bytes := List UInt8

/-- The number whose bytes these are, the lowest first: `from_le_bytes`. -/
def le : Bytes → Nat
  | [] => 0
  | x :: b => x.toNat + 256 * le b

/-- The lowest `n` bytes of `v`, the lowest first: `v.to_le_bytes()[..n]`. -/
def bytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, v => UInt8.ofNat v :: bytes n (v / 256)

theorem ofNat_is (v : Nat) : (UInt8.ofNat v).toNat = v % 256 := by simp

@[simp] theorem length_bytes (n v : Nat) : (bytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [bytes, ih]

theorem le_lt (b : Bytes) : le b < 256 ^ b.length := by
  induction b with
  | nil => decide
  | cons x b ih =>
    have := x.toNat_lt
    simp only [le, List.length_cons, Nat.pow_succ]
    omega

theorem le_bytes (n v : Nat) : le (bytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [bytes, le, Nat.mod_one]
  | succ n ih =>
    simp only [bytes, le, ih, ofNat_is]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem le_bytes_of_lt {n v : Nat} (h : v < 256 ^ n) : le (bytes n v) = v := by rw [le_bytes, Nat.mod_eq_of_lt h]

theorem le_append (a b : Bytes) : le (a ++ b) = le a + 256 ^ a.length * le b := by
  induction a with
  | nil => simp [le]
  | cons x a ih =>
    simp only [List.cons_append, le, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (256 ^ a.length) 256, Nat.mul_assoc]; omega

theorem le_take (b : Bytes) (n : Nat) : le (b.take n) = le b % 256 ^ n := by
  induction n generalizing b with
  | zero => simp [le, Nat.mod_one]
  | succ n ih =>
    cases b with
    | nil => simp [le]
    | cons x b =>
      have := x.toNat_lt
      simp only [List.take_succ_cons, le, ih]
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul, show (x.toNat + 256 * le b) % 256 = x.toNat by omega, show (x.toNat + 256 * le b) / 256 = le b by omega]

theorem le_drop (b : Bytes) (n : Nat) : le (b.drop n) = le b / 256 ^ n := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    cases b with
    | nil => simp [le]
    | cons x b =>
      have := x.toNat_lt
      simp only [List.drop_succ_cons, le, ih]
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, ← Nat.div_div_eq_div_mul, show (x.toNat + 256 * le b) / 256 = le b by omega]

/-! ## Reading where something stands -/

/-- From byte `p` on `b` has `x`. -/
def Stands (b : Bytes) (p : Nat) (x : Bytes) : Prop := ∃ u v, b = u ++ x ++ v ∧ u.length = p

theorem Stands.fits {b : Bytes} {p : Nat} {x : Bytes} (h : Stands b p x) : p + x.length ≤ b.length := by
  obtain ⟨u, v, rfl, rfl⟩ := h; simp only [List.length_append]; omega

theorem Stands.split {b : Bytes} {p : Nat} {x y : Bytes} (h : Stands b p (x ++ y)) : Stands b p x ∧ Stands b (p + x.length) y := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  exact ⟨⟨u, y ++ v, by simp, rfl⟩, ⟨u ++ x, v, by simp, by simp⟩⟩

theorem Stands.whole (x v : Bytes) : Stands (x ++ v) 0 x := ⟨[], v, by simp, rfl⟩

theorem Stands.empty {b : Bytes} {p : Nat} (h : p ≤ b.length) : Stands b p [] := ⟨b.take p, b.drop p, by simp, by simp; omega⟩

theorem Stands.drop {b : Bytes} {p : Nat} {x : Bytes} (h : Stands b p x) : (b.drop p).take x.length = x := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  simp [List.append_assoc]

/-- `b.get(p..p + n)?`. -/
def get (b : Bytes) (p n : Nat) : Out Bytes := if p + n ≤ b.length then ok ((b.drop p).take n) else no
/-- `b[p..p + n]`. -/
def cut (b : Bytes) (p n : Nat) : Out Bytes := if p + n ≤ b.length then ok ((b.drop p).take n) else panics

/-- `b[x..y]`. -/
def slice (b : Bytes) (x y : Nat) : Out Bytes := if x ≤ y ∧ y ≤ b.length then ok ((b.drop x).take (y - x)) else panics

theorem get_of {b : Bytes} {p n : Nat} (h : p + n ≤ b.length) : get b p n = ok ((b.drop p).take n) := by simp [get, h]
theorem cut_of {b : Bytes} {p n : Nat} (h : p + n ≤ b.length) : cut b p n = ok ((b.drop p).take n) := by simp [cut, h]
theorem get_ok {b x : Bytes} {p n : Nat} (h : get b p n = ok x) : p + n ≤ b.length ∧ x = (b.drop p).take n ∧ x.length = n := by
  unfold get at h; split at h
  · next l => cases h; exact ⟨l, rfl, by simp; omega⟩
  · cases h
theorem cut_ok {b x : Bytes} {p n : Nat} (h : cut b p n = ok x) : p + n ≤ b.length ∧ x = (b.drop p).take n ∧ x.length = n := by
  unfold cut at h; split at h
  · next l => cases h; exact ⟨l, rfl, by simp; omega⟩
  · cases h
theorem calm_get (b : Bytes) (p n : Nat) : Calm (get b p n) := by unfold get; split <;> nofun

theorem Stands.get {b : Bytes} {p : Nat} {x : Bytes} (h : Stands b p x) : get b p x.length = ok x := by rw [get_of h.fits, h.drop]
theorem Stands.cut {b : Bytes} {p : Nat} {x : Bytes} (h : Stands b p x) : cut b p x.length = ok x := by rw [cut_of h.fits, h.drop]

/-- `b[i]`. -/
def byteAt (b : Bytes) (i : Nat) : Out Nat := match b[i]? with
  | some c => ok c.toNat
  | none => panics

theorem byteAt_is {b : Bytes} {i : Nat} {c : UInt8} (h : b[i]? = some c) : byteAt b i = ok c.toNat := by rw [byteAt, h]
theorem byteAt_calm {b : Bytes} {i : Nat} (h : i < b.length) : ∃ c : UInt8, b[i]? = some c ∧ byteAt b i = ok c.toNat := ⟨b[i], List.getElem?_eq_getElem h, byteAt_is (List.getElem?_eq_getElem h)⟩

/-- The word of 8 bytes that begins at byte `p`: `word_at`. -/
def wordAt (b : Bytes) (p : Nat) : Out Nat := le <$> cut b p 8

/-- The number `w` has `x` as its first bytes, whatever is above them. -/
def Begins (w : Nat) (x : Bytes) : Prop := w % 256 ^ x.length = le x

theorem Begins.split {w : Nat} {x y : Bytes} (h : Begins w (x ++ y)) : w % 256 ^ x.length = le x ∧ Begins (w / 256 ^ x.length) y := by
  unfold Begins at *
  rw [List.length_append, Nat.pow_add, le_append] at h
  have l := le_lt x
  rw [Nat.mod_mul] at h
  have p : 0 < 256 ^ x.length := Nat.pow_pos (by decide)
  have m := Nat.mod_lt w p
  have a : w % 256 ^ x.length = le x := by
    have := congrArg (· % 256 ^ x.length) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l] using this
  refine ⟨a, ?_⟩
  rw [a] at h
  exact Nat.eq_of_mul_eq_mul_left p (by omega)

theorem Begins.nil (w : Nat) : Begins w [] := by simp [Begins, le, Nat.mod_one]

/-- Where `x` stands, and there are eight bytes, the word there begins with it. -/
theorem Stands.word {b : Bytes} {p : Nat} {x : Bytes} (h : Stands b p x) (n : p + 8 ≤ b.length) (l : x.length ≤ 8) : ∃ w, wordAt b p = ok w ∧ Begins w x := by
  refine ⟨le ((b.drop p).take 8), by rw [wordAt, cut_of n]; rfl, ?_⟩
  unfold Begins
  rw [← le_take, List.take_take, Nat.min_eq_left l, h.drop]

theorem calm_word {b : Bytes} {p : Nat} (h : p + 8 ≤ b.length) : Calm (wordAt b p) := by rw [wordAt, cut_of h]; nofun
theorem word_lt {b : Bytes} {p w : Nat} (h : wordAt b p = ok w) : w < 2 ^ 64 := by
  unfold wordAt at h
  cases c : RowsOfAFile.cut b p 8 with
  | ok x => rw [c] at h; cases h; have := le_lt x; rw [(cut_ok c).2.2] at this; exact this
  | no => rw [c] at h; cases h
  | panics => rw [c] at h; cases h

end RowsOfAFile
