/-!
How entries are put into bytes and read again (`Writer` and `Back`, engines/slean-kernel/src/said.rs). An entry is its fields, one after the
other, and last a byte for its kind; a list has its length after it. So the entries are read from the end on: the last one first, and of each
its kind first. `readAll_write`: what's read is what was written.

Bytes stand in the order in which they're read here, the last one written first; and so do the fields of an entry and the numbers of a list.
-/

namespace KernelSaid

abbrev Bytes := List Nat

/-- `n` in `k` bytes: written the lowest first, so read the highest first. -/
def number : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => n / 256 ^ k % 256 :: number k n

/-- What the next `k` bytes say, and the rest. -/
def readNumber : Nat → Bytes → Option (Nat × Bytes)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => match readNumber k bs with
    | none => none
    | some (n, rest) => some (b * 256 ^ k + n, rest)

/-- What a field is. -/
inductive Field where
  /-- A number in this many bytes. -/
  | one (bytes : Nat)
  /-- Numbers of `each` bytes, and how many there are in `count` bytes. -/
  | many (each count : Nat)

/-- Whether the field can hold these. -/
def Field.Holds : Field → List Nat → Prop
  | .one k, ns => ∃ n, ns = [n] ∧ n < 256 ^ k
  | .many each count, ns => ns.length < 256 ^ count ∧ ∀ n ∈ ns, n < 256 ^ each

def Field.holds : Field → List Nat → Bool
  | .one k, [n] => n < 256 ^ k
  | .one _, _ => false
  | .many each count, ns => ns.length < 256 ^ count && ns.all (· < 256 ^ each)

def Field.write : Field → List Nat → Bytes
  | .one k, ns => ns.flatMap (number k)
  | .many each count, ns => number count ns.length ++ ns.flatMap (number each)

def readMany (each : Nat) : Nat → Bytes → Option (List Nat × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs => match readNumber each bs with
    | none => none
    | some (x, bs) => match readMany each n bs with
      | none => none
      | some (xs, bs) => some (x :: xs, bs)

def Field.read : Field → Bytes → Option (List Nat × Bytes)
  | .one k, bs => readMany k 1 bs
  | .many each count, bs => match readNumber count bs with
    | none => none
    | some (n, bs) => readMany each n bs

/-- An entry as it's written: its kind, and what each field holds. -/
structure Raw where
  tag : Nat
  fields : List (List Nat)
  deriving DecidableEq, Repr

def writeFields : List Field → List (List Nat) → Bytes
  | f :: fs, ns :: rest => f.write ns ++ writeFields fs rest
  | _, _ => []

def readFields : List Field → Bytes → Option (List (List Nat) × Bytes)
  | [], bs => some ([], bs)
  | f :: fs, bs => match f.read bs with
    | none => none
    | some (ns, bs) => match readFields fs bs with
      | none => none
      | some (rest, bs) => some (ns :: rest, bs)

/-- The fields of the entries of each kind. -/
abbrev Format := Nat → Option (List Field)

def Raw.fits (format : Format) (r : Raw) : Bool := match format r.tag with
  | none => false
  | some fs => fs.length = r.fields.length && (fs.zip r.fields).all fun p => p.1.holds p.2

def Raw.write (format : Format) (r : Raw) : Bytes := r.tag :: writeFields ((format r.tag).getD []) r.fields

def readRaw (format : Format) : Bytes → Option (Raw × Bytes)
  | [] => none
  | tag :: bs => match format tag with
    | none => none
    | some fs => match readFields fs bs with
      | none => none
      | some (fields, bs) => some (⟨tag, fields⟩, bs)

/-- That many entries, and nothing may be left. -/
def readAll (format : Format) : Nat → Bytes → Option (List Raw)
  | 0, bs => if bs = [] then some [] else none
  | n + 1, bs => match readRaw format bs with
    | none => none
    | some (r, bs) => match readAll format n bs with
      | none => none
      | some rs => some (r :: rs)

/-! ### The proof -/

theorem number_mod : ∀ {j k n m : Nat}, j ≤ k → n % 256 ^ k = m % 256 ^ k → number j n = number j m
  | 0, _, _, _, _, _ => rfl
  | j + 1, k, n, m, hj, e => by
    have cut : ∀ x : Nat, x / 256 ^ j % 256 = x % 256 ^ k / 256 ^ j % 256 := fun x => by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 hj)]
    unfold number
    rw [cut n, cut m, e, number_mod (Nat.le_of_succ_le hj) e]

theorem readNumber_number : ∀ {k n : Nat} {rest : Bytes}, n < 256 ^ k → readNumber k (number k n ++ rest) = some (n, rest)
  | 0, n, rest, h => by
    have : n = 0 := Nat.lt_one_iff.mp h
    subst this; rfl
  | k + 1, n, rest, h => by
    have pos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have high : n / 256 ^ k < 256 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at h; exact h)
    have low : readNumber k (number k n ++ rest) = some (n % 256 ^ k, rest) := by
      rw [number_mod (Nat.le_refl k) (Nat.mod_mod n _).symm]
      exact readNumber_number (Nat.mod_lt _ pos)
    show readNumber (k + 1) (n / 256 ^ k % 256 :: (number k n ++ rest)) = _
    unfold readNumber
    rw [low]
    show some (n / 256 ^ k % 256 * 256 ^ k + n % 256 ^ k, rest) = _
    rw [Nat.mod_eq_of_lt high, Nat.mul_comm, Nat.div_add_mod]

theorem readMany_write {each : Nat} {rest : Bytes} : ∀ {ns : List Nat}, (∀ n ∈ ns, n < 256 ^ each) →
    readMany each ns.length (ns.flatMap (number each) ++ rest) = some (ns, rest)
  | [], _ => rfl
  | n :: ns, h => by
    show readMany each (ns.length + 1) _ = _
    unfold readMany
    rw [List.flatMap_cons, List.append_assoc, readNumber_number (h n (.head _))]
    show (match readMany each ns.length _ with | none => none | some (xs, bs) => some (n :: xs, bs)) = _
    rw [readMany_write fun m hm => h m (.tail _ hm)]

theorem Field.holds_iff {f : Field} {ns : List Nat} (h : f.holds ns = true) : f.Holds ns := by
  cases f with
  | one k => match ns with
    | [n] => exact ⟨n, rfl, of_decide_eq_true h⟩
    | [] => cases h
    | _ :: _ :: _ => cases h
  | many each count =>
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true h.1, fun n hn => of_decide_eq_true (List.all_eq_true.mp h.2 n hn)⟩

theorem Field.read_write {f : Field} {ns : List Nat} {rest : Bytes} (h : f.holds ns = true) : f.read (f.write ns ++ rest) = some (ns, rest) := by
  have h := f.holds_iff h
  cases f with
  | one k =>
    obtain ⟨n, rfl, hn⟩ := h
    exact readMany_write (ns := [n]) fun m hm => by cases hm with | head => exact hn | tail _ h => cases h
  | many each count =>
    show (match readNumber count (number count ns.length ++ ns.flatMap (number each) ++ rest) with
      | none => none
      | some (n, bs) => readMany each n bs) = _
    rw [List.append_assoc, readNumber_number h.1]
    exact readMany_write h.2

theorem readFields_write {rest : Bytes} : ∀ {fs : List Field} {ns : List (List Nat)}, fs.length = ns.length →
    (fs.zip ns).all (fun p => p.1.holds p.2) = true → readFields fs (writeFields fs ns ++ rest) = some (ns, rest)
  | [], [], _, _ => rfl
  | f :: fs, n :: ns, len, h => by
    have h := Bool.and_eq_true_iff.mp h
    unfold readFields writeFields
    rw [List.append_assoc, Field.read_write h.1]
    show (match readFields fs _ with | none => none | some (rest, bs) => some (n :: rest, bs)) = _
    rw [readFields_write (Nat.succ.inj len) h.2]

theorem readRaw_write {format : Format} {r : Raw} {rest : Bytes} (h : r.fits format = true) :
    readRaw format (r.write format ++ rest) = some (r, rest) := by
  unfold Raw.fits at h
  split at h
  · cases h
  · next fs hf =>
    have h := Bool.and_eq_true_iff.mp h
    show (match format r.tag with
      | none => none
      | some fs => match readFields fs (writeFields ((format r.tag).getD []) r.fields ++ rest) with
        | none => none
        | some (fields, bs) => some (Raw.mk r.tag fields, bs)) = _
    rw [hf]
    show (match readFields fs (writeFields fs r.fields ++ rest) with
      | none => none
      | some (fields, bs) => some (Raw.mk r.tag fields, bs)) = _
    rw [readFields_write (of_decide_eq_true h.1) h.2]

/-- **What's read of the bytes of some entries is these entries.** -/
theorem readAll_write {format : Format} : ∀ {rs : List Raw}, rs.all (·.fits format) = true →
    readAll format rs.length (rs.flatMap (·.write format)) = some rs
  | [], _ => rfl
  | r :: rs, h => by
    have h := Bool.and_eq_true_iff.mp h
    show readAll format (rs.length + 1) _ = _
    unfold readAll
    rw [List.flatMap_cons, readRaw_write h.1]
    show (match readAll format rs.length _ with | none => none | some rs => some (r :: rs)) = _
    rw [readAll_write h.2]

end KernelSaid
