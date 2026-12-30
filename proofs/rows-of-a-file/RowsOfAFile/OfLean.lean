import RowsOfAFile.SameObjects

/-!
# What official Lean wrote, for `Tie.lean`

The model of `walk.rs` and `own.rs` can be run on the official files of a module: here's how their objects are read (`image.rs`, `writer.rs`: `ImageGraph`), and what Lean keeps beside names, levels and expressions (`slean_base::names`, `slean_base::term_data`). Nothing that's proved goes by any of this.
-/

namespace RowsOfAFile.OfLean

open Out

/-! ## Lean's hashes and words -/

def u (n : Nat) : UInt64 := UInt64.ofNat n
def low (w : UInt64) : UInt64 := w &&& (0xFFFFFFFF : UInt64)
def bitAt (k : UInt64) : UInt64 := (1 : UInt64) <<< k
def through (r : UInt64 → UInt64) : Nat → Nat := fun a => (r (u a)).toNat

/-- `level_word`: the hash, the flags of `f` and the depth. -/
def levelWord (h depth f : UInt64) : Option Nat := if depth > (0xFFFFFF : UInt64) then none else some (low h ||| (f &&& (0x300000000 : UInt64)) ||| depth <<< (40 : UInt64)).toNat
def depthOf (w : UInt64) : UInt64 := w >>> (40 : UInt64)
def ofTwo (seed a b : UInt64) : Option Nat := levelWord (mixHash seed (mixHash (low a) (low b))) (max (depthOf a) (depthOf b) + 1) (a ||| b)

/-- `expr_word`. -/
def exprWord (h range depth flags : UInt64) : UInt64 := low h ||| (min depth 255) <<< (32 : UInt64) ||| (flags &&& ((15 : UInt64) <<< (40 : UInt64))) ||| range <<< (44 : UInt64)
def deep (e : UInt64) : UInt64 := (e >>> (32 : UInt64)) &&& (255 : UInt64)
def loose (e : UInt64) : UInt64 := e >>> (44 : UInt64)
def below_ (e : UInt64) : UInt64 := if loose e = 0 then 0 else loose e - 1
def flagsAbove (l : UInt64) : UInt64 := (l &&& (0x300000000 : UInt64)) <<< (10 : UInt64)
/-- `mix`: `mixHash32 h (hash e)`. -/
def mix (h e : UInt64) : UInt64 := (mixHash32 h.toUInt32 e.toUInt32).toUInt64
def binder (seed t b : UInt64) : UInt64 := exprWord (mix (mix seed t) b) (max (loose t) (below_ b)) (max (deep t) (deep b) + 1) (t ||| b)

/-- A number's decimal digits, where these are what they should be; else something that no number's are. (So it's plain that two numbers have different ones. That Lean's are always right is `toDecimal_right` in `proofs/big-numbers`.) -/
def digits (n : Nat) : Bytes :=
  let its := (toString n).toUTF8.toList
  if (its.all fun x => decide (48 ≤ x ∧ x < 128)) = true ∧ its ≠ [] ∧ its.foldl (fun a x => 10 * a + (x.toNat - 48)) 0 = n then its else List.replicate (n + 1) 0
def isText (b : Bytes) : Bool := (b.all fun x => decide (x < 128)) || (String.fromUTF8? ⟨b.toArray⟩).isSome

theorem digits_are (n : Nat) : (∃ x l, digits n = x :: l ∧ 48 ≤ x ∧ (digits n).foldl (fun a x => 10 * a + (x.toNat - 48)) 0 = n ∧ ((digits n).all fun x => decide (x < 128)) = true) ∨ digits n = List.replicate (n + 1) 0 := by
  unfold digits
  dsimp only
  split
  · next h =>
    obtain ⟨h1, h2, h3⟩ := h
    cases e : (toString n).toUTF8.toList with
    | nil => exact absurd e h2
    | cons x l =>
      rw [e] at h1 h3
      refine .inl ⟨x, l, rfl, ?_, h3, ?_⟩
      · have := List.all_eq_true.mp h1 x (by simp)
        exact (of_decide_eq_true this).1
      · exact List.all_eq_true.mpr fun y hy => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp h1 y hy)).2
  · exact .inr rfl

theorem digits_inj (n m : Nat) (h : digits n = digits m) : n = m := by
  rcases digits_are n with ⟨x, l, e, big, back, -⟩ | e <;> rcases digits_are m with ⟨y, k, e', big', back', -⟩ | e'
  · rw [← back, h, back']
  · rw [e, e', List.replicate_succ] at h
    simp only [List.cons.injEq] at h
    rw [h.1] at big; exact absurd big (by decide)
  · rw [e, e', List.replicate_succ] at h
    simp only [List.cons.injEq] at h
    rw [← h.1] at big'; exact absurd big' (by decide)
  · rw [e, e'] at h
    simpa using congrArg List.length h

theorem digits_text (n : Nat) : isText (digits n) = true := by
  unfold isText
  rcases digits_are n with ⟨-, -, -, -, -, all⟩ | e
  · rw [all]; rfl
  · rw [e, List.all_replicate]; simp

/-- `nat_literal`: the digits of 64 bits, the lowest one first, each mixed with what those before it gave. -/
def literal (n : Nat) : Nat :=
  let rec rest (left fuel : Nat) (h : UInt64) : UInt64 := match fuel with
    | 0 => h
    | fuel + 1 => if left = 0 then h else rest (left / 2 ^ 64) fuel (mixHash h (u left))
  (rest (n / 2 ^ 64) (n.log2 / 64 + 1) (u n)).toNat

def beside : Beside where
  full := fun _ _ => false
  anonymous := 1723
  mix := fun a b => (mixHash (u a) (u b)).toNat
  text := fun b => match String.fromUTF8? ⟨b.toArray⟩ with
    | some s => (hash s).toNat
    | none => 0
  big := 17
  isText := isText
  digits := digits
  digits_text := digits_text
  empty_text := rfl
  digits_inj := digits_inj
  zero := 2221
  succ := fun a => levelWord (mixHash 2243 (low (u a))) (depthOf (u a) + 1) (u a)
  max := fun a b => ofTwo 2251 (u a) (u b)
  imax := fun a b => ofTwo 2267 (u a) (u b)
  param := through fun n => low (mixHash 2239 n) ||| bitAt 33
  levelMvar := through fun n => low (mixHash 2237 (mixHash 0 n)) ||| bitAt 32
  Levels := UInt64 × UInt64
  noLevels := (7, 0)
  and := fun a l => (mixHash a.1 (low (u l)), a.2 ||| u l)
  bvar := fun k => if k + 1 > 0xFFFFF then none else some (exprWord (mixHash 7 (u k)) (u (k + 1)) 0 0).toNat
  fvar := through fun n => exprWord (mixHash 13 (mixHash 0 n)) 0 0 (bitAt 40)
  mvar := through fun n => exprWord (mixHash 17 (mixHash 0 n)) 0 0 (bitAt 41)
  sort := through fun l => exprWord (mixHash 11 (low l)) 0 0 (flagsAbove l)
  const := fun n ls => (exprWord (mixHash 5 (mixHash (u n) ls.1)) 0 0 (flagsAbove ls.2)).toNat
  app := fun f a => let (f, a) := (u f, u a); (exprWord (mix f a) (max (loose f) (loose a)) (max (deep f) (deep a) + 1) (f ||| a)).toNat
  lam := fun t b => (binder 29 (u t) (u b)).toNat
  pi := fun t b => (binder 31 (u t) (u b)).toNat
  let_ := fun t v b nondep =>
    let (t, v, b) := (u t, u v, u b)
    let d := max (max (deep t) (deep v)) (deep b) + 1
    (exprWord (mix (mix (mix (if nondep then 41 else 37) t) v) b) (max (max (loose t) (loose v)) (below_ b)) d (t ||| v ||| b)).toNat
  number := literal
  lit := through fun h => exprWord (mixHash 3 h) 0 0 0
  mdata := through fun e => exprWord (mix 19 e) (loose e) (deep e + 1) e
  proj := fun s i e => let e := u e; (exprWord (mix (mixHash 23 (mixHash (u s) (u i))) e) (loose e) (deep e + 1) e).toNat

/-! ## The objects of a chain of official files -/

/-- A file: its bytes, and the address that its first one has. -/
structure Image where
  bytes : ByteArray
  base : Nat

def number (b : ByteArray) (at_ n : Nat) : Nat := le ((List.range n).map fun k => b.get! (at_ + k))
def slice (b : ByteArray) (at_ n : Nat) : Bytes := (b.extract at_ (at_ + n)).toList
def child (w : Nat) : Child Nat := if w % 2 = 1 then .scalar (w / 2) else .obj w

/-- The object at the address `p`. -/
def node (images : List Image) (p : Nat) : Out (Node Nat) :=
  match images.find? fun i => decide (i.base ≤ p ∧ p + 8 ≤ i.base + i.bytes.size) with
  | none => no
  | some i =>
    let o := p - i.base
    let word := fun k => number i.bytes (o + k) 8
    let children := fun from_ n => (List.range n).map fun k => child (word (from_ + 8 * k))
    let (size, other, tag) := (number i.bytes (o + 4) 2, number i.bytes (o + 6) 1, number i.bytes (o + 7) 1)
    if tag ≤ 243 then ok (.ctor tag (children 8 other) (slice i.bytes (o + 8 + 8 * other) (size - 8 - 8 * other)))
    else if tag = 246 then ok (.array (children 24 (word 8)))
    else if tag = 248 then ok (.sarray other (slice i.bytes (o + 24) (other * word 8)))
    else if tag = 249 then ok (.str (slice i.bytes (o + 32) (word 8 - 1)))
    else if tag = 250 then
      let n := number i.bytes (o + 12) 4
      let (neg, n) := if n < 2 ^ 31 then (false, n) else (true, 2 ^ 32 - n)
      ok (.mpz neg ((List.range n).map fun k => word (24 + 8 * k)))
    else if tag = 251 then ok (.thunk (child (word 8)))
    else if tag = 252 then ok (.task (child (word 8)))
    else ok .other

/-- Whose data begins behind the 88 bytes of the header and, from format 3 on, the 8 that say how long it is: the word of its `ModuleData`, then the objects. -/
def rootOf (i : Image) : Child Nat := child (number i.bytes (if i.bytes.get! 5 ≤ 2 then 88 else 96) 8)
def imageOf (b : ByteArray) : Image := ⟨b, number b 80 8⟩
def graph (images : List Image) : Graph Nat := ⟨node images, fun _ => false⟩

end RowsOfAFile.OfLean
