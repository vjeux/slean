-- by-definition-before: 4.34.0 (stock Lean v4.33.1 computes the whole string too, and ends with a segmentation fault)
-- #52, the reporter's file: by its definition `String.Pos.Raw.extract "a" ⟨1⟩ ⟨2^64 - 1⟩` is "", and slean for Lean 4.33.1 computed
-- "a": the whole string, once a position didn't fit a word. The file makes an array index of it that is 0 by proof, reads and writes
-- outside its array, gives `Init`'s `not_false` the type `False`, and stored `boom : False` without axioms. Refused now: `ok` is
-- true, and the file changes nothing.
/-! `String.Pos.Raw.extract` with an end past 2^63 returns the whole string, whatever the start is. -/

/-- The text of `s` between the bytes `i` and `j`. -/
@[noinline] def cut (s : String) (i j : Nat) : String := String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩

/-- `true` by `ok_eq`: "a" has nothing after its first byte. The compiled `extract` returns "a". -/
def ok : Bool := cut "a" 1 18446744073709551615 == ""
theorem ok_eq : ok = true := by decide

/-! ## An array index that is 0 by proof -/

/-- 0 by `idx_eq`; slean computes `i`. -/
@[noinline] def idx (i : USize) : USize := if ok then 0 else i
theorem idx_eq (i : USize) : idx i = 0 := by unfold idx; rw [ok_eq]; rfl
theorem idx_lt (a : ByteArray) (h : 0 < a.size) (i : USize) : (idx i).toNat < a.size := by rw [idx_eq]; exact h

/-- Reads byte `i`, counted from the array's first. By `idx_eq` it reads byte 0. -/
@[noinline] def byte (a : ByteArray) (i : USize) : UInt8 := if h : 0 < a.size then a.uget (idx i) (idx_lt a h i) else 0
/-- Writes byte `i`. By `idx_eq` it writes byte 0. -/
@[noinline] def setByte (a : ByteArray) (i : USize) (v : UInt8) : ByteArray := if h : 0 < a.size then a.uset (idx i) v (idx_lt a h i) else a
/-- The `k` bytes from `i` on, as a number. -/
@[noinline] def word (a : ByteArray) (i : USize) (k : Nat := 8) : UInt64 := match k with
  | 0 => 0
  | k + 1 => word a (i + 1) k * 256 + (byte a i).toUInt64
/-- Writes the 8 bytes of `v` from `i` on. -/
def setWord (a : ByteArray) (i : USize) (v : UInt64) (k : Nat := 8) : ByteArray := match k with
  | 0 => a
  | k + 1 => setWord (setByte a i v.toUInt8) (i + 1) (v >>> 8) k

/-! ## With `idx i = i`: addresses

In slean's memory an object starts with 8 bytes that say what it is, its fields follow. An array's bytes begin 24 after its address. -/

/-- An array of one byte with room for `n`. For 48 its object is as large as a `Rec`, so slean puts them side by side. -/
@[noinline] def array (n : Nat) : ByteArray := (ByteArray.emptyWithCapacity n).push 0
/-- An object that holds the addresses of `a` and `l`, and a number to recognize it by. -/
structure Rec where
  (n1 : Nat) (a : ByteArray) (l : List Nat) (n2 n3 n4 n5 n6 : Nat)
@[noinline] def record (a : ByteArray) (l : List Nat) (n : Nat) : Rec := ⟨n, a, l, n, n, n, n, n⟩
/-- Looks at `k` places from `i` on for a record with the number `n`: its place, or 0. -/
def find (a : ByteArray) (n : UInt64) : (k : Nat) → (i : USize) → USize
  | 0, _ => 0
  | k + 1, i => if word a i == n && word a (i + 24) == n && word a (i + 32) == n && word a (i + 40) == n && word a (i + 48) == n && word a (i + 56) == n
    then i else find a n k (i + 8)
/-- The addresses of `a = r.a` and of `r.l`; 0 if `r` isn't within 800 bytes after `a`. -/
@[noinline] def addresses (a : ByteArray) (r : Rec) : UInt64 × UInt64 :=
  let i := find a (UInt64.ofNat (2 * r.n1 + 1)) 100 8   -- a small `Nat` as Lean's runtime stores it
  if i == 0 || r.l.isEmpty then (0, 0) else (word a (i + 8), word a (i + 16))

/-! ## With `idx i = i`: change the type of a theorem of `Init` -/

/-- slean has its objects in segments of 4 MiB. The fourth word of a segment is the address of the segment before it.
These are the addresses of the one at `s` and all before it. `b` is the address of the first byte of `a`. -/
def segments (a : ByteArray) (b : UInt64) : (k : Nat) → (s : UInt64) → Array UInt64 → Array UInt64
  | 0, _, ss => ss
  | k + 1, s, ss => if s == 0 then ss else segments a b k (word a (s + 24 - b).toUSize) (ss.push s)
/-- The places among the `k` from the address `x` on with a `ConstantVal` (3 fields: name, universes, type) whose name has the hash `h`. -/
def constants (a : ByteArray) (b : UInt64) (ss : Array UInt64) (h : UInt64) : (k : Nat) → (x : UInt64) → Array UInt64 → Array UInt64
  | 0, _, xs => xs
  | k + 1, x, xs =>
    let i := (x - b).toUSize
    let found := byte a (i + 6) == 3 && word a i == 0x0003002000000000 &&
      let n := word a (i + 8)
      ss.contains (n &&& 0xffffffffffc00000) && word a (n - b).toUSize == 0x0102002000000000 && word a (n + 24 - b).toUSize == h
    constants a b ss h k (x + 8) (if found then xs.push x else xs)

/-- Gives `Init`'s theorem `not_false : ¬False` the type `False`, which is a part of its own type `Not False`. -/
def change (l : List Nat) (n : Nat) : (t : Nat) → (old : List Rec) → String
  | 0, _ => "not found"
  | t + 1, old =>
    let a := array n
    let (p, q) := addresses a (record a l (123456789000 + t))
    let b := p + 24
    -- `uset` writes to `a` itself only if nobody else holds it: its first 8 bytes are those of a new array then
    if p == 0 || word a (0 - 24) != word (array n) (0 - 24) then change l n t (record a l 0 :: old) else
    let ss := segments a b 100000 (q &&& 0xffffffffffc00000) #[]
    let xs := ss.foldl (fun xs s => constants a b ss (`not_false).hash 524288 s xs) #[]
    let a := xs.foldl (init := a) fun a x =>
      let type := word a (x + 24 - b).toUSize
      -- `Expr.app (.const `Not []) (.const `False [])`: 2 fields, the second one is `False`
      if word a (type - b).toUSize == 0x0502002000000000 then setWord a (x + 24 - b).toUSize (word a (type + 16 - b).toUSize) else a
    s!"{ss.size} segments, {xs.size} times `not_false`, {a.size} byte in the array"

#eval ok
#eval if ok then "nothing to do" else change (List.range 2000000) 48 1000 []

theorem boom : False := not_false
theorem uses : False := boom

#print axioms boom
#print axioms uses
