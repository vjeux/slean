-- #45, the reporter's file: a constructor whose only field is a `Void`, which holds nothing at run time, is a scalar of a
-- type that Lean's compiler calls `obj`. Compiled code went by the type, took it for the other constructor, and `False`
-- needed no axiom.
/-! slean 1.10.0's just-in-time compiler takes one constructor for another one. The only field of `T.a` has type `Void Unit`, which has
no content at run time. So a `T.a` is a scalar there, but the compiled `match` in `isA` expects an object with a tag and goes to `T.b`. -/

/-- `Void Unit`, whose `Void` is called `ST.Internal.Void` in Lean 4.37.0. -/
abbrev Nothing : Type := by first | exact Void Unit | exact ST.Internal.Void Unit
def nothing : Nothing := by first | exact Void.mk () | exact ST.Internal.Void.mk ()

inductive T where
  | a (x : Nothing)
  | b (n : Nat)
structure P where
  x : T
  n : Nat
def p : P := ⟨.a nothing, 5⟩
@[noinline] def isA (p : P) : Bool := match p.x with
  | .a _ => true
  | .b _ => false
/-- Calls `isA p` `n` times, so that `isA` gets compiled, and returns the last result. -/
@[noinline] def loop (p : P) : Nat → Bool → Bool
  | 0, r => r
  | n + 1, _ => loop p n (isA p)
theorem loop_p (n : Nat) : loop p n true = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Is `p.x` a `T.a`? `true` by `ok_eq`; slean computes `false`. -/
def ok : Bool := loop p 100000 true
theorem ok_eq : ok = true := loop_p 100000

/-! ## An array index that is 0 by proof -/

/-- 0 by `idx_eq`; slean computes `i`. -/
@[noinline] def idx (i : USize) : USize := if ok then 0 else i
theorem idx_eq (i : USize) : idx i = 0 := by unfold idx; rw [ok_eq]; rfl
theorem idx_lt (a : ByteArray) (h : 0 < a.size) (i : USize) : (idx i).toNat < a.size := by rw [idx_eq]; exact h

/-- Reads byte `i`, counted from the array's first. By `idx_eq` it reads byte 0. -/
@[noinline] def byte (a : ByteArray) (i : USize) : UInt8 := if h : 0 < a.size then a.uget (idx i) (idx_lt a h i) else 0
/-- Writes byte `i`. By `idx_eq` it writes byte 0. -/
@[noinline] def setByte (a : ByteArray) (i : USize) (v : UInt8) : ByteArray := if h : 0 < a.size then a.uset (idx i) v (idx_lt a h i) else a
/-- The 8 bytes from `i` on, as a number. -/
@[noinline] def word (a : ByteArray) (i : USize) : UInt64 :=
  let b (k : USize) (shift : UInt64) := (byte a (i + k)).toUInt64 <<< shift
  b 0 0 ||| b 1 8 ||| b 2 16 ||| b 3 24 ||| b 4 32 ||| b 5 40 ||| b 6 48 ||| b 7 56

/-! ## A string and a true statement about it -/

def pair (x : String) (h : x ≠ "baaaaaaaaaaaaaaa") : { _y : String // x ≠ "baaaaaaaaaaaaaaa" } := ⟨x, h⟩
/-- Its type, `{ _y // "aaaaaaaaaaaaaaaa" ≠ "baaaaaaaaaaaaaaa" }`, and its compiled code share one string object. -/
def c := pair "aaaaaaaaaaaaaaaa" (by decide)

/-! ## With `idx i = i`: change one letter of that string -/

/-- An array of one byte with room for `n`. For 48 its object is as large as a `Rec`, so slean puts them side by side. -/
@[noinline] def array (n : Nat) : ByteArray := (ByteArray.emptyWithCapacity n).push 0
structure Rec where (a1 a2 a3 a4 a5 a6 : ByteArray) (s : String) (tag : UInt64)
/-- An object that holds the address of `a` six times, the address of `s`, and a number of its own. -/
@[noinline] def record (a : ByteArray) (s : String) (tag : UInt64) : Rec := ⟨a, a, a, a, a, a, s, tag⟩
/-- Looks for the `Rec` with number `tag` from byte `i` on, `n` times 8 bytes far: the addresses of `a` and of the string, or 0.
The number tells it from the records of earlier tries, which hold other arrays. -/
def search (a : ByteArray) (tag : UInt64) (i : USize) : Nat → UInt64 × UInt64
  | 0 => (0, 0)
  | n + 1 =>
    let p := word a i
    if p > 0xffffffff && word a (i + 8) == p && word a (i + 16) == p && word a (i + 24) == p && word a (i + 32) == p
        && word a (i + 40) == p && word a (i + 56) == tag
    then (p, word a (i + 48)) else search a tag (i + 8) n
/-- The test of `r.s` comes last, so that `r` still exists during the search. -/
@[noinline] def look (a : ByteArray) (r : Rec) : UInt64 × UInt64 :=
  let found := search a r.tag 0 50
  if r.s.isEmpty then (0, 0) else found

/-- Changes the first "a" of `s` to "b". `old` keeps the records of earlier tries, so that each try gets other memory. -/
def change (s : String) (n : Nat) : Nat → List Rec → String
  | 0, _ => "not found, nothing changed"
  | t + 1, old =>
    let a := array n
    let tag := 0x1234567800000000 + t.toUInt64
    let (p, q) := look a (record a s tag)
    -- the bytes of an array begin 24 after its address, those of a string 32 after its address
    let i := (q + 32 - (p + 24)).toUSize
    -- Before the only write: is it the string (its size with the final 0, its first 8 letters), and does nobody else hold `a`
    -- (its header is that of a new array)? Otherwise `uset` would write to a copy.
    if p != 0 && word a (i - 24) == 17 && word a i == 0x6161616161616161 && word a (0 - 24) == word (array n) (0 - 24)
    then "first letter now " ++ toString (Char.ofNat (byte (setByte a i 98) i).toNat)
    else change s n t (record a s 0 :: old)

#eval ok
#eval if ok then "nothing to do" else change c.1 48 1000 []

/-! ## The type of `c` is another one now -/

#check c
theorem boom : False := c.2 rfl
theorem uses : False := boom

#print axioms boom
#print axioms uses
#print axioms idx_lt
#print axioms change
