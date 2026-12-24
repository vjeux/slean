/-!
Adversarial IR test (spec 046 FR11): constants with a body that an initializer sets to something else, read where a program's
order counts: by closed terms, which Lean's compiler takes out of functions and computes once, and by a constant that is
computed as the program starts. And constants of the unboxed types, whose code reads them without an object. An executable has
to print the same as the one that Lean's C makes. (tests/soundness/packages/library_constants has the same in a library.)
-/

def mkNumber : IO Nat := return 9
@[noinline] opaque number : Nat := 5
attribute [init mkNumber] number
@[noinline] def twice (n : Nat) : Nat := n * 2
/-- `twice number` is a closed term. -/
@[noinline] def withClosed (k : Nat) : Nat := k + twice number
@[noinline] def closedList (k : Nat) : List Nat := k :: [number, twice number, twice (twice number)]
@[noinline] def closedText (k : Nat) : String := s!"{k}" ++ toString (twice number) ++ "!"
def afterIt : Nat := twice number + 1
@[noinline] def readsAfter (k : Nat) : Nat := k + afterIt

def mkWord : IO UInt64 := return 0xfedcba9876543210
@[noinline] opaque word : UInt64 := 3
attribute [init mkWord] word
def mkHalf : IO Float := return 2.5
@[noinline] opaque aHalf : Float := 1.0
attribute [init mkHalf] aHalf
def mkFlag : IO Bool := return true
@[noinline] opaque aFlag : Bool := false
attribute [init mkFlag] aFlag
def mkByte : IO UInt8 := return 200
@[noinline] opaque aByte : UInt8 := 7
attribute [init mkByte] aByte
def mkLetter : IO Char := return 'q'
@[noinline] opaque aLetter : Char := 'a'
attribute [init mkLetter] aLetter
def mkSmall : IO Float32 := return 0.25
@[noinline] opaque small : Float32 := 8.0
attribute [init mkSmall] small
def mkSize : IO USize := return 12345678
@[noinline] opaque size : USize := 1
attribute [init mkSize] size

@[noinline] def mix (w : UInt64) (h : Float) : UInt64 := w ^^^ h.toUInt64
@[noinline] def wordPlus (n : UInt64) : UInt64 := word + n
@[noinline] def halfOf (x : Float) : Float := aHalf * x
@[noinline] def flagOr (b : Bool) : Bool := if aFlag then !b else b
@[noinline] def scalars (n : Nat) : String :=
  s!"{word + n.toUInt64} {aHalf + n.toFloat} {aFlag} {aFlag && n == 0} {aByte + n.toUInt8} {aLetter} {small} " ++
  s!"{size + n.toUSize}"
/-- Closed terms of unboxed types. -/
@[noinline] def closedScalars (n : UInt64) : UInt64 × Float × Bool := (n + mix word aHalf, aHalf * 4 + 1, !aFlag)

/-- What all of it says for `n`. -/
@[noinline] def all (n : Nat) : String :=
  s!"{number + n} {withClosed n} {closedList n} {closedText n} {afterIt} {readsAfter n} | {wordPlus n.toUInt64} " ++
  s!"{halfOf n.toFloat} {flagOr (n == 1)} {scalars n} {closedScalars n.toUInt64}"

@[noinline] def own (k : Nat) : Nat := number + k + twice number
@[noinline] def ownFlag (k : Nat) : Nat := if aFlag then k + 1 else k
@[noinline] def ownWord (k : UInt64) : UInt64 := word + k
@[noinline] def ownHalf (x : Float) : Float := aHalf * x + aHalf
def ten : IO Nat := return 10
@[noinline] opaque mine : Nat := 6
attribute [init ten] mine
@[noinline] def withMine (k : Nat) : Nat := k + twice (mine + number)
def main (args : List String) : IO Unit := do
  let k := args.length
  IO.println (all k)
  IO.println (all (k + 1))
  IO.println s!"{own k} {ownFlag k} {ownWord k.toUInt64} {ownHalf (k + 2).toFloat} {mine} {withMine k}"
