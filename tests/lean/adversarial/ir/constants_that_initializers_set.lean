/-!
Adversarial IR test (spec 006 FR16, spec 046 FR3, FR7 and FR11): constants with a body that an initializer sets to
something else (`attribute [init f] c` after the definition): a small number, an integer, a closure, constructors that a
function returns, a list, unboxed numbers. Lean's compiler goes by the body where it takes branches out (`aFlag` is
`false` below, and `sum` has no case for a `Shape.two`, which neither body is), and by what the initializer made wherever its
IR still reads the constant. An executable has to print the same as the one that Lean's C makes. So nothing asks `sum` for
the two constants' values: Lean's C takes them for a `Shape.one` there, and slean's program ends (DIFFERENCES.md, "incomplete
case"; tests/soundness/packages/precompiled_library, `LeftOut`). `lean` alone can't read such a constant in the module that
declares it.
-/

set_option compiler.extract_closed false

inductive Shape where
  | none
  | one (x : Nat)
  | two (x y : Nat)

structure Fn where
  apply : Nat → Nat

def mkNat : IO Nat := pure 9
@[noinline] def aNat : Nat := 5
attribute [init mkNat] aNat
def mkInt : IO Int := pure (-9)
@[noinline] def anInt : Int := Int.ofNat 5
attribute [init mkInt] anInt
def mkFn : IO Fn := pure ⟨(· * 100)⟩
@[noinline] def aFn : Fn := ⟨Nat.succ⟩
attribute [init mkFn] aFn
def mkShape : IO Shape := pure (.two 5 6)
@[noinline] def aShape : Shape := .one 1
attribute [init mkShape] aShape
def mkNone : IO Shape := pure (.two 7 8)
@[noinline] def aNone : Shape := .none
attribute [init mkNone] aNone
def mkList : IO (List Nat) := pure [4, 5, 6]
@[noinline] def aList : List Nat := [1]
attribute [init mkList] aList
def mkFlag : IO Bool := pure true
@[noinline] def aFlag : Bool := false
attribute [init mkFlag] aFlag
def mkWord : IO UInt64 := pure 77
@[noinline] def aWord : UInt64 := 3
attribute [init mkWord] aWord

/-- Two reads of one constant in a function: both see the same. -/
@[noinline] def orFive (k : Nat) : Nat := if aNat == 5 then k else aNat + k
@[noinline] def intOr (k : Int) : Int := if anInt == 5 then k else anInt + k
@[noinline] def called (k : Nat) : Nat := aFn.apply k + 1
@[noinline] def each (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: each f xs
@[noinline] def eachOf (l : List Nat) : List Nat := each aFn.apply l

@[noinline] def turn (k : Nat) (l : List Nat) : List Nat := (k :: l).reverse
/-- Long enough to stay a function of its own, which returns a constructor. -/
@[noinline] def shapeOf (s : Shape) (k : Nat) (l : List Nat) : Shape :=
  if k == 0 then s else
    let l := turn k l; let l := turn (k + 1) l; let l := turn (k + 2) l; let l := turn (k + 3) l
    let l := turn (k + 4) l; let l := turn (k + 5) l; let l := turn (k + 6) l; let l := turn (k + 7) l
    .one l.length
@[noinline] def shapeAt (k : Nat) (l : List Nat) : Shape :=
  if k == 0 then aShape else if k == 1 then aNone else
    let l := turn k l; let l := turn (k + 1) l; let l := turn (k + 2) l; let l := turn (k + 3) l
    let l := turn (k + 4) l; let l := turn (k + 5) l; let l := turn (k + 6) l; let l := turn (k + 7) l
    let l := turn (k + 8) l; let l := turn (k + 9) l; let l := turn (k + 10) l; let l := turn (k + 11) l
    .one l.length
@[noinline] def sum (k : Nat) : Nat := match shapeAt k [] with
  | .none => 1
  | .one x => 10 + x
  | .two x y => 100 + x * 10 + y
@[noinline] def kept (k : Nat) : List Shape := [shapeAt k [], shapeAt (k + 1) [], shapeAt (k + 2) [], shapeOf aNone k []]
def toText : Shape → String
  | .none => "none"
  | .one x => s!"one {x}"
  | .two x y => s!"two {x} {y}"

def main (args : List String) : IO Unit := do
  let k := args.length
  IO.println s!"{orFive k} {intOr k} {aFlag} {aWord} {aList.map (· + k)}"
  IO.println s!"{called (k + 2)} {eachOf [1, 2, 3]}"
  (← IO.getStdout).flush
  IO.println s!"{sum (k + 2)} {sum (k + 3)} {(kept k).map toText}"
