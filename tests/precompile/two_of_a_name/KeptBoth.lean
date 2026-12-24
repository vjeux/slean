/-! Functions, and beside each another one under the name that Lean's compiler gives to one that it makes for it. -/
namespace KeptBoth
@[noinline] def app (f : UInt8 → UInt8) (n : UInt8) : UInt8 := f n

@[noinline] def r (n : Nat) (_unused : Nat) : Nat := n + 1
def r._redArg (n : Nat) : Nat := n + 100
def callsR (n : Nat) : Nat := r n 1
def callsItsName (n : Nat) : Nat := r._redArg n

@[noinline] def b (n : UInt8) : UInt8 := n + 1
def b._boxed (n : UInt8) : UInt8 := n + 100
def callsB (n : UInt8) : UInt8 := b n
def closesOverB (n : UInt8) : UInt8 := app b n

@[noinline] def fs : List (Nat → Nat) := [fun x => x + 7]
def fs._lam_0 (x : Nat) : Nat := x + 100
def callsFs (n : Nat) : List Nat := fs.map (· n)

@[noinline] def word (n : Nat) : String := if n = 0 then "zero" else "some"
def word._closed_0 : String := "not zero"
def callsWord (n : Nat) : String := word n

@[noinline] def s (xs : List Nat) : List Nat := xs.map (· + 1)
def List.mapTR.loop._at_.KeptBoth.s.spec_0 (_ _ : List Nat) : List Nat := [666]
def callsS (n : Nat) : List Nat := s [n]

/-! A closure's code takes more than 16 arguments as one array, and none has a `void` one. -/
@[noinline] def g (a b c d e f h i j k l m n o p q r : List Nat) : List Nat :=
  (a ++ b ++ c ++ d ++ e ++ f ++ h ++ i ++ j ++ k ++ l ++ m ++ n ++ o ++ p ++ q ++ r).reverse
@[noinline] def g._boxed (a b c d e f h i j k l m n o p q r : List Nat) : List Nat :=
  a ++ r ++ b ++ c ++ d ++ e ++ f ++ h ++ i ++ j ++ k ++ l ++ m ++ n ++ o ++ p ++ q
def often (n : Nat) : Nat := Id.run do
  let mut s := 0
  for x in [0:n] do
    let r := g [x] [1] [2] [3] [4] [5] [6] [7] [8] [9] [10] [11] [12] [13] [14] [15] [16, x]
    s := s + r.headD 7 + r.length
  return s

def clear (n : Nat) : Nat := n * 2
end KeptBoth
