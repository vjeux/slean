/-!
Closures over a function that the file declares under the name of a boxed version, beside the `f` and the `g` that Lean's
compiler makes one for (spec 015 FR10, FR75). A closure's code takes an object for each parameter, and more than 16 of them
as one array. Compiled code of `f._boxed` hasn't got its `void` parameter, that of `h._boxed` takes a number in a register, and
that of `g._boxed` takes the array.
-/
@[noinline] def app (k : List Nat → List Nat) (x : List Nat) : List Nat := k x

@[noinline] def f (_w : Void IO.RealWorld) (x : List Nat) : List Nat := 1 :: x
@[noinline] def f._boxed (_w : Void IO.RealWorld) (x : List Nat) : List Nat := 2 :: x
def often : Nat → Void IO.RealWorld → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, _ => often n w (app (f w) [7])
#eval show BaseIO (List (List Nat)) from fun w => ⟨[often 1 w [], often 5000 w [], often 1 w []], w⟩

@[noinline] def g (_w : Void IO.RealWorld) (a b c d e f h i j k l m n o p x : List Nat) : List Nat :=
  a ++ b ++ c ++ d ++ e ++ f ++ h ++ i ++ j ++ k ++ l ++ m ++ n ++ o ++ p ++ x
@[noinline] def g._boxed (_w : Void IO.RealWorld) (a b c d e f h i j k l m n o p x : List Nat) : List Nat :=
  x ++ p ++ o ++ n ++ m ++ l ++ k ++ j ++ i ++ h ++ f ++ e ++ d ++ c ++ b ++ a
def oftenG : Nat → Void IO.RealWorld → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, _ => oftenG n w (app (g w [1] [2] [3] [4] [5] [6] [7] [8] [9] [10] [11] [12] [13] [14] [15]) [16])
#eval show BaseIO (List (List Nat)) from fun w => ⟨[oftenG 1 w [], oftenG 5000 w [], oftenG 1 w []], w⟩

@[noinline] def h (n : UInt8) (x : List Nat) : List Nat := n.toNat :: x
@[noinline] def h._boxed (n : UInt8) (x : List Nat) : List Nat := (n.toNat + 100) :: x
def oftenH : Nat → UInt8 → List Nat → List Nat
  | 0, _, r => r
  | k + 1, n, _ => oftenH k n (app (h n) [7])
#eval [oftenH 1 3 [], oftenH 5000 3 [], oftenH 1 3 []]
