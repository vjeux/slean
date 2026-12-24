/-!
A function with the name that Lean's compiler gives to the boxed version of another one (spec 015 FR10). Lean makes no
boxed version of `g`, which takes and returns objects it owns, so `g._boxed` is the file's own function and nothing else.
`g` runs often enough to be compiled, and is `g` still. Of `r`, which does not use one of its arguments, Lean makes
`r._redArg` without it, and no boxed version of that.
-/
@[noinline] def g (x : List Nat) : List Nat := 1 :: x
@[noinline] def g._boxed (x : List Nat) : List Nat := 2 :: x
def loop : Nat → List Nat → List Nat
  | 0, x => x
  | k + 1, x => loop k ((g x).take 1)
def loopBoxed : Nat → List Nat → List Nat
  | 0, x => x
  | k + 1, x => loopBoxed k ((g._boxed x).take 1)
#eval loop 5000 []
#eval (g [], g._boxed [], [[3]].map g, [[3]].map g._boxed)
#eval loopBoxed 5000 []
#eval (g [], g._boxed [], [[3]].map g, [[3]].map g._boxed)
theorem right : g [] = [1] := by native_decide
theorem right_boxed : g._boxed [] = [2] := by native_decide
example : True := by
  fail_if_success have wrong : g [] = [2] := by native_decide
  trivial

@[noinline] def r (_y : Nat) (x : List Nat) : List Nat := 1 :: x
@[noinline] def r._redArg._boxed (_y : Nat) (x : List Nat) : List Nat := 2 :: x
def loopR : Nat → List Nat → List Nat
  | 0, x => x
  | k + 1, x => loopR k ((r 0 x).take 1)
#eval loopR 5000 []
#eval (r 0 [], r._redArg._boxed 0 [], [[3]].map (r 0))
theorem right_r : r 0 [] = [1] := by native_decide
example : True := by
  fail_if_success have wrong : r 0 [] = [2] := by native_decide
  trivial

-- a version for another type, which has a `void` parameter where `p`'s own has an object
@[noinline] def p {α : Type} (x : α) (y z : List Nat) : List Nat × List α := ((3 :: y) ++ z, [x])
@[noinline] def p._redArg._boxed (x : ST.Internal.Void IO.RealWorld) (y z : List Nat) :
    List Nat × List (ST.Internal.Void IO.RealWorld) := p x y z
def oftenP (n : Nat) : Nat := Id.run do
  let mut s := 0
  for x in [0:n] do
    let r := p x [1] [2, x]
    s := s + r.1.headD 7 + r.1.length + r.2.length
  return s
#eval oftenP 5000
#eval p 5 [2] [3, 4]
