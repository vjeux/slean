/-!
Functions with the name of a boxed version that Lean's compiler makes too (spec 015 FR10, FR75): `g` and `h` take a
scalar, so Lean makes `g._boxed` and `h._boxed`, and the file declares its own under the same names. Each call is of the
function that its name says, compiled just in time or not.
-/
@[noinline] def g (x : UInt8) : UInt8 := x + 1
def g._boxed (_ : Nat) : Nat := 50
@[noinline] def loop (n : Nat) (x : UInt8) : UInt8 := match n with | 0 => x | k + 1 => loop k (g x)
#eval loop 5000 1
#eval (g 1, [1, 2].map g, g._boxed 3)
theorem right : g 1 = 2 := by native_decide
example : True := by
  fail_if_success have wrong : g 1 ≠ 2 := by native_decide
  trivial

@[noinline] def h (x : UInt8) : UInt8 := x + 1
@[noinline] def h._boxed (x : UInt8) : UInt8 := x + 100
@[noinline] def own (x : UInt8) : UInt8 := h._boxed x
@[noinline] def loopO (n : Nat) (x : UInt8) : UInt8 := match n with | 0 => x | k + 1 => loopO k (h._boxed x)
@[noinline] def loopH (n : Nat) (x : UInt8) : UInt8 := match n with | 0 => x | k + 1 => loopH k (h x)
@[noinline] def closes (l : List UInt8) : List UInt8 := l.map h._boxed
@[noinline] def closesH (l : List UInt8) : List UInt8 := l.map h
#eval (own 1, h 1)
#eval (loopO 5000 0, loopH 5000 0)
#eval (closes [1], closesH [1], h 1, h._boxed 1)
