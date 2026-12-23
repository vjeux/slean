import Lean
open Lean Elab

/-!
A module with two IR declarations of one name, whose `.olean` file has them where Lean's sort leaves them, which isn't
stable (spec 023 FR76). A function `g` with a `void` parameter has a boxed version, which Lean's compiler makes under the
name `g._boxed`; a file may declare a function of that name too. And a function that is compiled again, with other code,
is declared again.
-/

namespace Pairs
@[noinline] def m1 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m1._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m2 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m2._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m3 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m3._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m4 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m4._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m5 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m5._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m6 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m6._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m7 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m7._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m8 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m8._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m9 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m9._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m10 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m10._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m11 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m11._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
@[noinline] def m12 (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := (xs ++ ys).reverse
@[noinline] def m12._boxed (xs : List Nat) (_w : Void IO.RealWorld) (ys : List Nat) : List Nat := xs ++ ys
end Pairs

namespace Again
@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def twice0 (n : Nat) : Nat := base n + 0
@[noinline] def twice1 (n : Nat) : Nat := base n + 1
@[noinline] def twice2 (n : Nat) : Nat := base n + 2
@[noinline] def twice3 (n : Nat) : Nat := base n + 3
@[noinline] def twice4 (n : Nat) : Nat := base n + 4
@[noinline] def twice5 (n : Nat) : Nat := base n + 5
@[noinline] def twice6 (n : Nat) : Nat := base n + 6
@[noinline] def twice7 (n : Nat) : Nat := base n + 7
@[noinline] def twice8 (n : Nat) : Nat := base n + 8
@[noinline] def twice9 (n : Nat) : Nat := base n + 9
run_cmd Command.liftCoreM do
  setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
  Lean.Compiler.compile #[``twice0]
  Lean.Compiler.compile #[``twice1]
  Lean.Compiler.compile #[``twice4]
  Lean.Compiler.compile #[``twice5]
  Lean.Compiler.compile #[``twice7]
#eval [twice0 5, twice1 5, twice2 5, twice3 5, twice4 5, twice5 5, twice6 5, twice7 5, twice8 5, twice9 5]
end Again
