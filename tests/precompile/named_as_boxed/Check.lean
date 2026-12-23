import Kept
import Shared

/-!
Each function of a precompiled library is the one that its name says, whether slean keeps the library in memory (`Kept`)
or links it (`Shared`): once or often, called by its name or through a closure.
-/

def often (f : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, x => x
  | n + 1, x => often f n ((f x).take 1)

def kept (n : Nat) : List (List Nat) :=
  [Kept.g [], Kept.g._boxed [], Kept.r n [], Kept.r._redArg._boxed n [], Kept.c, Kept.c._boxed]
def shared (n : Nat) : List (List Nat) :=
  [Shared.g [], Shared.g._boxed [], Shared.r n [], Shared.r._redArg._boxed n [], Shared.c, Shared.c._boxed]

theorem kept_right : kept 0 = [[1], [2], [1], [2], [1], [2]] := by native_decide
theorem shared_right : shared 0 = [[1], [2], [1], [2], [1], [2]] := by native_decide

example : (often Kept.g 3000 [], often Kept.g._boxed 3000 []) = ([1], [2]) := by native_decide
example : (often Shared.g 3000 [], often Shared.g._boxed 3000 []) = ([1], [2]) := by native_decide
example : (often (Kept.r 0) 3000 [], often (Shared.r 0) 3000 []) = ([1], [1]) := by native_decide

example : True := by
  fail_if_success have wrong : Shared.g [] = [2] := by native_decide
  fail_if_success have wrong : Shared.r 0 [] = [2] := by native_decide
  fail_if_success have wrong : Kept.g [] = [2] := by native_decide
  trivial
