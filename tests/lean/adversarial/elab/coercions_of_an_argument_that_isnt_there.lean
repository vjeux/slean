import Lean
/-!
spec 023 FR1, spec 040 FR92: how a term is shown whose function is registered as a coercion with the number of an argument that
isn't there. `mutant-fuzz` made such a file of Lean's own `coe.lean`, by a larger number. Lean's `withNaryArg` takes `args[argIdx]!`,
which reports a panic and gives the default expression; slean showed the last argument, and said nothing.
-/

structure Wrapped where
  typ : Type

structure Fn where
  fn : Nat → Nat

structure Val where
  val : Nat

#eval Lean.Meta.registerCoercion ``Wrapped.typ (some ⟨1, 7, .coeSort⟩)
#eval Lean.Meta.registerCoercion ``Fn.fn (some ⟨1, 1, .coeFun⟩)
#eval Lean.Meta.registerCoercion ``Val.val (some ⟨1, 18446744073709551616, .coe⟩)

variable (t : Wrapped) (f : Fn) (g : Nat → Fn) (n : Val)

#check t.typ
#check f.fn
#check f.fn 2
#check (g 1).fn 2
#check n.val

set_option pp.coercions.types true in
#check n.val

set_option pp.tagAppFns true in
#check f.fn 2

set_option pp.coercions false in
#check t.typ

/-! A user's own delaborator, with an argument's number that is there and one that isn't. -/

open Lean PrettyPrinter Delaborator SubExpr in
@[app_delab Nat.gcd] def showGcd : Delab := do
  `(gcd of $(← withNaryArg 1 delab) and $(← withNaryArg 2 delab))

#check Nat.gcd 1 2
