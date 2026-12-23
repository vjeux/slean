import Lean
open Lean
set_option linter.all false

/-! A value against a structure's constructor applied to one argument more than it takes, which no checked term
holds, but a program may ask about (`Kernel.isDefEq`): Lean v4.37 infers both types before it counts the
arguments, and refuses the question; Lean up to v4.36 counts them first (`try_eta_struct_core`,
src/kernel/type_checker.cpp), and answers unless something else asks for the type. -/

structure Pair where
  first : Nat
  second : Nat
structure Alone where
  only : Nat
axiom pair : Pair
axiom alone : Alone
axiom number : Nat

run_meta do
  let num (n : Nat) := mkRawNatLit n
  let of (c : Name) (args : List Expr) := mkAppN (mkConst c) args.toArray
  let ask (a b : Expr) : MetaM String := do
    match Kernel.isDefEq (← getEnv) {} a b with
    | .ok true => return "equal"
    | .ok false => return "different"
    | .error (.funExpected _ _ e) => return s!"{e} is no function's application"
    | .error _ => return "another error"
  let both (what : String) (a b : Expr) := do IO.println s!"{what}: {← ask a b}; {← ask b a}"
  let (pair, alone, number) := (mkConst ``pair, mkConst ``alone, mkConst ``number)
  let long := of ``Pair.mk [num 1, num 2, num 3]
  both "a pair" pair long
  both "a value of another structure" alone long
  both "a number" number long
  both "one with as many as it takes" (of ``Pair.mk [num 1, num 2]) long
  both "one with fewer" (of ``Pair.mk [num 1]) long
  both "another structure's" (of ``Alone.mk [num 1, num 2]) long
  both "the same with another argument" (of ``Pair.mk [num 1, num 2, num 4]) long
