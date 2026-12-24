import Lean
/-! spec 010 FR87: a term's literal and a projection's index are printed by the kernel's printer with their sign, as in stock
Lean, where `unsafe` code made them of an integer below zero. -/
open Lean

unsafe def belowImpl (n : Nat) : Nat := unsafeCast (-(n : Int))
/-- `-n` where a natural number is asked for. -/
@[implemented_by belowImpl, noinline] opaque below (n : Nat) : Nat

#eval [2 ^ 31 + 5, 2 ^ 64, 2 ^ 70 + 5].map fun n =>
  ((Expr.lit (.natVal (below n))).dbgToString, (Expr.lit (.natVal n)).dbgToString)
#eval [2 ^ 31 + 5, 2 ^ 64, 2 ^ 64 - 1, 9999].map fun n => (mkProj `Prod n (.lit (.natVal 1))).dbgToString
