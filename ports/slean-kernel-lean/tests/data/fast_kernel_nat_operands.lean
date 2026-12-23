-- spec 014 FR31: with LEAN_NAT_MAX_SIZE=9 (the test sets it), Lean's kernel refuses a power and a shift by the
-- sizes of their operands, however small the result is, but none whose base is 0 or 1 or whose exponent is 0.
import Lean
open Lean

def kwhnf (a : Name) : CoreM Unit := do
  match Kernel.whnf (← getEnv) {} (mkConst a) with
  | .ok r => IO.println s!"{a}: {r}"
  | .error e => IO.println s!"{a}: error: {← (e.toMessageData {}).toString}"

def power : Nat := 2 ^ 10
def power_one : Nat := 2 ^ 1
def power_zero : Nat := 2 ^ 0
def power_of_one : Nat := 1 ^ 100
def power_of_zero : Nat := 0 ^ 100
def shift : Nat := 3 <<< 9
def shift_seven : Nat := 3 <<< 7
def shift_of_zero : Nat := 0 <<< 100
def shift_right : Nat := 1000 >>> 3
def rest : Nat := 1000 % 7

#eval kwhnf `power
#eval kwhnf `power_one
#eval kwhnf `power_zero
#eval kwhnf `power_of_one
#eval kwhnf `power_of_zero
#eval kwhnf `shift
#eval kwhnf `shift_seven
#eval kwhnf `shift_of_zero
#eval kwhnf `shift_right
#eval kwhnf `rest
