-- spec 014 FR29, FR31: with LEAN_NAT_MAX_SIZE=16 (the test sets it), the numerals a reduction
-- computes are bounded as Lean's kernel bounds them, with its messages, and a numeral past a
-- machine word is given back (Lean's tests/elab/nat_size_limit.lean).
import Lean
open Lean

def kwhnf (a : Name) : CoreM Unit := do
  match Kernel.whnf (← getEnv) {} (mkConst a) with
  | .ok r => IO.println (toString r)
  | .error e => IO.println s!"error: {← (e.toMessageData {}).toString}"

def a : Nat := 18446744073709551616
def mulOk : Nat := 4294967296 * 4294967296
def mulBig : Nat := a * a
def powBig : Nat := 2 ^ 100
def powHugeExp : Nat := 2 ^ 4294967296
def shiftBig : Nat := 1 <<< 200

#eval kwhnf `mulOk
#eval kwhnf `mulBig
#eval kwhnf `powBig
#eval kwhnf `powHugeExp
#eval kwhnf `shiftBig
