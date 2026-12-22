-- skip-leanchecker
-- Dec 14 audit C4: huge Name.num (>= 2^64) must not alias small Name.num
import Lean
open Lean

def hugeNumName : Name := Name.num `C4 (2 ^ 65)
def zeroNumName : Name := Name.num `C4 0

#eval do
  if hugeNumName == zeroNumName then
    throw (IO.userError "UNSOUND: huge Name.num aliased 0")
