import Calls
open Lean
#eval show CoreM Unit from withoutModifyingEnv do
  for (f, k) in called.zipIdx do modifyEnv (IR.declMapExt.addEntry · (fn f (k + 1)))
  for n in callers do
    match (← getEnv).evalConst (Nat → Nat) {} n with
    | .ok f => IO.println s!"{n}: {f 0} {loop f 100000 0}"
    | .error e => IO.println s!"{n}: {e}"
