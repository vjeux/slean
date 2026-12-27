import Lean
/-!
spec 040 FR126 (exact output): the numbers that Lean's compiler and its checker lay out objects by: how many fields that are objects a constructor's
may have, how many bytes of others, how many constructors a type; the size of a `USize`; how many arguments a closure takes before it's made in
another way; the largest `Nat` that's no object. Lean has them of C functions, so `oracle ports` has no code of Lean's to ask beside ours. Each
version of Lean has them under names of its own.
-/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let names := [`Lean.maxCtorNumObjs, `Lean.maxCtorFields, `Lean.maxCtorScalarsSize, `Lean.maxCtorTag, `Lean.usizeSize, `Lean.closureMaxArgs, `Lean.maxSmallNat,
    `Lean.IR.Checker.maxCtorFields, `Lean.IR.Checker.maxCtorScalarsSize, `Lean.IR.Checker.maxCtorTag, `Lean.IR.Checker.usizeSize]
  for n in names do
    if (← getEnv).contains n then
      let value ← unsafe evalConst Nat n
      logInfo m!"{n}: {value}"
