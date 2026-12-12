import Lean
/-!
spec 021 FR16: the monad-generic `evalConst` and `evalConstCheck` (src/Lean/MonadEnv.lean), as
interpreted code calls them with `CoreM`'s instances: a constant's value, `checkMeta` honoured, an
unknown constant or an unexpected type thrown as the environment's error message.
-/
open Lean

def myNat : Nat := 42
def myStr : String := "hello"

#eval show CoreM Unit from do
  IO.println (← unsafe evalConst Nat ``myNat)
  IO.println (← unsafe evalConst String ``myStr (checkMeta := false))
  try
    let _ ← unsafe evalConst Nat `noSuchConst
  catch e => IO.println (← e.toMessageData.toString)
  IO.println (← unsafe evalConstCheck Nat ``Nat ``myNat)
  try
    let _ ← unsafe evalConstCheck String ``String ``myNat
  catch e => IO.println (← e.toMessageData.toString)
  try
    let _ ← unsafe evalConstCheck Nat ``Nat `noSuchConst
  catch e => IO.println (← e.toMessageData.toString)
