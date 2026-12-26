import Lean
/-!
spec 023 FR130: whether another module's copy of a function is right for a call is found out with the call's own copies. The file's limit of
rounds isn't for that: `logInfo` in `MetaM` takes the library's copy here, and there's no error.
-/
set_option compiler.maxRecSpecialize 1
open Lean Meta

class Bar (n : Nat) where

def synthBar (n : Expr) : MetaM Unit :=
  withOptions (·.setBool `trace.Meta.synthInstance.cache true) do
    logInfo m!"{← synthInstance? (mkApp (mkConst ``Bar) n)}"

/-- A character: Lean's compiler writes its number down in some versions, and the library's copy is right all the same. -/
def spaces (n : Nat) : String := "".pushn ' ' n
#eval spaces 3 ++ "."
