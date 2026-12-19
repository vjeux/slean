import Lean
open Lean Meta

/-! `forallTelescopeReducing`'s default `whnfType := false`: the body handed to the continuation
is the unreduced one. FunInfo's `isDecInst` sees `MyDec p`, not `Decidable p`. -/

abbrev MyDec (p : Prop) := Decidable p

def f (p : Prop) [MyDec p] : Nat := 0
def g (p : Prop) [Decidable p] : Nat := 0

#eval show MetaM Unit from do
  let i ← getFunInfo (mkConst ``f)
  IO.println s!"{i.paramInfo.map (·.isDecInst)}"
  let i ← getFunInfo (mkConst ``g)
  IO.println s!"{i.paramInfo.map (·.isDecInst)}"
