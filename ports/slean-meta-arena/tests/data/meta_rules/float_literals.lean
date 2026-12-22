import Lean

/-!
From v4.37.0 on, `Meta` compares two `Float` or `Float32` literals by their values (`isDefEqFloatLit` of
src/Lean/Meta/ExprDefEq.lean). Before, it unfolded both, and gave up on most that are no whole numbers.
-/

open Lean Meta Elab Command Term

/-- Whether `a` and `b` are definitionally equal at `reducible` and at `default` transparency. -/
def ask (what : String) (a b : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let a ← instantiateMVars (← a)
  let b ← instantiateMVars (← b)
  let answer (tr : TransparencyMode) : MetaM String := withoutModifyingState do
    tryCatchRuntimeEx
      (withTransparency tr <| withCurrHeartbeats <|
        withTheReader Core.Context ({ · with maxHeartbeats := 1000 * 1000 }) do
          return if (← isDefEq a b) then "equal" else "different")
      fun _ => return "given up"
  IO.println s!"{what}: {← answer .reducible}, {← answer .default}"

#eval ask "5 and 5.0" (do elabTerm (← `((5 : Float))) none) (do elabTerm (← `((5.0 : Float))) none)
#eval ask "0.1 and 0.10" (do elabTerm (← `((0.1 : Float))) none) (do elabTerm (← `((0.10 : Float))) none)
#eval ask "0.1 and 0.2" (do elabTerm (← `((0.1 : Float))) none) (do elabTerm (← `((0.2 : Float))) none)
#eval ask "-0.5 and -0.50" (do elabTerm (← `((-0.5 : Float32))) none) (do elabTerm (← `((-0.50 : Float32))) none)
#eval ask "0.0 and -0.0" (do elabTerm (← `((0.0 : Float))) none) (do elabTerm (← `((-0.0 : Float))) none)
#eval ask "1e300 and 1e300" (do elabTerm (← `((1e300 : Float))) none) (do elabTerm (← `((10e299 : Float))) none)
