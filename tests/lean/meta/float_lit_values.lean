import Lean
open Lean Meta Elab Term

/-! getFloatValue?, getFloat32Value? and isLitValue against Lean: scientific and natural-number
literals of Float and Float32, their negations, a non-literal, and isLitValue over several
literal kinds. -/

def elabE (stx : TermElabM Syntax) : TermElabM Expr := do
  let e ← elabTerm (← stx) none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

#eval show TermElabM Unit from do
  for t in [← `((1.5 : Float)), ← `((2 : Float)), ← `((-0.25 : Float)), ← `((3.0e2 : Float32)),
            ← `((-7 : Float32)), ← `((5 : Nat)), ← `((-3 : Int)), ← `("s"), ← `('c'), ← `((2 : UInt8)),
            ← `(Nat.succ 1)] do
    let e ← elabE (pure t)
    IO.println s!"{← ppExpr e}: float={← getFloatValue? e} float32={← getFloat32Value? e} lit={← isLitValue e}"
