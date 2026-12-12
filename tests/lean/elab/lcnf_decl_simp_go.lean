import Lean

/-!
spec 002 FR16: Simp's Decl.simp.go (the simplification loop) called from Lean through
`evalConst`: a declaration `fun x => let y := x; return y` is simplified to `return x`.
-/

open Lean Compiler LCNF

def nat : Expr := .const ``Nat []

partial def describe (bound : List (FVarId × Name)) : Code .pure → String
  | .let d k => s!"let {d.binderName}; {describe ((d.fvarId, d.binderName) :: bound) k}"
  | .return f => s!"return {(bound.lookup f).getD `unbound}"
  | _ => "other"

#eval show CoreM Unit from do
  let go ← unsafe evalConst (Decl .pure → Simp.Config → CompilerM (Decl .pure)) (mkPrivateNameCore `Lean.Compiler.LCNF.Simp `Lean.Compiler.LCNF.Decl.simp.go)
  let r ← (do
    let x ← mkParam `x nat false
    let y ← mkLetDecl `y nat (.fvar x.fvarId #[] : LetValue .pure)
    let d : Decl .pure := { (default : Decl .pure) with name := `myDecl, params := #[x], type := nat, value := .code (.let y (.return y.fvarId)) }
    let d' ← go d {}
    return match d'.value with
      | .code c => describe [(x.fvarId, x.binderName)] c
      | _ => "extern" : CompilerM _).run
  IO.println s!"Decl.simp.go: {r}"
