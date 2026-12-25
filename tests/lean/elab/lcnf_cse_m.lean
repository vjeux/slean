import Lean

/-!
spec 002 FR16: CSE's `CSE.M` functions called from Lean with Lean's state: addEntry, inside and
outside withNewScope (the scoped entry is gone afterwards); replaceLet (the declaration erased,
its variable substituted, read back through getSubst); and the private Code.cse.go through
`evalConst`, which replaces a repeated pure `let` value by the first variable.
spec 023 FR122: also where the two have different types that are one once types are gone, `UInt32` and `Char`.
-/

open Lean Compiler LCNF CSE

def nat : Expr := .const ``Nat []
def zero : LetValue .pure := .const ``Nat.zero [] #[]

partial def describe (bound : List (FVarId × Name) := []) : Code .pure → String
  | .let d k => s!"let {d.binderName}; {describe ((d.fvarId, d.binderName) :: bound) k}"
  | .return f => s!"return {(bound.lookup f).getD `unbound}"
  | _ => "other"

#eval show CoreM Unit from do
  let go ← unsafe evalConst (Bool → Code .pure → CSE.M (Code .pure)) (mkPrivateNameCore `Lean.Compiler.LCNF.CSE `Lean.Compiler.LCNF.Code.cse.go)
  let r ← (do
    let a ← mkLetDecl `a nat zero
    let b ← mkLetDecl `b nat zero
    let ((), s₁) ← StateRefT'.run (do
        addEntry (.const ``Nat.zero []) a.fvarId
        withNewScope (addEntry (.const ``Nat.succ []) b.fvarId)) ({} : State)
    let zeroFound := s₁.map.find? (.const ``Nat.zero []) == some a.fvarId
    let succGone := (s₁.map.find? (.const ``Nat.succ [])).isNone
    let (subst, _) ← StateRefT'.run (do replaceLet b a.fvarId; CSE.getSubst) s₁
    let substituted := match subst[b.fvarId]? with
      | some (.fvar f) => f == a.fvarId
      | _ => false
    let bErased := (← findLetDecl? (pu := .pure) b.fvarId).isNone
    let x ← mkLetDecl `x nat zero
    let y ← mkLetDecl `y nat zero
    let (code, _) ← StateRefT'.run (go false (.let x (.let y (.return y.fvarId)))) ({} : State)
    let number : LetValue .pure := .lit (.uint32 48)
    let asWord ← mkLetDecl `asWord (.const ``UInt32 []) number
    let asChar ← mkLetDecl `asChar (.const ``Char []) number
    let (ofTwoTypes, _) ← StateRefT'.run (go false (.let asWord (.let asChar (.return asChar.fvarId)))) ({} : State)
    return (zeroFound, succGone, substituted, bErased, describe [] code, describe [] ofTwoTypes) : CompilerM _).run
  IO.println s!"addEntry/withNewScope: {r.1} {r.2.1}"
  IO.println s!"replaceLet: substituted {r.2.2.1}, erased {r.2.2.2.1}"
  IO.println s!"Code.cse.go: {r.2.2.2.2.1}"
  IO.println s!"Code.cse.go, one number at two types: {r.2.2.2.2.2}"
