import Lean

/-!
spec 002 FR16: Simp.JpCases' collectJpCasesInfo and JpCasesInfoMap.isCandidate called from Lean.
A join point that cases on its parameter after one `let` is jumped to with a constructor value:
the map has the join point's parameter index and the constructor's name, and is a candidate; an
empty map is not.
-/

open Lean Compiler LCNF Simp

def nat : Expr := .const ``Nat []

#eval show CoreM Unit from do
  let r ← (do
    let y ← mkParam `y nat false
    let z ← mkLetDecl `z nat (.const ``Nat.zero [] #[] : LetValue .pure)
    let jpBody : Code .pure := .let z (.cases ⟨``Nat, nat, y.fvarId, #[.default (.return y.fvarId)]⟩)
    let jp ← mkAuxJpDecl #[y] jpBody
    let a ← mkLetDecl `a nat (.const ``Nat.zero [] #[] : LetValue .pure)
    let code : Code .pure := .jp jp (.let a (.jmp jp.fvarId #[.fvar a.fvarId]))
    let info ← collectJpCasesInfo code
    let entries := info.toList.map fun (_, i) => (i.paramIdx, i.ctorNames.toList)
    return (entries, info.isCandidate, (({} : JpCasesInfoMap)).isCandidate) : CompilerM _).run
  IO.println s!"collectJpCasesInfo: {r.1}; isCandidate: {r.2.1} {r.2.2}"
