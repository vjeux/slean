import Lean

/-!
spec 002 FR16: PullFunDecls.pull and StructProjCases.M.run called from Lean. pull moves a local
function out of the code into the PullM state; M.run runs an action from an empty state.
-/

open Lean Compiler LCNF

def nat : Expr := .const ``Nat []

partial def describe (bound : List (FVarId × Name)) : Code .pure → String
  | .let d k => s!"let {d.binderName}; {describe ((d.fvarId, d.binderName) :: bound) k}"
  | .fun d k _ => s!"fun {d.binderName}; {describe ((d.fvarId, d.binderName) :: bound) k}"
  | .return f => s!"return {(bound.lookup f).getD `unbound}"
  | _ => "other"

#eval show CoreM Unit from do
  let r ← (do
    let x ← mkParam `x nat false
    let f ← mkAuxFunDecl #[x] (.return x.fvarId : Code .pure)
    let a ← mkLetDecl `a nat (.const ``Nat.zero [] #[] : LetValue .pure)
    let code : Code .pure := .fun f (.let a (.return a.fvarId))
    let (code', st) ← StateRefT'.run (PullFunDecls.pull code) []
    let sizes ← StructProjCases.M.run (do
      let s ← get
      return (s.projMap.size, s.fvarMap.size))
    return (describe [] code', st.length, st.map (·.isFun), sizes) : CompilerM _).run
  IO.println s!"pull: {r.1}; pulled {r.2.1} (isFun {r.2.2.1})"
  IO.println s!"M.run: {r.2.2.2}"
