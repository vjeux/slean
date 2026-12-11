import Lean

/-!
spec 002 FR16: ExtractClosed's ExtractClosedM functions called from Lean with an explicit
context and state (mono phase):
- shouldExtractLetValue, shouldExtractArg and shouldExtractFVar, the variable twice, so its
  second answer comes from the decision cache in Lean's state;
- visitCode on a `let` of a string literal, which is extracted into a closed declaration
  recorded in the state's `decls`.
-/

open Lean Compiler LCNF ExtractClosed

def str : Expr := .const ``String []

def describe (bound : List (FVarId × Name) := []) : Code .pure → String
  | .let d k =>
    let v := match d.value with
      | .const n .. => toString n
      | .lit (.str s) => s!"\"{s}\""
      | _ => "other"
    s!"let {d.binderName} := {v}; {describe ((d.fvarId, d.binderName) :: bound) k}"
  | .return f => s!"return {(bound.lookup f).getD `unbound}"
  | _ => "other"

#eval show CoreM Unit from do
  let ctx : Context := { baseName := `foo, sccDecls := #[] }
  let r ← (do
    let x ← mkLetDecl `x str (.lit (.str "hello") : LetValue .pure)
    let ((b₁, b₂, b₃, b₄), s₁) ← StateRefT'.run (ReaderT.run (do
        let b₁ ← shouldExtractLetValue true (.lit (.str "hello"))
        let b₂ ← shouldExtractArg (.erased : Arg .pure)
        let b₃ ← shouldExtractFVar x.fvarId
        let b₄ ← shouldExtractFVar x.fvarId
        return (b₁, b₂, b₃, b₄)) ctx) ({} : State)
    let (code, s₂) ← StateRefT'.run (ReaderT.run (visitCode (.let x (.return x.fvarId))) ctx) s₁
    return (s!"{b₁} {b₂} {b₃} {b₄}, cache {s₁.fvarDecisionCache.size}", describe [] code, s₂.decls.map (·.name)) : CompilerM _).run (phase := .mono)
  IO.println s!"shouldExtract: {r.1}"
  IO.println s!"visitCode: {r.2.1}; decls {r.2.2}"
