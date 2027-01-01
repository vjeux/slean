-- lsp-edits: module Late
-- spec 043 FR12, FR39: a program adds a constant whose check ends only once a later command says so, as `Environment.addConstAsync` lets it. Whoever compares what the commands above that one left
-- waits for their checks: this one's would never come. Official Lean waits for nothing there.
import Lean
open Lean Elab Command
initialize kept : IO.Ref (Option (IO.Promise Expr)) ← IO.mkRef none
elab "begins " n:ident : command => do
  let p ← IO.Promise.new
  kept.set (some p)
  let env ← getEnv
  let c ← liftIO <| env.addConstAsync n.getId .thm (reportExts := false)
  setEnv c.mainEnv
  c.commitSignature { name := n.getId, levelParams := [], type := mkConst ``True }
  discard <| IO.mapTask (t := p.result?) fun v => do
    let val : TheoremVal := { name := n.getId, levelParams := [], type := mkConst ``True, value := v.getD (mkConst ``True.intro) }
    match c.asyncEnv.addDeclCore 0 1000 (.thmDecl val) none with
    | Except.ok env => c.commitConst env; c.commitCheckEnv env
    | Except.error _ => return ()
elab "ends" : command => do
  match ← kept.get with
  | some p => p.resolve (mkConst ``True.intro); logInfo "resolved"
  | none => logInfo "none"
-- lsp-edits: first version
import Late
theorem edited : 1 = 1 := rfl
theorem x : 1 = 1 := rfl
begins later
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
ends
theorem last : 3 = 3 := rfl
#print axioms last
-- lsp-edits: next version
import Late
theorem edited : 1 = 1 := by rfl
theorem x : 1 = 1 := rfl
begins later
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
ends
theorem last : 3 = 3 := rfl
#print axioms last
-- lsp-edits: next version
import Late
theorem edited : 1 = 1 := by rfl
theorem x : 1 = 1 := rfl
begins later2
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
ends
theorem last : 3 = 3 := rfl
#print axioms last
-- lsp-edits: next version
import Late
theorem edited : 1 = 1 := by rfl
theorem x : 1 = 1 := rfl
begins later2
theorem between : 2 = 2 := by rfl
theorem between' : 2 = 2 := rfl
ends
theorem last : 3 = 3 := rfl
#print axioms last
-- lsp-edits: next version
import Late
theorem edited : 1 = 1 := by decide
theorem x : 1 = 1 := rfl
begins later
theorem between : 2 = 2 := by decide
theorem between' : 2 = 2 := rfl
ends
theorem last : 3 = 3 := rfl
#print axioms last
-- lsp-edits: next version
import Late
theorem edited : 1 = 1 := rfl
theorem x : 1 = 1 := rfl
begins later
theorem between : 2 = 2 := rfl
theorem between' : 2 = 2 := rfl
ends
theorem last : 3 = 3 := rfl
#print axioms last
