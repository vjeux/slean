import Lean

/-!
spec 001 DEC-9: a declaration compiles to the same code whatever name generator the elaboration
before it left. slean's elaborator draws a number of names that differs from stock's and, with
asynchronous elaboration, from one run to the next; the compiler's passes order free variables by
their names (a join point's extended context, a specialization's parameters), so the compiler runs
under a generator of its own (`Lean.Compiler.LCNF.main`). `target` is compiled twelve times as a new
definition, each time from another generator and in the environment from before (so that its
specializations are made again), and the code of every compile must be the same. Stock Lean
fails this check (its code follows its generator, which is deterministic in Lean). A slean-only
selftest (`lean --run`).
-/

open Lean

/-- Join points whose context the compiler extends with free variables it collects in a set (the
shape of Mathlib.Tactic.Linter.DirectoryDependency's check: a sort specialized at its closure, a
loop with mutable state, messages built in branches). -/
noncomputable def target (rules : Array Name) (mods : Array Name) (main : Name) : IO (Array String) := do
  let allowed := rules.filter (·.isPrefixOf main)
  let mut messages := #[]
  for m in mods do
    if !allowed.any (·.isPrefixOf m) then
      let path := mods.filter (fun n => n.getRoot == m.getRoot)
      let mut msg := s!"{main} depends on {m}, allowed: {(rules.qsort (·.toString < ·.toString))}"
      let mut superseded := false
      match path.toList with
      | [] => msg := s!"{msg} directly"
      | a :: rest =>
        if !allowed.any (·.isPrefixOf a) then
          superseded := true
        else
          msg := s!"{msg} via {a}"
          for dep in rest do
            if !allowed.any (·.isPrefixOf dep) then
              superseded := true
              break
            msg := s!"{msg} then {dep}"
          msg := s!"{msg} here"
      if !superseded then
        messages := messages.push msg
  return messages

/-- The code of `target`'s value compiled as a new definition `copy` with the name generator
`ngen` (as the elaboration before it may have left it): the IR of `copy` and of every
declaration compiling it made (its specializations), the environment restored afterwards. -/
def compiledCopy (ngen : NameGenerator) : CoreM String := do
  let some (.defnInfo info) := (← getEnv).find? ``target | throwError "no target"
  let env0 ← getEnv
  let saved := (← get).ngen
  modify fun s => { s with ngen }
  addDecl (.defnDecl { info with name := `copy })
  compileDecl (.defnDecl { info with name := `copy })
  modify fun s => { s with ngen := saved }
  let decls := (IR.getDecls (← getEnv)).filter fun d =>
    (`copy).isPrefixOf d.name || (d.name.toString.splitOn "_at_.copy").length > 1
  setEnv env0
  return "\n".intercalate (decls.map (toString <| format ·)).reverse

#eval show CoreM Unit from do
  let first ← compiledCopy { namePrefix := `_uniq, idx := 1 }
  for i in [1:12] do
    let other ← compiledCopy { namePrefix := .num `_uniq (i * 7919), idx := i * 1000 + 1 }
    unless other == first do
      throwError "the code compiled from generator {i} differs:\n{first}\n---\n{other}"

def main : IO Unit := pure ()
