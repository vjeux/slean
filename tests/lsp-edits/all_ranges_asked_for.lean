-- lsp-edits: module Ranges
-- spec 043 FR3, FR31: who asks for all declarations' ranges sees a change of any of them, above it too; and what a
-- program's function makes of the ranges is made again from where they are now.
import Lean
open Lean Elab Command

/-- A definition of what's found: a command that says it in a message is elaborated again for other reasons. -/
def define (name : Name) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $(mkIdent name) : String := $(quote found)))
def rangeOf (n : Name) : CommandElabM (Option (Nat × Nat)) := do
  return (← findDeclarationRanges? n).map fun r => (r.range.pos.line, r.range.endPos.line)
elab "defines_where " x:ident " is" : command => do define (x.getId ++ `lines) s!"{← rangeOf x.getId}"
/-- What the lines from this one on declare, as Mathlib's linters ask it, and what all of them do. -/
elab "declared_from_here" : command => do
  let here := (← getFileMap).toPosition ((← getRef).getPos?.getD 0)
  let all := declRangeExt.getState (← getEnv)
  logInfo m!"{(all.filter fun _ r => here.line ≤ r.range.pos.line).toList.map (·.1)}"
elab "all_declared" : command => do
  let all := declRangeExt.getState (← getEnv)
  define `all s!"{all.toList.map fun (n, r) => (n, r.range.pos.line)}"
/-- The range of another declaration, for a name of its own. -/
elab "stands_like " x:ident y:ident : command => do
  if let some r ← findDeclarationRanges? y.getId then addDeclarationRanges x.getId r
elab "range_for " x:ident : command => do addDeclarationRangesFromSyntax x.getId (← getRef)
elab "no_range_for " ident : command => pure ()
/-- A range that nobody's text has. -/
def madeUp (l : Nat) : DeclarationRange :=
  { pos := ⟨l, 3⟩, charUtf16 := 3, endPos := ⟨l + 1, 4⟩, endCharUtf16 := 4 }
elab "stands_at " x:ident n:num : command =>
  addDeclarationRanges x.getId { range := madeUp n.getNat, selectionRange := madeUp n.getNat }
elab "documented_at " n:num : command =>
  modifyEnv (addMainModuleDoc · { doc := "x", declarationRange := madeUp n.getNat })
elab "documented" : command => do
  let all := (getMainModuleDoc (← getEnv)).toArray
  define `docs s!"{all.map fun d => (d.doc.length, d.declarationRange.pos.line)}"
/-- Ranges that are written over and moved by a function. -/
elab "one_line_lower" : command => do
  modifyEnv fun env => declRangeExt.toPersistentEnvExtension.modifyState (asyncDecl := `between) env fun s =>
    s.foldl (init := s) fun s n r => s.insert n { r with range.pos.line := r.range.pos.line + 1 }
-- lsp-edits: first version
import Ranges
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
range_for one
theorem between : 1 + 1 = 2 := rfl
all_declared
#eval all
one_line_lower
defines_where between is
#eval between.lines
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Ranges
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
range_for two
theorem between : 1 + 1 = 2 := rfl
all_declared
#eval all
one_line_lower
defines_where between is
#eval between.lines
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Ranges
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq
range_for two
theorem between : 1 + 1 = 2 := rfl
all_declared
#eval all
one_line_lower
defines_where between is
#eval between.lines
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Ranges
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := 
  And.intro hp hq
range_for two
theorem between : 1 + 1 = 2 := rfl
all_declared
#eval all
one_line_lower
defines_where between is
#eval between.lines
theorem last (n : Nat) : n + 0 = n := rfl
