-- lsp-edits: module Places
-- spec 043 FR35: commands whose code hands a place on to one of Lean's functions, and defines what that says of it. Each is elaborated again where an edit above makes that
-- another: the line that it stands on, the one that the command above it ends on, the one of a `variable` from further up, a column by a map of its own, and the line of a range, its
-- own or one that an extension kept.
import Lean
open Lean Elab Command

def define (n : Ident) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $n : String := $(quote found)))
elab "own_line " n:ident : command => do
  if let some at_ := n.raw.getPos? then define n s!"{((← getFileMap).toPosition at_).line}"
elab "line_above " n:ident : command => do
  if let some at_ := n.raw.getPos? then
    let map ← getFileMap
    let is_empty (line : Nat) := (String.Pos.Raw.extract map.source (map.lineStart line) (map.lineStart (line + 1))).trimAscii.isEmpty
    let mut line := (map.toPosition at_).line - 1
    while line > 1 && is_empty line do line := line - 1
    define n s!"{line}"
/-- The column by a map that says that the file has one line. -/
elab "by_another_map " n:ident : command => do
  if let some at_ := n.raw.getPos? then
    let map := { (← getFileMap) with positions := #[0, ⟨1000000⟩] }
    define n s!"{(map.toPosition at_).column}"
elab "line_of_a_variable " n:ident : command => do
  if let some v := (← getScope).varDecls[0]? then
    if let some at_ := v.raw.getPos? then define n s!"{((← getFileMap).toPosition at_).line}"
elab "own_range " n:ident : command => do
  if let some r ← getDeclarationRange? n.raw then define n s!"{r.pos.line}"
initialize kept : SimplePersistentEnvExtension DeclarationRange (List DeclarationRange) ←
  registerSimplePersistentEnvExtension { addEntryFn := flip List.cons, addImportedFn := fun _ => [] }
elab "keep_range" : command => do
  if let some r ← getDeclarationRange? (← getRef) then modifyEnv (kept.addEntry · r)
elab "kept_ranges " n:ident : command => do
  define n s!"{(kept.getState (← getEnv)).map (·.pos.line)}"
-- lsp-edits: first version
import Places
variable (n : Nat)
theorem edited : 1 + 1 = 2 := by
  rfl
own_line own

line_above above
by_another_map other
line_of_a_variable var
own_range range
keep_range
kept_ranges ranges
#eval (own, above, other, var, range, ranges)
-- lsp-edits: next version
import Places
variable (n : Nat)
theorem edited : 1 + 1 = 2 := by
  exact rfl
own_line own

line_above above
by_another_map other
line_of_a_variable var
own_range range
keep_range
kept_ranges ranges
#eval (own, above, other, var, range, ranges)
-- lsp-edits: next version
import Places
variable (n : Nat)
theorem edited : 1 + 1 = 2 := by
  skip
  exact rfl
own_line own

line_above above
by_another_map other
line_of_a_variable var
own_range range
keep_range
kept_ranges ranges
#eval (own, above, other, var, range, ranges)
-- lsp-edits: next version
import Places
variable (n : Nat)
theorem edited : 1 + 1 = 2 := by
  skip; skip
  exact rfl
own_line own

line_above above
by_another_map other
line_of_a_variable var
own_range range
keep_range
kept_ranges ranges
#eval (own, above, other, var, range, ranges)
-- lsp-edits: next version
import Places
variable (n : Nat)
theorem edited : 1 + 1 = 2 := by
  rfl
own_line own

line_above above
by_another_map other
line_of_a_variable var
own_range range
keep_range
kept_ranges ranges
#eval (own, above, other, var, range, ranges)
-- lsp-edits: next version
import Places

variable (n : Nat)
theorem edited : 1 + 1 = 2 := by
  rfl
own_line own

line_above above
by_another_map other
line_of_a_variable var
own_range range
keep_range
kept_ranges ranges
#eval (own, above, other, var, range, ranges)
