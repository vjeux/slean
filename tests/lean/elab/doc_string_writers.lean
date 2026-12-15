import Lean
open Lean Elab Command

/-!
The monad-generic docstring writers of `Lean.DocString.Extension` (`throwIfHasDocString`,
`addDocStringCore`, `addDocStringCore'`, `removeDocStringCore`, `addInheritedDocString`), through
doc comments, `add_decl_doc`, `[inherit_doc]` and direct calls in `CoreM`, with their errors.
-/

def showDoc (n : Name) : CommandElabM Unit := do
  logInfo m!"{n}: {repr (← findDocString? (← getEnv) n)}"

/-- The first docstring. -/
def foo := 1

def bar := 2
/-- Added afterwards. -/
add_decl_doc bar

/-- A second one. -/
add_decl_doc foo

#eval showDoc ``foo
#eval showDoc ``bar

@[inherit_doc foo] def baz := 3
#eval showDoc ``baz

attribute [inherit_doc bar] baz

def c1 := 4
@[inherit_doc c1] def c2 := 5
attribute [inherit_doc c2] c1

attribute [inherit_doc foo] Nat.add

/-- A private docstring. -/
private def p := 6
@[inherit_doc p] def q := 7
#eval showDoc ``q

private def p2 := 8
@[inherit_doc p2] def q2 := 9
#eval showDoc ``q2

def r := 10
#eval show CoreM Unit from do
  addDocStringCore ``r "   indented docstring"
  addDocStringCore' ``r none
#eval showDoc ``r
#eval show CoreM Unit from addDocStringCore' ``r (some "replaced")
#eval showDoc ``r
#eval show CoreM Unit from removeDocStringCore ``r
#eval showDoc ``r
#eval show CoreM Unit from throwIfHasDocString ``r
#eval show CoreM Unit from throwIfHasDocString ``foo
#eval show CoreM Unit from addDocStringCore ``Nat.add "no"
#eval show CoreM Unit from removeDocStringCore ``Nat.add
