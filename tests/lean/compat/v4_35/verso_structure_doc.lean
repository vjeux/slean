/-!
spec 036 FR2: Verso docstrings (`set_option doc.verso true`) on `structure` declarations
elaborate cleanly on Lean <= v4.35 (where Verso parses into `Lean.Doc.Syntax.*` and
`slean-doc` delegates direct `add_verso_doc_string` calls to the version's compiled
`Lean.addVersoDocString`) as well as >= v4.36.
-/

set_option doc.verso true
set_option doc.verso.suggestions false

/-- A structure with a Verso docstring referencing `Nat` and `(· + 1)`. -/
structure VersoDocStruct (α : Type) where
  val : α
