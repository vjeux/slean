-- lsp-edits: module SharedParts
import Lean
open Lean Elab Command

initialize keptExt : EnvExtension (Option Expr) ← registerEnvExtension (pure none)

/-- Two objects with the same content, which last as long as their process. -/
initialize equalParts : Array Expr ← pure <| (Array.range 2).map fun i => mkConst (if i > 5 then ``Int else ``Nat)

/-- `Nat × Nat × Nat`, made of the two by the number's lowest bits. -/
def ofParts (n : TSyntax `num) : Expr :=
  let part (i : Nat) := equalParts[(n.getNat.testBit i).toNat]!
  let pair := mkApp2 (.const ``Prod [0, 0])
  pair (part 0) (pair (part 1) (part 2))

elab "defines " name:ident n:num k:num : command => do
  let (name, type, value) := (name.getId, .sort 1, ofParts n)
  liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  modifyEnv (keptExt.setState · (some (ofParts k)))
elab "kept" : command => do throwError "{keptExt.getState (← getEnv)}"
-- lsp-edits: first version
import SharedParts
-- spec 043 FR1: what the edited command defines, and what it keeps in an extension, have the same content in every
-- version. Which of their equal parts are one object is another each time, of the one or of the other: no change.
defines shared 1 1
#print shared
kept
theorem last (n : Nat) : n + 0 = n := by simp
#print axioms last
-- lsp-edits: next version, spliced 4
import SharedParts
-- spec 043 FR1: what the edited command defines, and what it keeps in an extension, have the same content in every
-- version. Which of their equal parts are one object is another each time, of the one or of the other: no change.
defines shared 3 1
#print shared
kept
theorem last (n : Nat) : n + 0 = n := by simp
#print axioms last
-- lsp-edits: next version, spliced 4
import SharedParts
-- spec 043 FR1: what the edited command defines, and what it keeps in an extension, have the same content in every
-- version. Which of their equal parts are one object is another each time, of the one or of the other: no change.
defines shared 3 2
#print shared
kept
theorem last (n : Nat) : n + 0 = n := by simp
#print axioms last
-- lsp-edits: next version, spliced 4
import SharedParts
-- spec 043 FR1: what the edited command defines, and what it keeps in an extension, have the same content in every
-- version. Which of their equal parts are one object is another each time, of the one or of the other: no change.
defines shared 3 5
#print shared
kept
theorem last (n : Nat) : n + 0 = n := by simp
#print axioms last
-- lsp-edits: next version, spliced 4
import SharedParts
-- spec 043 FR1: what the edited command defines, and what it keeps in an extension, have the same content in every
-- version. Which of their equal parts are one object is another each time, of the one or of the other: no change.
defines shared 6 5
#print shared
kept
theorem last (n : Nat) : n + 0 = n := by simp
#print axioms last
-- lsp-edits: next version, spliced 4
import SharedParts
-- spec 043 FR1: what the edited command defines, and what it keeps in an extension, have the same content in every
-- version. Which of their equal parts are one object is another each time, of the one or of the other: no change.
defines shared 4 3
#print shared
kept
theorem last (n : Nat) : n + 0 = n := by simp
#print axioms last
