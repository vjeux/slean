-- lsp-edits: module TakesBack
-- spec 043 FR31: a command tries two ways and keeps one, or takes back what it did. What it wrote is the same whichever
-- it keeps; the states that it leaves aren't, and they're what the commands below it see: `by_simp` holds where the
-- attribute was kept.
import Lean
open Lean Elab Command

initialize numbers : SimpleScopedEnvExtension Nat (Array Nat) ←
  registerSimpleScopedEnvExtension { initial := #[], addEntry := fun s n => s.push n }
initialize mapped : MapDeclarationExtension Nat ← mkMapDeclarationExtension
initialize tagged : TagDeclarationExtension ← mkTagDeclarationExtension
/-- Does it twice, and keeps the first or the second. -/
def keepsOne (first : Bool) (one two : Environment → Environment) : CommandElabM Unit := do
  let before ← getEnv
  setEnv (one before)
  let kept ← getEnv
  setEnv (two before)
  if first then setEnv kept
elab "one_of_two " n:num : command =>
  keepsOne (n.getNat == 5) (numbers.addEntry · 1) (numbers.addEntry · 2)
elab "map_one_of_two " n:num : command =>
  keepsOne (n.getNat == 5) (mapped.insert · `below 1) (mapped.insert · `below 2)
elab "tag_one_of_two " n:num : command => keepsOne (n.getNat == 5) id (tagged.tag · `below)
elab "simp_or_not " n:num x:ident : command => do
  let before ← getEnv
  elabCommand (← `(attribute [simp] $x))
  if n.getNat == 5 then setEnv before
/-- A definition of what's found: a command that says it in a message is elaborated again for other reasons. -/
def define (name : Name) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $(mkIdent name) : String := $(quote found)))
elab "what_is_kept" : command => do
  let env ← getEnv
  define `kept s!"{numbers.getState env} {mapped.find? env `below} {tagged.isTagged env `below}"
-- lsp-edits: first version
import TakesBack
opaque seven : Nat
axiom is_seven : seven = 7
one_of_two 6
map_one_of_two 6
tag_one_of_two 6
simp_or_not 6 is_seven

theorem between : 1 + 1 = 2 := rfl
what_is_kept
#eval kept
theorem by_simp : seven = 7 := by simp
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TakesBack
opaque seven : Nat
axiom is_seven : seven = 7
one_of_two 5
map_one_of_two 6
tag_one_of_two 6
simp_or_not 6 is_seven

theorem between : 1 + 1 = 2 := rfl
what_is_kept
#eval kept
theorem by_simp : seven = 7 := by simp
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TakesBack
opaque seven : Nat
axiom is_seven : seven = 7
one_of_two 5
map_one_of_two 5
tag_one_of_two 6
simp_or_not 6 is_seven

theorem between : 1 + 1 = 2 := rfl
what_is_kept
#eval kept
theorem by_simp : seven = 7 := by simp
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TakesBack
opaque seven : Nat
axiom is_seven : seven = 7
one_of_two 5
map_one_of_two 5
tag_one_of_two 5
simp_or_not 6 is_seven

theorem between : 1 + 1 = 2 := rfl
what_is_kept
#eval kept
theorem by_simp : seven = 7 := by simp
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TakesBack
opaque seven : Nat
axiom is_seven : seven = 7
one_of_two 5
map_one_of_two 5
tag_one_of_two 5
simp_or_not 5 is_seven

theorem between : 1 + 1 = 2 := rfl
what_is_kept
#eval kept
theorem by_simp : seven = 7 := by simp
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import TakesBack
opaque seven : Nat
axiom is_seven : seven = 7
one_of_two 5
map_one_of_two 5
tag_one_of_two 5
simp_or_not 6 is_seven

theorem between : 1 + 1 = 2 := rfl
what_is_kept
#eval kept
theorem by_simp : seven = 7 := by simp
theorem last (n : Nat) : n + 0 = n := rfl
