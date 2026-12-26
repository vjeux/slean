-- lsp-edits: module Pieces
-- spec 043 FR30: a program keeps a piece of the file's text, the map of its lines, or a `variable` that says that it
-- stands somewhere else. Below an edit it's what a file opened anew gives, where the text is another one.
import Lean
open Lean Elab Command

initialize pieces : EnvExtension (Array Substring.Raw) ← registerEnvExtension (pure #[])
initialize syntaxes : EnvExtension (Array Syntax) ← registerEnvExtension (pure #[])
initialize maps : EnvExtension (Array FileMap) ← registerEnvExtension (pure #[])
initialize functions : EnvExtension (Array (Nat → Nat)) ← registerEnvExtension (pure #[])
/-- An identifier that says nowhere where it stands, but its text is a piece of the file's. -/
elab "keeps_the_name_of " x:ident : command => do
  if let .ident _ r n p := x.raw then modifyEnv (syntaxes.modifyState · (·.push (.ident .none r n p)))
elab "keeps_the_text_of " x:ident : command => do
  if let some s := x.raw.getSubstring? then modifyEnv (pieces.modifyState · (·.push s))
elab "keeps_what_stands_before " x:ident : command => do
  if let .original before .. := x.raw.getHeadInfo then modifyEnv (pieces.modifyState · (·.push before))
elab "keeps_the_map" : command => do
  let map ← getFileMap
  modifyEnv (maps.modifyState · (·.push map))
elab "keeps_the_map_in_a_function" : command => do
  let map ← getFileMap
  modifyEnv (functions.modifyState · (·.push fun p => (map.toPosition ⟨p⟩).line))
/-- A `variable` that says that it stands far below, whatever the file is. -/
elab "variable_from_afar " b:bracketedBinder : command => do
  let id ← liftCoreM mkFreshId
  let far : SourceInfo := .synthetic ⟨5000⟩ ⟨5010⟩
  let b := match b.raw with | .node _ k as => .node far k as | b => b
  modifyScope fun s => { s with varDecls := s.varDecls.push ⟨b⟩, varUIds := s.varUIds.push id }
def byte (p : Option String.Pos.Raw) : Nat := (p.map (·.byteIdx)).getD 0
/-- A definition of what's found: a command that says it in a message is elaborated again for other reasons. -/
def define (name : Name) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $(mkIdent name) : String := $(quote found)))
elab "what_is_kept" : command => do
  let env ← getEnv
  let names := (syntaxes.getState env).map fun | .ident _ r _ _ => r.startPos.byteIdx | _ => 0
  let texts := (pieces.getState env).map fun s => (s.startPos.byteIdx, s.str.length)
  let lines := (maps.getState env).map (·.positions.size)
  let variables := (← getScope).varDecls.map fun b => byte b.raw.getPos?
  define `kept s!"{names} {texts} {lines} {(functions.getState env).map (· 100)} {variables}"
-- lsp-edits: first version
import Pieces
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
theorem between : 1 + 1 = 2 := rfl
keeps_the_name_of a
keeps_the_text_of b
keeps_what_stands_before c
keeps_the_map
keeps_the_map_in_a_function
variable (n : Nat)
variable_from_afar (m : Nat)
what_is_kept
#eval kept
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Pieces
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq
theorem between : 1 + 1 = 2 := rfl
keeps_the_name_of a
keeps_the_text_of b
keeps_what_stands_before c
keeps_the_map
keeps_the_map_in_a_function
variable (n : Nat)
variable_from_afar (m : Nat)
what_is_kept
#eval kept
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Pieces
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := 
  And.intro hp hq
theorem between : 1 + 1 = 2 := rfl
keeps_the_name_of a
keeps_the_text_of b
keeps_what_stands_before c
keeps_the_map
keeps_the_map_in_a_function
variable (n : Nat)
variable_from_afar (m : Nat)
what_is_kept
#eval kept
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Pieces
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  exact ⟨hp, hq⟩
theorem between : 1 + 1 = 2 := rfl
keeps_the_name_of a
keeps_the_text_of b
keeps_what_stands_before c
keeps_the_map
keeps_the_map_in_a_function
variable (n : Nat)
variable_from_afar (m : Nat)
what_is_kept
#eval kept
theorem last (n : Nat) : n + 0 = n := rfl
