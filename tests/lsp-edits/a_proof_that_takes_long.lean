-- lsp-edits: module TakesLong
-- spec 043 FR39: a build that's given what its commands did last time waits for no proof. So here commands run whose text is as it was, while the edited proof above them is still at work; and by the time
-- that's through, some of them turn out to have done what they had done, and some not: one that notes the line on which something stands, one that says what a definition is, one that lists what's noted.
import Lean
open Lean Elab Command
initialize noted : SimplePersistentEnvExtension Name (Array Name) ← registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.flatten }
elab "note " x:ident : command => modifyEnv (noted.addEntry · x.getId)
elab "note_if " c:ident x:ident : command => do if (← getEnv).contains c.getId then modifyEnv (noted.addEntry · x.getId)
elab "says_noted" : command => do logInfo m!"{(noted.getState (← getEnv)).toList}"
elab "defines_how_many " x:ident : command => do elabCommand (← `(def $x : Nat := $(quote (noted.getState (← getEnv)).size)))
elab "defines_the_line_of " y:ident x:ident : command => do
  let l := ((← findDeclarationRanges? x.getId).map (·.range.pos.line)).getD 0
  elabCommand (← `(def $y : Nat := $(quote l)))
-- lsp-edits: first version
import TakesLong
theorem edited : 1 = 1 := by sleep 300; rfl
def one : Nat := 1
@[simp] theorem one_eq : one = 1 := rfl
note one
theorem two : one + one = 2 := by sleep 100; simp
note_if flag two
says_noted
defines_how_many many
defines_the_line_of at_line one
theorem three : many = 1 := by sleep 50; rfl
inductive T | a | b deriving DecidableEq
theorem four (x : T) : x = .a ∨ x = .b := by sleep 200; cases x <;> simp
#print at_line
example : one + 2 = 3 := by simp
-- lsp-edits: next version
import TakesLong
theorem edited : 1 = 1 := by sleep 301; rfl
def one : Nat := 1
@[simp] theorem one_eq : one = 1 := rfl
note one
theorem two : one + one = 2 := by sleep 100; simp
note_if flag two
says_noted
defines_how_many many
defines_the_line_of at_line one
theorem three : many = 1 := by sleep 50; rfl
inductive T | a | b deriving DecidableEq
theorem four (x : T) : x = .a ∨ x = .b := by sleep 200; cases x <;> simp
#print at_line
example : one + 2 = 3 := by simp
-- lsp-edits: next version
import TakesLong
theorem edited : 1 = 1 := by sleep 300; decide

theorem flag : True := by sleep 150; trivial
def one : Nat := 1
@[simp] theorem one_eq : one = 1 := rfl
note one
theorem two : one + one = 2 := by sleep 100; simp
note_if flag two
says_noted
defines_how_many many
defines_the_line_of at_line one
theorem three : many = 1 := by sleep 50; rfl
inductive T | a | b deriving DecidableEq
theorem four (x : T) : x = .a ∨ x = .b := by sleep 200; cases x <;> simp
#print at_line
example : one + 2 = 3 := by simp
-- lsp-edits: next version
import TakesLong
theorem edited : 1 = 1 := by sleep 100; rfl
def one : Nat := 1
@[simp] theorem one_eq : one = 1 := by sleep 20; rfl
note one
theorem two : one + one = 2 := by sleep 100; simp
note_if flag two
says_noted
defines_how_many many
defines_the_line_of at_line one
theorem three : many = 1 := by sleep 50; decide
inductive T | a | b | c deriving DecidableEq
theorem four (x : T) : x = .a ∨ x = .b := by sleep 200; cases x <;> simp
#print at_line
example : one + 2 = 3 := by simp
-- lsp-edits: next version
import TakesLong
theorem edited : 1 = 1 := by sleep 100; rfl
def one : Nat := 1
note one
theorem two : one + one = 2 := by sleep 100; simp
note_if flag two
says_noted
defines_how_many many
defines_the_line_of at_line one
theorem three : many = 1 := by sleep 50; decide
inductive T | a | b deriving DecidableEq
theorem four (x : T) : x = .a ∨ x = .b := by sleep 200; cases x <;> simp
#print at_line
example : one + 2 = 3 := by simp
