-- lsp-edits: module OwnNotes
-- spec 043 FR39: a command that runs again makes the same calls as before, but the function that one of them is given has another body now, or calls one that has. What it leaves is something else, though nobody can tell that by the calls.
import Lean
open Lean Elab Command
initialize notes : SimplePersistentEnvExtension Nat (List Nat) ← registerSimplePersistentEnvExtension {
  addEntryFn := fun l n => n :: l
  addImportedFn := fun _ => [] }
initialize numbers : EnvExtension (Array Nat) ← registerEnvExtension (pure #[])
/-- (a theorem: whoever makes a definition asks for all kinds of code) -/
elab "sum_of_notes " y:ident : command => do
  let n := (notes.getState (← getEnv)).foldl (· + ·) 0
  elabCommand (← `(theorem $y : $(quote n) = $(quote n) := rfl))
elab "sum_of_numbers " y:ident : command => do
  let n := (numbers.getState (← getEnv)).foldl (· + ·) 0
  elabCommand (← `(theorem $y : $(quote n) = $(quote n) := rfl))
-- lsp-edits: first version
import OwnNotes
open Lean Elab Command
def two : Nat := 2
def noting (l : List Nat) : List Nat := two :: l
def direct (l : List Nat) : List Nat := 7 :: l
def pushes (l : Array Nat) : Array Nat := l.push 7
theorem a : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · noting)
theorem b : 1 + 1 = 2 := rfl
sum_of_notes one
theorem b' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · direct)
theorem c : 1 + 1 = 2 := rfl
sum_of_notes both
theorem c' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (numbers.modifyState · pushes)
theorem d : 1 + 1 = 2 := rfl
sum_of_numbers all
#check one
#check both
#check all
-- lsp-edits: next version
import OwnNotes
open Lean Elab Command
def two : Nat := 2
def noting (l : List Nat) : List Nat := two :: l
def direct (l : List Nat) : List Nat := 8 :: l
def pushes (l : Array Nat) : Array Nat := l.push 7
theorem a : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · noting)
theorem b : 1 + 1 = 2 := rfl
sum_of_notes one
theorem b' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · direct)
theorem c : 1 + 1 = 2 := rfl
sum_of_notes both
theorem c' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (numbers.modifyState · pushes)
theorem d : 1 + 1 = 2 := rfl
sum_of_numbers all
#check one
#check both
#check all
-- lsp-edits: next version
import OwnNotes
open Lean Elab Command
def two : Nat := 2
def noting (l : List Nat) : List Nat := two :: l
def direct (l : List Nat) : List Nat := 8 :: l
def pushes (l : Array Nat) : Array Nat := l.push 9
theorem a : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · noting)
theorem b : 1 + 1 = 2 := rfl
sum_of_notes one
theorem b' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · direct)
theorem c : 1 + 1 = 2 := rfl
sum_of_notes both
theorem c' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (numbers.modifyState · pushes)
theorem d : 1 + 1 = 2 := rfl
sum_of_numbers all
#check one
#check both
#check all
-- lsp-edits: next version
import OwnNotes
open Lean Elab Command
def two : Nat := 5
def noting (l : List Nat) : List Nat := two :: l
def direct (l : List Nat) : List Nat := 8 :: l
def pushes (l : Array Nat) : Array Nat := l.push 9
theorem a : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · noting)
theorem b : 1 + 1 = 2 := rfl
sum_of_notes one
theorem b' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (notes.modifyState · direct)
theorem c : 1 + 1 = 2 := rfl
sum_of_notes both
theorem c' : 1 + 1 = 2 := rfl
run_cmd modifyEnv (numbers.modifyState · pushes)
theorem d : 1 + 1 = 2 := rfl
sum_of_numbers all
#check one
#check both
#check all
