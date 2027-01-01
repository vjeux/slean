-- lsp-edits: module ThunkThatPrints
-- spec 043 FR39: a command puts a thunk into an import's table whose value prints something, once, as whoever asks first works it out. The edit takes out a command that had asked for it by the table's own function. slean does that one again beside the file, and a command further down asks now.
import Lean
open Lean Elab Command
structure Late where
  t : Thunk Nat := Thunk.mk fun _ => 0
  n : Nat := 0
  deriving Inhabited
def late (v : Nat) : Thunk Nat := Thunk.mk fun _ => dbg_trace "asked for {v}"; v
initialize tab : SimplePersistentEnvExtension Nat Late ← registerSimplePersistentEnvExtension {
  addEntryFn := fun s v => if v ≥ 100 then { s with t := late v } else { s with n := s.n + s.t.get + v }
  addImportedFn := fun _ => {} }
elab "makes_one " v:num : command => modifyEnv (tab.addEntry · v.getNat)
elab "asks_for_it " v:num : command => modifyEnv (tab.addEntry · v.getNat)
elab "says_it" : command => do logInfo m!"{(tab.getState (← getEnv)).t.get + 1}"
partial def busy (n : Nat) (a : Nat) : Nat := if n == 0 then a else busy (n - 1) (a * 31 % 1000003 + n)
elab "takes_a_while " n:num : command => do logInfo m!"{busy n.getNat 1}"
-- lsp-edits: first version
import ThunkThatPrints
-- lsp-edits: after the same edits
makes_one 100
asks_for_it 1
def a := 1
def b := 2
def c := 3
-- lsp-edits: next version
import ThunkThatPrints
-- lsp-edits: after the same edits
makes_one 100
def a := 1
def b := 2
def c := 3
takes_a_while 30000000
says_it
-- lsp-edits: next version
import ThunkThatPrints
-- lsp-edits: after the same edits
makes_one 100
asks_for_it 2
def a := 1
def b := 2
def c := 3
-- lsp-edits: next version
import ThunkThatPrints
-- lsp-edits: after the same edits
makes_one 100
asks_for_it 3
def a := 1
def b := 2
def c := 3
takes_a_while 30000000
says_it
-- lsp-edits: next version
import ThunkThatPrints
-- lsp-edits: after the same edits
makes_one 100
def a := 1
def b := 2
def c := 3
takes_a_while 30000001
says_it
