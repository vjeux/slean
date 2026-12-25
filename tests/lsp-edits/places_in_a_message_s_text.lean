-- spec 043 FR24: what an edit above moves, and a command below it says in the text of a message: where a recursive call
-- stands that no measure decreases at, where in an overloaded name's argument each alternative failed, where the node of
-- an info tree is, and a place that a program printed. The lines in it are the text's as it is now, so once lines have
-- moved the command is elaborated again. An edit on its own line moves none of them, and those below are given back.
import Lean
open Lean Elab Command

elab "#where" : command => do
  let some p := (← getRef).getPos? | return
  let p := (← getFileMap).toPosition p
  logInfo m!"line {p.line}, column {p.column}"

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem below : 2 = 2 := rfl

mutual
def foo (n m : Nat) : Nat := if n = 0 then m else
  bar (n + 1) (m + 2)
def bar (n m : Nat) : Nat := if n = 0 then m else
  foo (n + 1) (m + 2)
end

def A.v (n : Nat) := n
def B.v (s : String) := s
open A B in
example := v
  (true : Bool)

set_option trace.Elab.info true
example : 1 + 1 = 2 := rfl
set_option trace.Elab.info false
#where
-- lsp-edits: next version, spliced
-- spec 043 FR24: what an edit above moves, and a command below it says in the text of a message: where a recursive call
-- stands that no measure decreases at, where in an overloaded name's argument each alternative failed, where the node of
-- an info tree is, and a place that a program printed. The lines in it are the text's as it is now, so once lines have
-- moved the command is elaborated again. An edit on its own line moves none of them, and those below are given back.
import Lean
open Lean Elab Command

elab "#where" : command => do
  let some p := (← getRef).getPos? | return
  let p := (← getFileMap).toPosition p
  logInfo m!"line {p.line}, column {p.column}"

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq

theorem below : 2 = 2 := rfl

mutual
def foo (n m : Nat) : Nat := if n = 0 then m else
  bar (n + 1) (m + 2)
def bar (n m : Nat) : Nat := if n = 0 then m else
  foo (n + 1) (m + 2)
end

def A.v (n : Nat) := n
def B.v (s : String) := s
open A B in
example := v
  (true : Bool)

set_option trace.Elab.info true
example : 1 + 1 = 2 := rfl
set_option trace.Elab.info false
#where
-- lsp-edits: next version
-- spec 043 FR24: what an edit above moves, and a command below it says in the text of a message: where a recursive call
-- stands that no measure decreases at, where in an overloaded name's argument each alternative failed, where the node of
-- an info tree is, and a place that a program printed. The lines in it are the text's as it is now, so once lines have
-- moved the command is elaborated again. An edit on its own line moves none of them, and those below are given back.
import Lean
open Lean Elab Command

elab "#where" : command => do
  let some p := (← getRef).getPos? | return
  let p := (← getFileMap).toPosition p
  logInfo m!"line {p.line}, column {p.column}"

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro
  hp
  hq

theorem below : 2 = 2 := rfl

mutual
def foo (n m : Nat) : Nat := if n = 0 then m else
  bar (n + 1) (m + 2)
def bar (n m : Nat) : Nat := if n = 0 then m else
  foo (n + 1) (m + 2)
end

def A.v (n : Nat) := n
def B.v (s : String) := s
open A B in
example := v
  (true : Bool)

set_option trace.Elab.info true
example : 1 + 1 = 2 := rfl
set_option trace.Elab.info false
#where
-- lsp-edits: next version
-- spec 043 FR24: what an edit above moves, and a command below it says in the text of a message: where a recursive call
-- stands that no measure decreases at, where in an overloaded name's argument each alternative failed, where the node of
-- an info tree is, and a place that a program printed. The lines in it are the text's as it is now, so once lines have
-- moved the command is elaborated again. An edit on its own line moves none of them, and those below are given back.
import Lean
open Lean Elab Command

elab "#where" : command => do
  let some p := (← getRef).getPos? | return
  let p := (← getFileMap).toPosition p
  logInfo m!"line {p.line}, column {p.column}"

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro (id hp)
  hq

theorem below : 2 = 2 := rfl

mutual
def foo (n m : Nat) : Nat := if n = 0 then m else
  bar (n + 1) (m + 2)
def bar (n m : Nat) : Nat := if n = 0 then m else
  foo (n + 1) (m + 2)
end

def A.v (n : Nat) := n
def B.v (s : String) := s
open A B in
example := v
  (true : Bool)

set_option trace.Elab.info true
example : 1 + 1 = 2 := rfl
set_option trace.Elab.info false
#where
-- lsp-edits: next version
-- spec 043 FR24: what an edit above moves, and a command below it says in the text of a message: where a recursive call
-- stands that no measure decreases at, where in an overloaded name's argument each alternative failed, where the node of
-- an info tree is, and a place that a program printed. The lines in it are the text's as it is now, so once lines have
-- moved the command is elaborated again. An edit on its own line moves none of them, and those below are given back.
import Lean
open Lean Elab Command

elab "#where" : command => do
  let some p := (← getRef).getPos? | return
  let p := (← getFileMap).toPosition p
  logInfo m!"line {p.line}, column {p.column}"

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem below : 2 = 2 := rfl

mutual
def foo (n m : Nat) : Nat := if n = 0 then m else
  bar (n + 1) (m + 2)
def bar (n m : Nat) : Nat := if n = 0 then m else
  foo (n + 1) (m + 2)
end

def A.v (n : Nat) := n
def B.v (s : String) := s
open A B in
example := v
  (true : Bool)

set_option trace.Elab.info true
example : 1 + 1 = 2 := rfl
set_option trace.Elab.info false
#where
