-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term, `builtin_doc` and a
-- builtin elaborator's attribute the declaration's range into another; a module's documentation in Verso and an error's
-- explanation go into their extensions with their ranges. An edit above that moves the lines has such a command elaborated
-- again; one that doesn't leaves it as it is.
import Lean
open Lean Elab Command

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq

theorem below : 2 = 2 := rfl

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
#print panics
#print is_unreachable
#print asserts

/-- What it is. -/
def documented : Nat := 1
attribute [builtin_doc] documented
syntax (name := aTerm) "a_term" : term
/-- What it does. -/
def elabATerm : Term.TermElab := fun _ _ => return mkNatLit 1
attribute [builtin_term_elab aTerm] elabATerm

set_option doc.verso true in
/-!
Some text.
# A part of it
-/
set_option doc.verso false

/-- What happened. -/
register_error_explanation Test.happened {
  summary := "It happened."
  sinceVersion := "4.0"
}

run_cmd do
  let docs := (getMainVersoModuleDocs (← getEnv)).snippets.toArray
  logInfo m!"{docs.map fun d => (d.declarationRange.pos, d.sections.map fun (_, r, _) => r.pos)}"
  let explained := (errorExplanationExt.getState (← getEnv)).find? `Test.happened
  logInfo m!"{explained.bind (·.declLoc?) |>.map (·.range.pos)}"
  for (n, c) in (← getEnv).constants.map₂.toList do
    if (toString n).contains "declRange" then logInfo m!"{n}: {c.value?}"
-- lsp-edits: next version, spliced
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term, `builtin_doc` and a
-- builtin elaborator's attribute the declaration's range into another; a module's documentation in Verso and an error's
-- explanation go into their extensions with their ranges. An edit above that moves the lines has such a command elaborated
-- again; one that doesn't leaves it as it is.
import Lean
open Lean Elab Command

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro (id hp) hq

theorem below : 2 = 2 := rfl

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
#print panics
#print is_unreachable
#print asserts

/-- What it is. -/
def documented : Nat := 1
attribute [builtin_doc] documented
syntax (name := aTerm) "a_term" : term
/-- What it does. -/
def elabATerm : Term.TermElab := fun _ _ => return mkNatLit 1
attribute [builtin_term_elab aTerm] elabATerm

set_option doc.verso true in
/-!
Some text.
# A part of it
-/
set_option doc.verso false

/-- What happened. -/
register_error_explanation Test.happened {
  summary := "It happened."
  sinceVersion := "4.0"
}

run_cmd do
  let docs := (getMainVersoModuleDocs (← getEnv)).snippets.toArray
  logInfo m!"{docs.map fun d => (d.declarationRange.pos, d.sections.map fun (_, r, _) => r.pos)}"
  let explained := (errorExplanationExt.getState (← getEnv)).find? `Test.happened
  logInfo m!"{explained.bind (·.declLoc?) |>.map (·.range.pos)}"
  for (n, c) in (← getEnv).constants.map₂.toList do
    if (toString n).contains "declRange" then logInfo m!"{n}: {c.value?}"
-- lsp-edits: next version
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term, `builtin_doc` and a
-- builtin elaborator's attribute the declaration's range into another; a module's documentation in Verso and an error's
-- explanation go into their extensions with their ranges. An edit above that moves the lines has such a command elaborated
-- again; one that doesn't leaves it as it is.
import Lean
open Lean Elab Command

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro
  hp
  hq

theorem below : 2 = 2 := rfl

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
#print panics
#print is_unreachable
#print asserts

/-- What it is. -/
def documented : Nat := 1
attribute [builtin_doc] documented
syntax (name := aTerm) "a_term" : term
/-- What it does. -/
def elabATerm : Term.TermElab := fun _ _ => return mkNatLit 1
attribute [builtin_term_elab aTerm] elabATerm

set_option doc.verso true in
/-!
Some text.
# A part of it
-/
set_option doc.verso false

/-- What happened. -/
register_error_explanation Test.happened {
  summary := "It happened."
  sinceVersion := "4.0"
}

run_cmd do
  let docs := (getMainVersoModuleDocs (← getEnv)).snippets.toArray
  logInfo m!"{docs.map fun d => (d.declarationRange.pos, d.sections.map fun (_, r, _) => r.pos)}"
  let explained := (errorExplanationExt.getState (← getEnv)).find? `Test.happened
  logInfo m!"{explained.bind (·.declLoc?) |>.map (·.range.pos)}"
  for (n, c) in (← getEnv).constants.map₂.toList do
    if (toString n).contains "declRange" then logInfo m!"{n}: {c.value?}"
-- lsp-edits: next version, spliced
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term, `builtin_doc` and a
-- builtin elaborator's attribute the declaration's range into another; a module's documentation in Verso and an error's
-- explanation go into their extensions with their ranges. An edit above that moves the lines has such a command elaborated
-- again; one that doesn't leaves it as it is.
import Lean
open Lean Elab Command

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro
  (id hp)
  hq

theorem below : 2 = 2 := rfl

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
#print panics
#print is_unreachable
#print asserts

/-- What it is. -/
def documented : Nat := 1
attribute [builtin_doc] documented
syntax (name := aTerm) "a_term" : term
/-- What it does. -/
def elabATerm : Term.TermElab := fun _ _ => return mkNatLit 1
attribute [builtin_term_elab aTerm] elabATerm

set_option doc.verso true in
/-!
Some text.
# A part of it
-/
set_option doc.verso false

/-- What happened. -/
register_error_explanation Test.happened {
  summary := "It happened."
  sinceVersion := "4.0"
}

run_cmd do
  let docs := (getMainVersoModuleDocs (← getEnv)).snippets.toArray
  logInfo m!"{docs.map fun d => (d.declarationRange.pos, d.sections.map fun (_, r, _) => r.pos)}"
  let explained := (errorExplanationExt.getState (← getEnv)).find? `Test.happened
  logInfo m!"{explained.bind (·.declLoc?) |>.map (·.range.pos)}"
  for (n, c) in (← getEnv).constants.map₂.toList do
    if (toString n).contains "declRange" then logInfo m!"{n}: {c.value?}"
-- lsp-edits: next version
-- spec 043 FR24: `panic!`, `unreachable!` and `assert!` write the line that they stand on into the term, `builtin_doc` and a
-- builtin elaborator's attribute the declaration's range into another; a module's documentation in Verso and an error's
-- explanation go into their extensions with their ranges. An edit above that moves the lines has such a command elaborated
-- again; one that doesn't leaves it as it is.
import Lean
open Lean Elab Command

theorem edited (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq

theorem below : 2 = 2 := rfl

def panics (n : Nat) : Nat := if n = 0 then panic! "zero" else n
def is_unreachable (n : Nat) : Nat := if n = 0 then unreachable! else n
def asserts (n : Nat) : Nat :=
  assert! n > 1
  n

theorem says_it (n : Nat) (h : n ≠ 0) : panics n = n := by simp [panics, h]
#print panics
#print is_unreachable
#print asserts

/-- What it is. -/
def documented : Nat := 1
attribute [builtin_doc] documented
syntax (name := aTerm) "a_term" : term
/-- What it does. -/
def elabATerm : Term.TermElab := fun _ _ => return mkNatLit 1
attribute [builtin_term_elab aTerm] elabATerm

set_option doc.verso true in
/-!
Some text.
# A part of it
-/
set_option doc.verso false

/-- What happened. -/
register_error_explanation Test.happened {
  summary := "It happened."
  sinceVersion := "4.0"
}

run_cmd do
  let docs := (getMainVersoModuleDocs (← getEnv)).snippets.toArray
  logInfo m!"{docs.map fun d => (d.declarationRange.pos, d.sections.map fun (_, r, _) => r.pos)}"
  let explained := (errorExplanationExt.getState (← getEnv)).find? `Test.happened
  logInfo m!"{explained.bind (·.declLoc?) |>.map (·.range.pos)}"
  for (n, c) in (← getEnv).constants.map₂.toList do
    if (toString n).contains "declRange" then logInfo m!"{n}: {c.value?}"
