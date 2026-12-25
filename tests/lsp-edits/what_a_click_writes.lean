-- spec 043 FR24: a suggestion in a message holds the place that a click on it overwrites. Once an edit above has moved the
-- lines, that place is where the text stands now: an unused variable's `_x`, `simp?`'s and `show_term`'s "Try this", the
-- missing fields of a structure, a similar name, in a list of several, and in a part of a trace that somebody opens.
import Lean
open Lean Elab Command Meta

/-- One message with a suggestion for each of the names. -/
elab "#several " xs:ident* : command => liftCoreM do
  let each := xs.map fun x => { suggestion := s!"{x.getId}'", span? := some x : Hint.Suggestion }
  logInfo (m!"take these" ++ (← MessageData.hint "or these" each))

/-- A trace whose children are sent when somebody opens them, a suggestion among them, and once more below. -/
elab "#traced " x:ident : command => liftCoreM do
  let hint ← MessageData.hint "inside" #[{ suggestion := "y", span? := some x }]
  let below := .trace { cls := `t, collapsed := true } m!"again" #[hint]
  logInfo (.trace { cls := `t, collapsed := true } m!"open me" #[hint, below])

structure Three where
  a : Nat
  b : Nat
  c : Nat

theorem edited : 1 = 1 := by
  rfl

theorem below : 2 = 2 := rfl

def unused (x : Nat) : Nat := 1

theorem added (n : Nat) : n + 0 = n := by simp?

theorem shown (n : Nat) : n + 0 = n := by
  show_term rfl

def one : Three := { a := 1 }

def two : Three where
  b := 2

/-- α𝔸: letters of two and of four bytes, on the line and before the names. -/
def «𝔸β» (n : Nat) : Nat := n.sucessor

/- α𝔸 -/ #several «𝔸β» b
  c   d
    «é𝔹» e

#traced abc

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a suggestion in a message holds the place that a click on it overwrites. Once an edit above has moved the
-- lines, that place is where the text stands now: an unused variable's `_x`, `simp?`'s and `show_term`'s "Try this", the
-- missing fields of a structure, a similar name, in a list of several, and in a part of a trace that somebody opens.
import Lean
open Lean Elab Command Meta

/-- One message with a suggestion for each of the names. -/
elab "#several " xs:ident* : command => liftCoreM do
  let each := xs.map fun x => { suggestion := s!"{x.getId}'", span? := some x : Hint.Suggestion }
  logInfo (m!"take these" ++ (← MessageData.hint "or these" each))

/-- A trace whose children are sent when somebody opens them, a suggestion among them, and once more below. -/
elab "#traced " x:ident : command => liftCoreM do
  let hint ← MessageData.hint "inside" #[{ suggestion := "y", span? := some x }]
  let below := .trace { cls := `t, collapsed := true } m!"again" #[hint]
  logInfo (.trace { cls := `t, collapsed := true } m!"open me" #[hint, below])

structure Three where
  a : Nat
  b : Nat
  c : Nat

theorem edited : 1 = 1 := by
  skip
  rfl

theorem below : 2 = 2 := rfl

def unused (x : Nat) : Nat := 1

theorem added (n : Nat) : n + 0 = n := by simp?

theorem shown (n : Nat) : n + 0 = n := by
  show_term rfl

def one : Three := { a := 1 }

def two : Three where
  b := 2

/-- α𝔸: letters of two and of four bytes, on the line and before the names. -/
def «𝔸β» (n : Nat) : Nat := n.sucessor

/- α𝔸 -/ #several «𝔸β» b
  c   d
    «é𝔹» e

#traced abc

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a suggestion in a message holds the place that a click on it overwrites. Once an edit above has moved the
-- lines, that place is where the text stands now: an unused variable's `_x`, `simp?`'s and `show_term`'s "Try this", the
-- missing fields of a structure, a similar name, in a list of several, and in a part of a trace that somebody opens.
import Lean
open Lean Elab Command Meta

/-- One message with a suggestion for each of the names. -/
elab "#several " xs:ident* : command => liftCoreM do
  let each := xs.map fun x => { suggestion := s!"{x.getId}'", span? := some x : Hint.Suggestion }
  logInfo (m!"take these" ++ (← MessageData.hint "or these" each))

/-- A trace whose children are sent when somebody opens them, a suggestion among them, and once more below. -/
elab "#traced " x:ident : command => liftCoreM do
  let hint ← MessageData.hint "inside" #[{ suggestion := "y", span? := some x }]
  let below := .trace { cls := `t, collapsed := true } m!"again" #[hint]
  logInfo (.trace { cls := `t, collapsed := true } m!"open me" #[hint, below])

structure Three where
  a : Nat
  b : Nat
  c : Nat

theorem edited : 1 = 1 := by
  skip
  skip
  skip
  rfl

theorem below : 2 = 2 := rfl

def unused (x : Nat) : Nat := 1

theorem added (n : Nat) : n + 0 = n := by simp?

theorem shown (n : Nat) : n + 0 = n := by
  show_term rfl

def one : Three := { a := 1 }

def two : Three where
  b := 2

/-- α𝔸: letters of two and of four bytes, on the line and before the names. -/
def «𝔸β» (n : Nat) : Nat := n.sucessor

/- α𝔸 -/ #several «𝔸β» b
  c   d
    «é𝔹» e

#traced abc

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a suggestion in a message holds the place that a click on it overwrites. Once an edit above has moved the
-- lines, that place is where the text stands now: an unused variable's `_x`, `simp?`'s and `show_term`'s "Try this", the
-- missing fields of a structure, a similar name, in a list of several, and in a part of a trace that somebody opens.
import Lean
open Lean Elab Command Meta

/-- One message with a suggestion for each of the names. -/
elab "#several " xs:ident* : command => liftCoreM do
  let each := xs.map fun x => { suggestion := s!"{x.getId}'", span? := some x : Hint.Suggestion }
  logInfo (m!"take these" ++ (← MessageData.hint "or these" each))

/-- A trace whose children are sent when somebody opens them, a suggestion among them, and once more below. -/
elab "#traced " x:ident : command => liftCoreM do
  let hint ← MessageData.hint "inside" #[{ suggestion := "y", span? := some x }]
  let below := .trace { cls := `t, collapsed := true } m!"again" #[hint]
  logInfo (.trace { cls := `t, collapsed := true } m!"open me" #[hint, below])

structure Three where
  a : Nat
  b : Nat
  c : Nat

theorem edited : 1 = 1 := by
  rfl

theorem below : 2 = 2 := rfl

def unused (x : Nat) : Nat := 1

theorem added (n : Nat) : n + 0 = n := by simp?

theorem shown (n : Nat) : n + 0 = n := by
  show_term rfl

def one : Three := { a := 1 }

def two : Three where
  b := 2

/-- α𝔸: letters of two and of four bytes, on the line and before the names. -/
def «𝔸β» (n : Nat) : Nat := n.sucessor

/- α𝔸 -/ #several «𝔸β» b
  c   d
    «é𝔹» e

#traced abc

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a suggestion in a message holds the place that a click on it overwrites. Once an edit above has moved the
-- lines, that place is where the text stands now: an unused variable's `_x`, `simp?`'s and `show_term`'s "Try this", the
-- missing fields of a structure, a similar name, in a list of several, and in a part of a trace that somebody opens.
import Lean
open Lean Elab Command Meta

/-- One message with a suggestion for each of the names. -/
elab "#several " xs:ident* : command => liftCoreM do
  let each := xs.map fun x => { suggestion := s!"{x.getId}'", span? := some x : Hint.Suggestion }
  logInfo (m!"take these" ++ (← MessageData.hint "or these" each))

/-- A trace whose children are sent when somebody opens them, a suggestion among them, and once more below. -/
elab "#traced " x:ident : command => liftCoreM do
  let hint ← MessageData.hint "inside" #[{ suggestion := "y", span? := some x }]
  let below := .trace { cls := `t, collapsed := true } m!"again" #[hint]
  logInfo (.trace { cls := `t, collapsed := true } m!"open me" #[hint, below])

structure Three where
  a : Nat
  b : Nat
  c : Nat

theorem edited : 1 = 1 := by
  skip; rfl

theorem below : 2 = 2 := rfl

def unused (x : Nat) : Nat := 1

theorem added (n : Nat) : n + 0 = n := by simp?

theorem shown (n : Nat) : n + 0 = n := by
  show_term rfl

def one : Three := { a := 1 }

def two : Three where
  b := 2

/-- α𝔸: letters of two and of four bytes, on the line and before the names. -/
def «𝔸β» (n : Nat) : Nat := n.sucessor

/- α𝔸 -/ #several «𝔸β» b
  c   d
    «é𝔹» e

#traced abc

#check edited
