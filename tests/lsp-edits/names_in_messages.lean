-- spec 043 FR24: a name in a message, in a goal, and in a part of a trace that's opened later leads to where it is declared
-- now, above the edit and below it.
import Lean
open Lean Elab Command Meta

def early := 1

theorem edited : early = 1 := by
  rfl

def later (n : Nat) : Nat := n + early

/-- A trace whose children are sent when somebody opens them. -/
elab "#traced " x:ident : command => liftTermElabM do
  let e ← mkConstWithLevelParams (← realizeGlobalConstNoOverload x)
  logInfo (.trace { cls := `t, collapsed := true } m!"{e}" #[← addMessageContext m!"{e} : {← inferType e}"])

#check later
#check @later
#check later early
#print later
#traced later

example (h : later 1 = 2) : later 2 = 3 := by
  skip

example : later 2 = early := later 3

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a name in a message, in a goal, and in a part of a trace that's opened later leads to where it is declared
-- now, above the edit and below it.
import Lean
open Lean Elab Command Meta

def early := 1

theorem edited : early = 1 := by
  skip
  rfl

def later (n : Nat) : Nat := n + early

/-- A trace whose children are sent when somebody opens them. -/
elab "#traced " x:ident : command => liftTermElabM do
  let e ← mkConstWithLevelParams (← realizeGlobalConstNoOverload x)
  logInfo (.trace { cls := `t, collapsed := true } m!"{e}" #[← addMessageContext m!"{e} : {← inferType e}"])

#check later
#check @later
#check later early
#print later
#traced later

example (h : later 1 = 2) : later 2 = 3 := by
  skip

example : later 2 = early := later 3

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a name in a message, in a goal, and in a part of a trace that's opened later leads to where it is declared
-- now, above the edit and below it.
import Lean
open Lean Elab Command Meta

def early := 1

theorem edited : early = 1 := by
  skip
  skip
  skip
  rfl

def later (n : Nat) : Nat := n + early

/-- A trace whose children are sent when somebody opens them. -/
elab "#traced " x:ident : command => liftTermElabM do
  let e ← mkConstWithLevelParams (← realizeGlobalConstNoOverload x)
  logInfo (.trace { cls := `t, collapsed := true } m!"{e}" #[← addMessageContext m!"{e} : {← inferType e}"])

#check later
#check @later
#check later early
#print later
#traced later

example (h : later 1 = 2) : later 2 = 3 := by
  skip

example : later 2 = early := later 3

#check edited
-- lsp-edits: next version, spliced
-- spec 043 FR24: a name in a message, in a goal, and in a part of a trace that's opened later leads to where it is declared
-- now, above the edit and below it.
import Lean
open Lean Elab Command Meta

def early := 1

theorem edited : early = 1 := by
  rfl

def later (n : Nat) : Nat := n + early

/-- A trace whose children are sent when somebody opens them. -/
elab "#traced " x:ident : command => liftTermElabM do
  let e ← mkConstWithLevelParams (← realizeGlobalConstNoOverload x)
  logInfo (.trace { cls := `t, collapsed := true } m!"{e}" #[← addMessageContext m!"{e} : {← inferType e}"])

#check later
#check @later
#check later early
#print later
#traced later

example (h : later 1 = 2) : later 2 = 3 := by
  skip

example : later 2 = early := later 3

#check edited
