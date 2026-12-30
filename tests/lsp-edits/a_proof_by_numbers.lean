-- spec 043 FR38, spec 017 FR48: a tactic of a program's takes the one of six hypotheses whose name has the lowest hash, so the proof is another one where the fresh
-- names have other numbers. An example above it takes more names, or fewer: the proof that's printed is a fresh server's each time, not one that was kept.
import Lean
open Lean Elab Tactic Meta
elab "the_lowest" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array LocalDecl := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type (← goal.getType)) then found := found.push d
  let lowest := found.qsort fun a b => a.fvarId.name.hash < b.fvarId.name.hash
  goal.assign lowest[0]!.toExpr
theorem above (n : Nat) : n + 0 = n := by simp
example (a : Nat) : a = a := rfl
theorem one_of (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by the_lowest
#print one_of
theorem another (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by
  have : 2 + 2 = 4 := by decide
  the_lowest
#print another
-- lsp-edits: next version
-- spec 043 FR38, spec 017 FR48: a tactic of a program's takes the one of six hypotheses whose name has the lowest hash, so the proof is another one where the fresh
-- names have other numbers. An example above it takes more names, or fewer: the proof that's printed is a fresh server's each time, not one that was kept.
import Lean
open Lean Elab Tactic Meta
elab "the_lowest" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array LocalDecl := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type (← goal.getType)) then found := found.push d
  let lowest := found.qsort fun a b => a.fvarId.name.hash < b.fvarId.name.hash
  goal.assign lowest[0]!.toExpr
theorem above (n : Nat) : n + 0 = n := by simp
example (a b : Nat) : a = a := rfl
theorem one_of (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by the_lowest
#print one_of
theorem another (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by
  have : 2 + 2 = 4 := by decide
  the_lowest
#print another
-- lsp-edits: next version
-- spec 043 FR38, spec 017 FR48: a tactic of a program's takes the one of six hypotheses whose name has the lowest hash, so the proof is another one where the fresh
-- names have other numbers. An example above it takes more names, or fewer: the proof that's printed is a fresh server's each time, not one that was kept.
import Lean
open Lean Elab Tactic Meta
elab "the_lowest" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array LocalDecl := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type (← goal.getType)) then found := found.push d
  let lowest := found.qsort fun a b => a.fvarId.name.hash < b.fvarId.name.hash
  goal.assign lowest[0]!.toExpr
theorem above (n : Nat) : n + 0 = n := by simp
example (a b c d : Nat) : a = a := rfl
theorem one_of (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by the_lowest
#print one_of
theorem another (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by
  have : 2 + 2 = 4 := by decide
  the_lowest
#print another
-- lsp-edits: next version
-- spec 043 FR38, spec 017 FR48: a tactic of a program's takes the one of six hypotheses whose name has the lowest hash, so the proof is another one where the fresh
-- names have other numbers. An example above it takes more names, or fewer: the proof that's printed is a fresh server's each time, not one that was kept.
import Lean
open Lean Elab Tactic Meta
elab "the_lowest" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array LocalDecl := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type (← goal.getType)) then found := found.push d
  let lowest := found.qsort fun a b => a.fvarId.name.hash < b.fvarId.name.hash
  goal.assign lowest[0]!.toExpr
theorem above (n : Nat) : n + 0 = n := by simp
example (a b c d e f g : Nat) : a = a := rfl
theorem one_of (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by the_lowest
#print one_of
theorem another (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by
  have : 2 + 2 = 4 := by decide
  the_lowest
#print another
-- lsp-edits: next version
-- spec 043 FR38, spec 017 FR48: a tactic of a program's takes the one of six hypotheses whose name has the lowest hash, so the proof is another one where the fresh
-- names have other numbers. An example above it takes more names, or fewer: the proof that's printed is a fresh server's each time, not one that was kept.
import Lean
open Lean Elab Tactic Meta
elab "the_lowest" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array LocalDecl := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type (← goal.getType)) then found := found.push d
  let lowest := found.qsort fun a b => a.fvarId.name.hash < b.fvarId.name.hash
  goal.assign lowest[0]!.toExpr
theorem above (n : Nat) : n + 0 = n := by simp
example : True := trivial
theorem one_of (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by the_lowest
#print one_of
theorem another (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by
  have : 2 + 2 = 4 := by decide
  the_lowest
#print another
-- lsp-edits: next version
-- spec 043 FR38, spec 017 FR48: a tactic of a program's takes the one of six hypotheses whose name has the lowest hash, so the proof is another one where the fresh
-- names have other numbers. An example above it takes more names, or fewer: the proof that's printed is a fresh server's each time, not one that was kept.
import Lean
open Lean Elab Tactic Meta
elab "the_lowest" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found : Array LocalDecl := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isDefEq d.type (← goal.getType)) then found := found.push d
  let lowest := found.qsort fun a b => a.fvarId.name.hash < b.fvarId.name.hash
  goal.assign lowest[0]!.toExpr
theorem above (n : Nat) : n + 0 = n := by simp
example (a b : Nat) : a = a := rfl
theorem one_of (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by the_lowest
#print one_of
theorem another (p : Prop) (h1 h2 h3 h4 h5 h6 : p) : p := by
  have : 2 + 2 = 4 := by decide
  the_lowest
#print another
