-- spec 043 FR30: the place that a term made for an error keeps in it, which `pp.sorrySource` shows and a program can take out
-- of the term again. Below an edit that adds or removes a line it's the new one.
import Lean
open Lean Elab Command Meta Term

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem no_sorry_in_it : 1 = 2 := by exact not_there
set_option pp.sorrySource true in
#print no_sorry_in_it

def also_none : Nat := not_there + 1
set_option pp.sorrySource true in
#print also_none

theorem two_goals : 1 = 1 ∧ 2 = 3 := by
  constructor
  · rfl
  · decide
set_option pp.sorrySource true in
#print two_goals

elab "where_is " n:ident : command => do
  let some c := (← getEnv).find? n.getId | throwError "none"
  let some v := c.value? (allowOpaque := true) | throwError "no value"
  let some s := v.find? (fun e => (e.isAppOf ``sorryAx)) | throwError "no sorry"
  match isLabeledSorry? s with
  | some { module? := some l } => logInfo m!"line {l.range.pos.line}"
  | _ => logInfo "no place"
where_is no_sorry_in_it
where_is also_none
where_is two_goals
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
-- spec 043 FR30: the place that a term made for an error keeps in it, which `pp.sorrySource` shows and a program can take out
-- of the term again. Below an edit that adds or removes a line it's the new one.
import Lean
open Lean Elab Command Meta Term

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp (id hq)

theorem no_sorry_in_it : 1 = 2 := by exact not_there
set_option pp.sorrySource true in
#print no_sorry_in_it

def also_none : Nat := not_there + 1
set_option pp.sorrySource true in
#print also_none

theorem two_goals : 1 = 1 ∧ 2 = 3 := by
  constructor
  · rfl
  · decide
set_option pp.sorrySource true in
#print two_goals

elab "where_is " n:ident : command => do
  let some c := (← getEnv).find? n.getId | throwError "none"
  let some v := c.value? (allowOpaque := true) | throwError "no value"
  let some s := v.find? (fun e => (e.isAppOf ``sorryAx)) | throwError "no sorry"
  match isLabeledSorry? s with
  | some { module? := some l } => logInfo m!"line {l.range.pos.line}"
  | _ => logInfo "no place"
where_is no_sorry_in_it
where_is also_none
where_is two_goals
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
-- spec 043 FR30: the place that a term made for an error keeps in it, which `pp.sorrySource` shows and a program can take out
-- of the term again. Below an edit that adds or removes a line it's the new one.
import Lean
open Lean Elab Command Meta Term

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp
    (id hq)

theorem no_sorry_in_it : 1 = 2 := by exact not_there
set_option pp.sorrySource true in
#print no_sorry_in_it

def also_none : Nat := not_there + 1
set_option pp.sorrySource true in
#print also_none

theorem two_goals : 1 = 1 ∧ 2 = 3 := by
  constructor
  · rfl
  · decide
set_option pp.sorrySource true in
#print two_goals

elab "where_is " n:ident : command => do
  let some c := (← getEnv).find? n.getId | throwError "none"
  let some v := c.value? (allowOpaque := true) | throwError "no value"
  let some s := v.find? (fun e => (e.isAppOf ``sorryAx)) | throwError "no sorry"
  match isLabeledSorry? s with
  | some { module? := some l } => logInfo m!"line {l.range.pos.line}"
  | _ => logInfo "no place"
where_is no_sorry_in_it
where_is also_none
where_is two_goals
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
-- spec 043 FR30: the place that a term made for an error keeps in it, which `pp.sorrySource` shows and a program can take out
-- of the term again. Below an edit that adds or removes a line it's the new one.
import Lean
open Lean Elab Command Meta Term

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp,

   hq⟩

theorem no_sorry_in_it : 1 = 2 := by exact not_there
set_option pp.sorrySource true in
#print no_sorry_in_it

def also_none : Nat := not_there + 1
set_option pp.sorrySource true in
#print also_none

theorem two_goals : 1 = 1 ∧ 2 = 3 := by
  constructor
  · rfl
  · decide
set_option pp.sorrySource true in
#print two_goals

elab "where_is " n:ident : command => do
  let some c := (← getEnv).find? n.getId | throwError "none"
  let some v := c.value? (allowOpaque := true) | throwError "no value"
  let some s := v.find? (fun e => (e.isAppOf ``sorryAx)) | throwError "no sorry"
  match isLabeledSorry? s with
  | some { module? := some l } => logInfo m!"line {l.range.pos.line}"
  | _ => logInfo "no place"
where_is no_sorry_in_it
where_is also_none
where_is two_goals
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
-- spec 043 FR30: the place that a term made for an error keeps in it, which `pp.sorrySource` shows and a program can take out
-- of the term again. Below an edit that adds or removes a line it's the new one.
import Lean
open Lean Elab Command Meta Term

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem no_sorry_in_it : 1 = 2 := by exact not_there
set_option pp.sorrySource true in
#print no_sorry_in_it

def also_none : Nat := not_there + 1
set_option pp.sorrySource true in
#print also_none

theorem two_goals : 1 = 1 ∧ 2 = 3 := by
  constructor
  · rfl
  · decide
set_option pp.sorrySource true in
#print two_goals

elab "where_is " n:ident : command => do
  let some c := (← getEnv).find? n.getId | throwError "none"
  let some v := c.value? (allowOpaque := true) | throwError "no value"
  let some s := v.find? (fun e => (e.isAppOf ``sorryAx)) | throwError "no sorry"
  match isLabeledSorry? s with
  | some { module? := some l } => logInfo m!"line {l.range.pos.line}"
  | _ => logInfo "no place"
where_is no_sorry_in_it
where_is also_none
where_is two_goals
theorem last (n : Nat) : n + 0 = n := rfl
