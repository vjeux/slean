-- check-output
import Lean
/-!
`simp` finds the simprocs for a term, each with how many arguments the term has past the simproc's pattern. A simproc can answer with another
term and "go on". Lean 4.33.1 and 4.34.1 ask those after it about that one, without as many of its arguments, although it can have fewer.
Then Lean reports that the term is no application, and goes on with its default term in place of each argument that isn't there. From 4.35.0
on, `simp` looks the new term up again.
-/
open Lean Meta Simp

/-- A function that gives a function. -/
def table (n : Nat) : Nat → Nat := fun k => n + k
def other (n : Nat) : Nat := n + 5
theorem table_eq (n : Nat) : table n 5 = other n := rfl
theorem table_two : table 2 5 = 7 := rfl

/-! From two arguments to one, and to none: with a proof (`simp`), and by definition (`dsimp` too). -/
simproc_decl toOther (table _ _) := fun e => do
  let_expr table n k := e | return .continue
  let some 5 ← getNatValue? k | return .continue
  return .continue (some { expr := mkApp (mkConst ``other) n, proof? := some (mkApp (mkConst ``table_eq) n) })
simproc_decl toSeven (table _ _) := fun e => do
  unless e.isAppOfArity ``table 2 do return .continue
  return .continue (some { expr := mkRawNatLit 7, proof? := some (mkConst ``table_two) })
dsimproc_decl toOtherD (table _ _) := fun e => do
  let_expr table n k := e | return .continue
  let some 5 ← getNatValue? k | return .continue
  return .continue (some (mkApp (mkConst ``other) n))
dsimproc_decl toSevenD (table _ _) := fun e => do
  unless e.isAppOfArity ``table 2 do return .continue
  return .continue (some (mkRawNatLit 7))

/-! Those that are asked after them: for `table _`, one argument less, and for `table`, two less. -/
simproc_decl asked (table _) := fun e => do logInfo m!"`asked` of {repr e}"; return .continue
simproc_decl askedTable (table) := fun e => do logInfo m!"`askedTable` of {repr e}"; return .continue
dsimproc_decl askedD (table _) := fun e => do logInfo m!"`askedD` of {repr e}"; return .continue
dsimproc_decl askedTableD (table) := fun e => do logInfo m!"`askedTableD` of {repr e}"; return .continue
/-- One that has an answer for the default term, too. -/
dsimproc_decl answers (table) := fun e => do
  logInfo m!"`answers` of {repr e}"
  return if e.isConstOf ``table then .continue else .done (mkConst ``other)

set_option linter.unusedSimpArgs false
example (n : Nat) : table n 5 = other n := by simp only [toOther, asked]
example (n : Nat) : table n 5 = other n := by simp only [toOther, askedTable]
example (n : Nat) : table n 5 = other n := by simp only [toOther, asked, askedTable, askedD, askedTableD]
example (n : Nat) : table n 5 = other n := by dsimp only [toOtherD, askedD, asked]
example (n : Nat) : table n 5 = other n := by dsimp only [toOtherD, askedTableD, askedTable]
example : table 2 5 = 7 := by simp only [toSeven, asked]
example : table 2 5 = 7 := by simp only [toSeven, askedTable, asked]
example : table 2 5 = 7 := by dsimp only [toSevenD, askedTableD, askedD]
example : table 2 5 = 7 := by dsimp only [toSevenD, askedTableD, asked]

/-! Without these the term keeps its arguments. -/
example (f : Nat → Nat) : table 1 (f 5) = f 1 → True := by try simp only [toOther, asked, askedTable]
                                                           exact fun _ => trivial

/-! At an argument that others depend on, which `simp` gives to `dsimp`. There a `simproc` isn't run, but its arguments are taken off. -/
def dep (n : Nat) (h : Fin (n + 1)) : Nat := n + h.val
example (h : Fin (table 2 5 + 1)) : dep (table 2 5) h = 3 → True := by
  simp only [toSevenD, askedTable]; trace_state; exact fun _ => trivial
example (h : Fin (table 2 5 + 1)) : dep (table 2 5) h = 3 → True := by
  simp only [toSevenD, askedTableD, asked]; trace_state; exact fun _ => trivial

/-! A value that says whether `simp` got through, and one that depends on which tactic behind `first` did: with an error of slean's own in
place of the reports, both were 2. -/
def value (n : Nat) (h : table n 5 = 7) : Nat := by
  first
  | simp only [toOther, askedTable] at h
    exact 1
  | exact 2
#eval value 2 rfl
def valueD (n : Nat) (h : table n 5 = 7) : Nat := by
  first
  | dsimp only [toOtherD, askedTableD] at h
    exact 1
  | exact 2
#eval valueD 2 rfl

/-! An answer for the default term, with that one's arguments put back. -/
example (n : Nat) : table n 5 = other n := by
  try simp only [toOtherD, answers]
  all_goals try dsimp only [toOtherD, answers]
  all_goals rfl
