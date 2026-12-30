-- spec 043 FR38: the edited command takes more fresh names than before, or fewer, so that every command below has others. The ones that don't show theirs are given
-- back; the first one that does is elaborated again, with all below it, and gets those that a run without the snapshot gives it: it prints one.
import Lean
open Lean Elab Command Meta

example (a b c : Nat) (h : a = b) (g : b = c) : a = c := by
  exact h.trans g

theorem symmetric (m k : Nat) (h : m = k) : k = m := by
  have turned := h
  exact turned.symm

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

structure Both (p q : Prop) : Prop where
  left : p
  right : q

variable {p q : Prop} in
theorem Both.swap (h : Both p q) : Both q p := by
  obtain ⟨a, b⟩ := h
  constructor
  · exact b
  · exact a

elab "steps" : tactic => do
  let goal ← Tactic.getMainGoal
  let (more, goal) ← goal.intros
  let mut known : Std.HashMap FVarId Nat := {}
  for x in more do known := known.insert x known.size
  goal.withContext do goal.assign (mkFVar more[known.getD more[1]! 0]!)

def second : ∀ (_ _ : Nat), Nat := by steps

def fresh : CommandElabM String := return s!"{← liftCoreM mkFreshId}"

theorem uses_it (a b : Nat) (h : a ≤ b) : second a b = b ∧ a ≤ b + 0 := by
  refine ⟨?_, ?_⟩
  · rfl
  · simpa using h

#eval fresh

theorem below (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]

#eval fresh
-- incr-edits: next version (spliced)
-- spec 043 FR38: the edited command takes more fresh names than before, or fewer, so that every command below has others. The ones that don't show theirs are given
-- back; the first one that does is elaborated again, with all below it, and gets those that a run without the snapshot gives it: it prints one.
import Lean
open Lean Elab Command Meta

example (a b c d e : Nat) (h : a = b) (g : b = c) (f : c = d) (_ : d = e) : a = d := by
  have turned := h.symm
  have there : b = a := turned
  rw [← there, g, f]

theorem symmetric (m k : Nat) (h : m = k) : k = m := by
  have turned := h
  exact turned.symm

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

structure Both (p q : Prop) : Prop where
  left : p
  right : q

variable {p q : Prop} in
theorem Both.swap (h : Both p q) : Both q p := by
  obtain ⟨a, b⟩ := h
  constructor
  · exact b
  · exact a

elab "steps" : tactic => do
  let goal ← Tactic.getMainGoal
  let (more, goal) ← goal.intros
  let mut known : Std.HashMap FVarId Nat := {}
  for x in more do known := known.insert x known.size
  goal.withContext do goal.assign (mkFVar more[known.getD more[1]! 0]!)

def second : ∀ (_ _ : Nat), Nat := by steps

def fresh : CommandElabM String := return s!"{← liftCoreM mkFreshId}"

theorem uses_it (a b : Nat) (h : a ≤ b) : second a b = b ∧ a ≤ b + 0 := by
  refine ⟨?_, ?_⟩
  · rfl
  · simpa using h

#eval fresh

theorem below (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]

#eval fresh
-- incr-edits: next version (spliced)
-- spec 043 FR38: the edited command takes more fresh names than before, or fewer, so that every command below has others. The ones that don't show theirs are given
-- back; the first one that does is elaborated again, with all below it, and gets those that a run without the snapshot gives it: it prints one.
import Lean
open Lean Elab Command Meta

example (a b : Nat) (h : a = b) : b = a := by
  have turned := h.symm
  rw [turned]

theorem symmetric (m k : Nat) (h : m = k) : k = m := by
  have turned := h
  exact turned.symm

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

structure Both (p q : Prop) : Prop where
  left : p
  right : q

variable {p q : Prop} in
theorem Both.swap (h : Both p q) : Both q p := by
  obtain ⟨a, b⟩ := h
  constructor
  · exact b
  · exact a

elab "steps" : tactic => do
  let goal ← Tactic.getMainGoal
  let (more, goal) ← goal.intros
  let mut known : Std.HashMap FVarId Nat := {}
  for x in more do known := known.insert x known.size
  goal.withContext do goal.assign (mkFVar more[known.getD more[1]! 0]!)

def second : ∀ (_ _ : Nat), Nat := by steps

def fresh : CommandElabM String := return s!"{← liftCoreM mkFreshId}"

theorem uses_it (a b : Nat) (h : a ≤ b) : second a b = b ∧ a ≤ b + 0 := by
  refine ⟨?_, ?_⟩
  · rfl
  · simpa using h

#eval fresh

theorem below (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]

#eval fresh
-- incr-edits: next version (spliced)
-- spec 043 FR38: the edited command takes more fresh names than before, or fewer, so that every command below has others. The ones that don't show theirs are given
-- back; the first one that does is elaborated again, with all below it, and gets those that a run without the snapshot gives it: it prints one.
import Lean
open Lean Elab Command Meta



example (a b c d e f g h i j k : Nat) : a + b + c + d + e + f + g + h + i + j + k = k + (a + b + c + d + e + f + g + h + i + j) := by
  omega

theorem symmetric (m k : Nat) (h : m = k) : k = m := by
  have turned := h
  exact turned.symm

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Nat) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

structure Both (p q : Prop) : Prop where
  left : p
  right : q

variable {p q : Prop} in
theorem Both.swap (h : Both p q) : Both q p := by
  obtain ⟨a, b⟩ := h
  constructor
  · exact b
  · exact a

elab "steps" : tactic => do
  let goal ← Tactic.getMainGoal
  let (more, goal) ← goal.intros
  let mut known : Std.HashMap FVarId Nat := {}
  for x in more do known := known.insert x known.size
  goal.withContext do goal.assign (mkFVar more[known.getD more[1]! 0]!)

def second : ∀ (_ _ : Nat), Nat := by steps

def fresh : CommandElabM String := return s!"{← liftCoreM mkFreshId}"

theorem uses_it (a b : Nat) (h : a ≤ b) : second a b = b ∧ a ≤ b + 0 := by
  refine ⟨?_, ?_⟩
  · rfl
  · simpa using h

#eval fresh

theorem below (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]

#eval fresh
