-- spec 043 FR28: a command that changes an extension's state by a function that says what it holds is given back below an edit: one that proves something in a theorem of its own
-- (`omega`, `grind`, what a recursion ends by, `deriving DecidableEq`, `fun_induction`, an `initialize`d reference's `Nonempty`, a widget's hash). (Between two
-- versions of the first proof that have one length, so that nothing below moves.)
import Lean
open Lean

theorem first (n : Nat) : n + 0 = n := by
  exact rfl

theorem by_omega (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  omega

theorem by_grind (a b : Nat) : a + b = b + a := by
  grind

def halves (n : Nat) : Nat :=
  if h : n = 0 then 0 else halves (n / 2) + 1

def next (x : Nat) : Option Nat := do
  let y ← next (x + 1)
  return y
partial_fixpoint

structure Two where
  a : Nat
  b : Bool
deriving DecidableEq

inductive Three where
  | a | b | c
deriving DecidableEq

def zero : Nat → Nat
  | 0 => 0
  | n + 1 => zero n

theorem zero_is (n : Nat) : zero n = 0 := by
  fun_induction zero with omega

initialize counter : IO.Ref Nat ← IO.mkRef 0

@[widget_module]
def shows : Widget.Module where
  javascript := "export default 1"

theorem last (a b : Nat) : a + b = b + a := Nat.add_comm a b

#check last
-- incr-edits: next version (spliced)
-- spec 043 FR28: a command that changes an extension's state by a function that says what it holds is given back below an edit: one that proves something in a theorem of its own
-- (`omega`, `grind`, what a recursion ends by, `deriving DecidableEq`, `fun_induction`, an `initialize`d reference's `Nonempty`, a widget's hash). (Between two
-- versions of the first proof that have one length, so that nothing below moves.)
import Lean
open Lean

theorem first (n : Nat) : n + 0 = n := by
  apply rfl

theorem by_omega (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  omega

theorem by_grind (a b : Nat) : a + b = b + a := by
  grind

def halves (n : Nat) : Nat :=
  if h : n = 0 then 0 else halves (n / 2) + 1

def next (x : Nat) : Option Nat := do
  let y ← next (x + 1)
  return y
partial_fixpoint

structure Two where
  a : Nat
  b : Bool
deriving DecidableEq

inductive Three where
  | a | b | c
deriving DecidableEq

def zero : Nat → Nat
  | 0 => 0
  | n + 1 => zero n

theorem zero_is (n : Nat) : zero n = 0 := by
  fun_induction zero with omega

initialize counter : IO.Ref Nat ← IO.mkRef 0

@[widget_module]
def shows : Widget.Module where
  javascript := "export default 1"

theorem last (a b : Nat) : a + b = b + a := Nat.add_comm a b

#check last
