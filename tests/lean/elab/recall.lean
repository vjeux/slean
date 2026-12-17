/-!
The `recall` and `recall?` commands (Lean/Elab/Recall.lean): matching and mismatching types and
values, binders with auto-bound implicits, a missing type, an unknown constant, a constant without
a value, and the `recall?` suggestion (spec 001 FR1/FR3).
-/

def foo (n : Nat) : Nat := n + 1
theorem foo_pos (n : Nat) : 0 < foo n := Nat.succ_pos n
universe u
def idd {α : Sort u} (a : α) : α := a
axiom ax : Nat

recall foo (n : Nat) : Nat
recall foo (n : Nat) : Nat := n + 1
recall foo_pos (n : Nat) : 0 < foo n
recall idd {α : Sort u} (a : α) : α
recall idd (a : α) : α
recall foo
recall foo (m : Nat) : Nat
recall foo (n : Nat) : Nat := Nat.succ n
recall? foo
recall? idd
recall? foo_pos

/--
info: Try this:
  [apply] recall foo (n : Nat) : Nat
---
error: Type mismatch
  foo
has type
  Nat → Int
but is expected to have type
  Nat → Nat
-/
#guard_msgs in
recall foo (n : Nat) : Int

/--
error: value mismatch
  foo
has value
  fun n => n + 2
but is expected to have value
  fun n => n + 1
-/
#guard_msgs in
recall foo (n : Nat) : Nat := n + 2

/-- error: expected type after ':' -/
#guard_msgs in
recall foo (n : Nat)

/-- error: Unknown constant `nonexistent` -/
#guard_msgs in
recall nonexistent : Nat

/-- error: constant 'ax' has no defined value -/
#guard_msgs in
recall ax : Nat := 0

/-- error: Unknown constant `nonexistent` -/
#guard_msgs in
recall? nonexistent

recall ax : Nat
