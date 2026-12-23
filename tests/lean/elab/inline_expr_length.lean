/-!
spec 023 FR103: an expression in a message is on its line up to 30 characters, on a line of its own past them. The notes about simp
theorems applied backwards took 80, and the trace of structural recursion's equations 8.
-/
axiom long_eq (first second : Nat) : ¬ (first + second + first = second + first + second)
attribute [simp ←] long_eq
axiom short_eq (a b : Nat) : ¬ (a + b = b + a)
attribute [simp ←] short_eq
axiom long_prop (first second : Prop) (h : first ∧ second) : ¬ (first ∧ second ∧ first ∧ second)
attribute [simp ←] long_prop
axiom long_true (first second : Nat) (h : first = second) : List.length [first, second, first] < second + 10
attribute [simp ←] long_true
axiom long_ne (first second : Nat) : first + second + first ≠ second + first + second
attribute [simp ←] long_ne

def f : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1
set_option trace.Elab.definition.structural.eqns true in
example : f 3 = 3 := by simp [f]
