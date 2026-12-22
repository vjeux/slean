import Lean

/-!
spec 027 FR21: a rule elaborated in `rw`'s native question takes the macro scopes Lean's
elaborator takes, which later tactic blocks of the same declaration see in their hygienic names:
an `_` taken as an instance argument under `@` (no `elabTerm`, so no macro scope), and an operator
nested in an operand (`toTree` expands its notation without `elabTermAux`). Each declaration's
value is printed with its raw names.
-/

def holes (a : Nat) : Nat × Nat → Nat :=
  have _ : (a == a) = true := by rw [@beq_self_eq_true Nat _ _ a]
  by intro ⟨x, _⟩; exact x

def nested (n k m : Nat) : Nat × Nat → Nat :=
  have _ : (n + 1 + k) * m = m * (n + 1 + k) := by rw [Nat.mul_comm (n + 1 + k)]
  by intro ⟨x, _⟩; exact x

def parens (n k m : Nat) : Nat × Nat → Nat :=
  have _ : (2 * (n + 1) + k) * m = m * (2 * (n + 1) + k) := by rw [Nat.mul_comm (2 * (n + 1) + k)]
  by intro ⟨x, _⟩; exact x

open Lean in
run_meta do
  for n in [``holes, ``nested, ``parens] do
    let some c := (← getEnv).find? n | throwError "missing"
    IO.println s!"{c.value!}"
