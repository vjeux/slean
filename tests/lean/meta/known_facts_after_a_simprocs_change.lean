import Lean
/-!
spec 027 FR43: a simproc makes a definition reducible in the middle of a `simp` call. What the engine found before it, that `five`
stays as it is, isn't known any more: what comes after is decided by `five`'s value.
-/
open Lean Meta Simp

@[irreducible] def five : Nat := 5
opaque P : Nat → Prop
def mark (n : Nat) : Nat := n

/-- Makes `five` reducible, and goes on with `n`. -/
simproc_decl unlock (mark _) := fun e => do
  setReducibilityStatus ``five .reducible
  return .done { expr := e.appArg! }

example : (five = 5 ∨ P (mark 3)) ∨ 5 = five := by
  simp +decide only [unlock]; trace_state; sorry
example : (five = 5 ∨ P (mark 3)) ∨ 6 = five := by
  simp +decide only [unlock]; trace_state; sorry
example : (five = 5 ∨ P (mark 3)) ∨ (match five with | 5 => P 4 | _ => P 6) := by
  simp +decide only [unlock]; trace_state; sorry
