import Lean

/-!
spec 027 FR21: a `rw` rule whose root is a macro (`(e)`) takes the macro scopes `elabTerm`
takes: `elabTermAux`'s, then `expandMacroImpl?`'s fresh scope for the expansion, then the
expansion's own. The native rewrite question lowers below the root's macro step, so it leaves
such a rule to `elabTerm`; one scope fewer would shift every later hygienic name.
-/

open Lean Elab Tactic

elab "show_scope" : tactic => do
  let s ← getThe Core.State
  logInfo m!"scope {s.nextMacroScope}"

example (m k : Nat) : m + 1 + k = 1 + m + k := by
  show_scope
  rw [(Nat.add_comm m 1)]
  show_scope

example (m k : Nat) : m + 1 + k = 1 + m + k := by
  show_scope
  rw [((Nat.add_comm m 1))]
  show_scope

example (m : Nat) (h : m = 0) : m + 0 = 0 := by
  show_scope
  rw [Nat.add_zero, (h)]
  show_scope

example (m k : Nat) : m + 1 + k = 1 + m + k := by
  show_scope
  rw [Nat.add_comm m 1]
  show_scope
