-- lsp-edits: module Counted
import Lean
open Lean Elab Command

initialize runs : IO.Ref Nat ← IO.mkRef 0

/-- Says how often it ran in this process, in a theorem's statement. -/
elab "count" : command => do
  runs.modify (· + 1)
  let n := Syntax.mkNumLit (toString (← runs.get))
  elabCommand (← `(theorem $(mkIdent `counted) : $n = $n := rfl))
-- lsp-edits: first version
import Counted
-- spec 031 FR99, spec 043 FR12: the second version has another command in the place of `count`; the third comes while the
-- server still works on that, has `count` again and another proof. `count` ran again then, so what the first version said
-- below it isn't right any more, though all that differs between the two texts is the proof. (Until Dec 23, 2026 the fast
-- report showed it.)
-- lsp-edits: after the same edits

count
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact h.symm
#check counted
theorem below : True := trivial
-- lsp-edits: next version
import Counted
-- spec 031 FR99, spec 043 FR12: the second version has another command in the place of `count`; the third comes while the
-- server still works on that, has `count` again and another proof. `count` ran again then, so what the first version said
-- below it isn't right any more, though all that differs between the two texts is the proof. (Until Dec 23, 2026 the fast
-- report showed it.)
-- lsp-edits: after the same edits

theorem counted : 0 = 0 := rfl
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact h.symm
#check counted
theorem below : True := trivial
-- lsp-edits: next version, after 50 ms
import Counted
-- spec 031 FR99, spec 043 FR12: the second version has another command in the place of `count`; the third comes while the
-- server still works on that, has `count` again and another proof. `count` ran again then, so what the first version said
-- below it isn't right any more, though all that differs between the two texts is the proof. (Until Dec 23, 2026 the fast
-- report showed it.)
-- lsp-edits: after the same edits

count
theorem edited (a : Nat) (h : a = 1) : 1 = a := by exact Eq.symm h
#check counted
theorem below : True := trivial
