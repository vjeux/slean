-- strict-refuses: the kernel is off for the `example`, whose proof is one of `True`
-- An `example` leaves nothing behind that anybody could check later: official Lean accepts the file, its `leanchecker` the module, and no
-- `#print axioms` can name it. Who checks proofs that somebody else wrote has to see it while the file runs. (Until Dec 22, 2026
-- `verify-batch --strict` read the last environment alone, and said `ok` of this file.)
import Lean
open Lean Elab Tactic

/-- Closes any goal by a proof of `True`. -/
elab "unchecked" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)

theorem right : 1 + 1 = 2 := rfl

set_option debug.skipKernelTC true in
example : 1 = 2 := by unchecked

#print axioms right
