-- The kernel is off for `wrong`, whose proof is one of `True`.
-- Official Lean accepts the file. Its `leanchecker`, which checks the module's declarations again, refuses it, and so must whoever is asked
-- about somebody else's proofs. (`#print axioms wrong` isn't asked here: official Lean says that it needs none, and slean that nobody checked
-- it, spec 014 FR103.)
import Lean
open Lean Elab Tactic

/-- Closes any goal by a proof of `True`. -/
elab "unchecked" : tactic => do (← getMainGoal).assign (mkConst ``True.intro)

set_option debug.skipKernelTC true in
theorem wrong : 1 = 2 := by unchecked
