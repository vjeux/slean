import Lean

-- spec 032 FR9: a candidate that adds a declaration the kernel never checked (a metaprogram's
-- `addDecl` under `debug.skipKernelTC`), or one resting on `sorry`, and proves the goal with it
-- is not closed.
theorem replay_target : False := by
  sorry

-- spec 032 FR9: a closed candidate's axioms beyond the standard three are reported.
theorem native_target : 2 + 2 = 4 := by
  sorry
