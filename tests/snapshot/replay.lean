import Lean

-- spec 032 FR9: a candidate that adds a declaration the kernel never checked (a metaprogram's
-- `addDecl` under `debug.skipKernelTC`) and proves the goal with it is not closed.
theorem replay_target : False := by
  sorry
