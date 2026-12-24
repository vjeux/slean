import Lean
-- spec 032 FR3, FR8: the hole for candidates that run programs (`PROGRAMS` in xtask/src/snapshot.rs).
open Lean Elab Tactic

theorem hole : True := by
  sorry
