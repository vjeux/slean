import Lean
open Lean

/-! Util.Profile's `lean_get_profiler` and `lean_get_profiler_threshold` exports (the runtime's
`profileit` reads them), through their Lean names, against Lean: the defaults, set values, and a
large threshold. -/

#eval show CoreM Unit from do
  let o : Options := {}
  IO.println s!"{profiler.get o} {profiler.threshold.getSecs o}"
  let o := profiler.threshold.set (profiler.set o true) 2500
  IO.println s!"{profiler.get o} {profiler.threshold.getSecs o}"
  let o := profiler.threshold.set o 12345678901234567
  IO.println s!"{profiler.threshold.getSecs o}"
