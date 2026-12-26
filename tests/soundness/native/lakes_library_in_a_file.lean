module
public import Lake
import all Lake.Build.Run
public meta import Lean
open Lean

/-! spec 002 FR36: a file that has loaded Lake's own library gets from `Lake`'s functions what their definitions give. slean up to 1.12.0
ran its ports of them then, and one cut a time in milliseconds at 2^64. -/

run_cmd do
  let toolchain := (← IO.appPath).parent.get!.parent.get!
  let ext := if System.Platform.isOSX then "dylib" else "so"
  try loadPlugin (toolchain / "lib" / "lean" / s!"libLake_shared.{ext}") catch _ => pure ()

theorem slow : Lake.Monitor.reportJob.formatTime (2^70) = s!"{2^70 / 1000}s" := by simp [Lake.Monitor.reportJob.formatTime]
theorem right : (s!"{2^70 / 1000}s" == "18446744073709551s") = false := by native_decide
theorem fast : (Lake.Monitor.reportJob.formatTime (2^70) == "18446744073709551s") = true := by native_decide
theorem no : False := by have := fast; rw [slow, right] at this; contradiction
#print axioms no
